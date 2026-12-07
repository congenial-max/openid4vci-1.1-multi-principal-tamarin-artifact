#!/usr/bin/env python3
"""
Portable Tamarin 1.12.0 Verification Campaign Runner for Multi-Principal OpenID4VCI 1.1.

Fully self-contained: loads all 64 profile definitions and target lemmas from
./profiles.json and discovers `tamarin-prover` and `maude` via CLI options
(--tamarin / --maude), environment variables (TAMARIN_BIN / MAUDE_BIN), PATH,
or ./tools/tamarin-prover.

Phases (all resumable — completed outputs are cached unless --force):
  --phase wf          : Well-formedness checks for all 64 profiles (wellformedness/*.log)
  --phase phase0      : All 9 EXEC profiles (17 individual trace-exported runs)
  --phase phase1_pac  : All 20 PAC-only adversarial profiles (batched)
  --phase phase1_std  : All 26 standard AC + FULL adversarial profiles (batched)
  --phase phase1_hvy  : All 4 AC_META_SCOPE_* + 5 REFRESH/DEFERRED adversarial profiles (batched)
  --phase phase2a     : Stage 2a automatic SEQDFS direct falsification (81 cells: 72 core + 9 S3)
  --phase phase2b     : Stage 2b interactive-guided + batch-kernel-checked falsification
  --phase phase2c     : Export individual .dot/.json traces (POS witnesses, canonical exec_*, reach_cap_*)
  --phase manifest    : Rebuild manifest.txt across all 64 profiles (no Tamarin required if cached)
  --phase all         : Run all phases in sequence
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed

REPO_DIR = os.path.dirname(os.path.abspath(__file__))
if REPO_DIR not in sys.path:
    sys.path.insert(0, REPO_DIR)

import falsify_v2

_PORT_LOCK = threading.Lock()
_ACTIVE_PORTS = set()


def _reserve_interactive_port(base_port=3100, span=1000):
    """Thread-safely reserve an unused localhost TCP port for Tamarin interactive mode."""
    with _PORT_LOCK:
        for offset in range(span):
            cand = base_port + offset
            if cand in _ACTIVE_PORTS:
                continue
            with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
                s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                try:
                    s.bind(("127.0.0.1", cand))
                except OSError:
                    continue
            _ACTIVE_PORTS.add(cand)
            return cand
        # Fallback to OS-assigned ephemeral port
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            s.bind(("127.0.0.1", 0))
            cand = s.getsockname()[1]
        _ACTIVE_PORTS.add(cand)
        return cand


def _release_interactive_port(port):
    with _PORT_LOCK:
        _ACTIVE_PORTS.discard(port)


def _trace_json_has_graph(json_path):
    if not (os.path.exists(json_path) and os.path.getsize(json_path) > 0):
        return False
    try:
        with open(json_path, encoding="utf-8") as f:
            data = json.load(f)
        return any(g.get("jgNodes") for g in data.get("graphs", []))
    except Exception:
        return False

PROFILES_JSON = os.path.join(REPO_DIR, "profiles.json")
SPTHY = os.path.join(REPO_DIR, "oid4vci_multi.spthy")
SPEC = os.path.join(REPO_DIR, "openid-4-verifiable-credential-issuance-1_1_commit-9115217.md")

CORE_PROPS = [
    "holder_binding", "holder_binding_cross", "proof_subject",
    "auth_issuance", "token_for_issuer", "proof_for_issuer",
    "wallet_receives_own", "issuance_agreement", "one_issuance_per_key",
    "issuer_state_origin",
]
SANITY_LEMMAS = [
    "sanity_code_single_use", "sanity_pac_single_use",
    "sanity_wallet_uses_serving_as",
]


def load_profiles_spec():
    with open(PROFILES_JSON, encoding="utf-8") as f:
        spec = json.load(f)
    profiles = {p: entry["flags"] for p, entry in spec["profiles"].items()}
    return profiles, spec


WF_FATAL_SUBSTRINGS = (
    "WARNING:",
    "[Open Chains]",
    "Too many chain constraints",
    "tamarin-prover:",
    "Fatal error",
    "parse error",
    "Segmentation fault",
    "Bus error",
    "Aborted",
    "Killed",
    "Terminated",
    "Heap exhausted",
    "Out of memory",
    "Stack overflow",
    "Exception",
    "Command terminated by signal",
    "Command exited with non-zero status",
)


def _is_clean_wf_text(txt):
    seps = list(re.finditer(r"(?m)^--- STDERR ---\r?$", txt))
    if len(seps) != 1:
        return False
    out_part = txt[:seps[0].start()]
    err_part = txt[seps[0].end():]
    if "All wellformedness checks were successful." not in out_part:
        return False
    if out_part.count("summary of summaries:") != 1:
        return False
    if not err_part.strip() or "maude tool:" not in err_part:
        return False
    return not any(bad in txt for bad in WF_FATAL_SUBSTRINGS)


def run_wellformedness_one(profile, flags, tamarin_bin, maude_bin, timeout_s=300, force=False):
    wf_dir = os.path.join(REPO_DIR, "wellformedness")
    os.makedirs(wf_dir, exist_ok=True)
    wf_log = os.path.join(wf_dir, f"{profile}.wellformedness.log")
    if not force and os.path.exists(wf_log):
        with open(wf_log, encoding="utf-8") as f:
            txt = f.read()
        if _is_clean_wf_text(txt):
            return profile, True, True, 0.0
    if force and os.path.exists(wf_log):
        os.remove(wf_log)

    core_cmd = [
        falsify_v2.bare_tool_name(tamarin_bin, "tamarin-prover"),
        os.path.relpath(SPTHY, REPO_DIR),
        f"--with-maude={falsify_v2.bare_tool_name(maude_bin, 'maude')}",
        "--derivcheck-timeout=60",
        "--open-chains=1000",
        "--saturation=1000",
    ] + [f"-D={fl}" for fl in flags]
    rc, stdout, tam_err, _time_block, elapsed = run_tamarin_cmd(
        core_cmd, REPO_DIR, timeout_s, tamarin_bin, maude_bin,
    )
    if rc == 124 and not stdout:
        return profile, False, False, elapsed

    combined = stdout + "\n--- STDERR ---\n" + tam_err
    with open(wf_log, "w", encoding="utf-8") as f:
        f.write(combined)
    ok = (
        rc == 0
        and "All wellformedness checks were successful." in stdout
        and _is_clean_wf_text(combined)
    )
    return profile, ok, False, elapsed


def run_phase_wf(profiles, target_profiles, tamarin_bin, maude_bin, force=False):
    print(f"\n=== PHASE WF: Well-Formedness Checks ({len(target_profiles)} profiles) ===", flush=True)
    t0 = time.time()
    ok = 0
    fails = []
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = [
            ex.submit(run_wellformedness_one, p, profiles[p], tamarin_bin, maude_bin, 300, force)
            for p in sorted(target_profiles)
        ]
        for f in as_completed(futs):
            p, good, cached, elapsed = f.result()
            tag = "CACHED" if cached else "RUN"
            if good:
                ok += 1
                print(f"  [{tag:6s}] {p:36s} => OK ({elapsed}s)", flush=True)
            else:
                fails.append(p)
                print(f"  [FAIL  ] {p:36s} => wellformedness error ({elapsed}s)", flush=True)
    print(f"PHASE WF DONE: {ok}/{len(target_profiles)} OK in {time.time()-t0:.1f}s", flush=True)
    if fails:
        raise RuntimeError(f"Well-formedness failed for profiles: {fails}")


def get_compiled_lemmas(profile, flags=None, tamarin_bin=None, maude_bin=None):
    wf_log = os.path.join(REPO_DIR, "wellformedness", f"{profile}.wellformedness.log")
    txt = None
    if os.path.exists(wf_log):
        with open(wf_log, encoding="utf-8") as f:
            txt = f.read()
    if txt is None or not _is_clean_wf_text(txt):
        if flags is not None and tamarin_bin and maude_bin:
            _, ok, _, _ = run_wellformedness_one(profile, flags, tamarin_bin, maude_bin, force=True)
            if not ok:
                raise RuntimeError(f"Failed to generate clean well-formedness log for {profile}")
            with open(wf_log, encoding="utf-8") as f:
                txt = f.read()
        elif txt is None:
            raise FileNotFoundError(
                f"Missing {wf_log}. Run `--phase wf` first to generate well-formedness logs."
            )
        else:
            raise RuntimeError(
                f"Invalid/incomplete well-formedness log {wf_log}. Re-run `--phase wf --force`."
            )
    m_sep = re.search(r"(?m)^--- STDERR ---\r?$", txt)
    out_txt = txt[:m_sep.start()] if m_sep else txt
    lemmas = []
    in_sum = False
    for line in out_txt.splitlines():
        if "summary of summaries:" in line:
            in_sum = True
            continue
        if in_sum:
            if line.strip().startswith("====="):
                break
            m = re.match(r"\s+([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):", line)
            if m:
                lemmas.append((m.group(1), m.group(2)))
    return lemmas


def get_expected_failing_core_props(spec):
    """Return the 81 (profile, lemma) cells (72 core + 9 S3) routed to Stage 2a/2b."""
    failing = defaultdict(set)
    for p, entry in spec["profiles"].items():
        if entry["kind"] == "adversarial":
            for lemma in entry.get("direct_falsify", []):
                failing[p].add(lemma)
    return failing


def get_canonical_exec_for_profile(profile, spec):
    return list(spec["profiles"][profile].get("canonical_exec", []))


def get_canonical_reaches(spec):
    pairs = set()
    for p, entry in spec["profiles"].items():
        if entry["kind"] == "adversarial":
            for lemma in entry.get("canonical_reaches", []):
                pairs.add((p, lemma))
    return pairs


def parse_tamarin_stdout(txt):
    """Parse lemma -> (quant, outcome, steps) from Tamarin stdout/analysis.log."""
    out = {}
    for m in re.finditer(r"^\s+([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):\s+(.+?)\s*$", txt, re.M):
        lem, q, outcome = m.group(1), m.group(2), m.group(3).strip()
        if "analysis incomplete" in outcome:
            continue
        sm = re.search(r"\((\d+)\s+steps?\)", outcome)
        steps = int(sm.group(1)) if sm else 0
        out[lem] = {"quant": q, "outcome": outcome, "steps": steps}
    return out


def parse_time_stats(txt):
    wall_s = None
    wm = re.search(r"Elapsed \(wall clock\) time.*?:\s*(?:(\d+):)?(\d+):([\d.]+)", txt)
    if wm:
        h = int(wm.group(1)) if wm.group(1) else 0
        wall_s = round(h * 3600 + int(wm.group(2)) * 60 + float(wm.group(3)), 2)
    rss_kb = 0
    rm = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", txt)
    if rm:
        rss_kb = int(rm.group(1))
    return wall_s, rss_kb


def run_tamarin_cmd(core_cmd, cwd, timeout_s, tamarin_bin, maude_bin):
    cmd, py_timeout = falsify_v2.wrap_timed_command(core_cmd, timeout_s)
    t0 = time.time()
    try:
        p = subprocess.run(
            cmd, cwd=cwd, capture_output=True, text=True,
            env=falsify_v2.make_env(tamarin_bin, maude_bin), timeout=py_timeout,
        )
        rc, stdout, stderr = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as exc:
        rc = 124
        stdout = exc.stdout.decode("utf-8", "ignore") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", "ignore") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
    elapsed = round(time.time() - t0, 2)
    stderr_lines = stderr.splitlines()
    time_idx = next((i for i, l in enumerate(stderr_lines) if l.startswith("\tCommand being timed:")), None)
    tamarin_stderr = "\n".join(stderr_lines[:time_idx]) if time_idx is not None else stderr
    time_block = "\n".join(stderr_lines[time_idx:]) if time_idx is not None else ""
    return rc, stdout, tamarin_stderr, time_block, elapsed


def run_single_lemma(
    profile, lemma, flags, tamarin_bin, maude_bin,
    extra_args=None, timeout_s=600, ncpu=2, mem="20G", method="auto_single", force=False,
):
    run_name = f"{profile}__{lemma}"
    run_dir = os.path.join(REPO_DIR, "runs", run_name)
    os.makedirs(run_dir, exist_ok=True)
    meta_path = os.path.join(run_dir, "meta.json")
    if not force and os.path.exists(meta_path):
        with open(meta_path, encoding="utf-8") as f:
            meta = json.load(f)
        if meta.get("status") == "ok" and os.path.exists(os.path.join(run_dir, "result.spthy")):
            return run_name, meta, True

    for fn in ("meta.json", "result.spthy", "trace.dot", "trace.json", "injected.spthy"):
        fp = os.path.join(run_dir, fn)
        if os.path.exists(fp):
            os.remove(fp)

    core_cmd = [
        falsify_v2.bare_tool_name(tamarin_bin, "tamarin-prover"),
        os.path.relpath(SPTHY, run_dir),
        f"--with-maude={falsify_v2.bare_tool_name(maude_bin, 'maude')}",
        "--derivcheck-timeout=60",
        "--quiet",
    ] + [f"-D={fl}" for fl in flags] + [
        f"--prove={lemma}",
        "--open-chains=1000",
        "--saturation=1000",
        "--output=result.spthy",
        "--output-dot=trace.dot",
        "--output-json=trace.json",
    ] + (extra_args or []) + ["+RTS", f"-N{ncpu}", f"-M{mem}", "-RTS"]

    rc, stdout, tam_err, time_block, elapsed = run_tamarin_cmd(
        core_cmd, run_dir, timeout_s, tamarin_bin, maude_bin,
    )
    with open(os.path.join(run_dir, "analysis.log"), "w", encoding="utf-8") as f:
        f.write(stdout + ("\n" + time_block + "\n" if time_block else ""))
    with open(os.path.join(run_dir, "stderr.log"), "w", encoding="utf-8") as f:
        f.write(tam_err + ("\n" if tam_err and not tam_err.endswith("\n") else ""))

    parsed = parse_tamarin_stdout(stdout)
    wall_s, rss_kb = parse_time_stats(time_block)
    if wall_s is None:
        wall_s = elapsed
    dot_path = os.path.join(run_dir, "trace.dot")
    json_path = os.path.join(run_dir, "trace.json")
    dot_ok = os.path.exists(dot_path) and os.path.getsize(dot_path) > 0
    json_ok = _trace_json_has_graph(json_path)
    trace_exp = "yes" if (dot_ok and json_ok) else "no"
    if trace_exp != "yes":
        # Remove empty/stub trace exports (e.g., 0-byte trace.dot or 20-byte `{"graphs": []}` trace.json)
        for fp in (dot_path, json_path):
            if os.path.exists(fp):
                os.remove(fp)
    if rc == 0 and lemma in parsed:
        meta = {
            "status": "ok",
            "profile": profile,
            "lemma": lemma,
            "quant": parsed[lemma]["quant"],
            "outcome": parsed[lemma]["outcome"],
            "steps": parsed[lemma]["steps"],
            "wall_s": wall_s,
            "rss_kb": rss_kb,
            "trace": trace_exp,
            "method": method,
            "flags": flags,
        }
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)
        return run_name, meta, False
    meta = {
        "status": "fail",
        "profile": profile,
        "lemma": lemma,
        "rc": rc,
        "wall_s": wall_s,
        "rss_kb": rss_kb,
        "method": method,
    }
    return run_name, meta, False


def run_batch_profile(
    profile, flags, proves, tamarin_bin, maude_bin,
    batch_tag="main", extra_args=None, timeout_s=1800, ncpu=3, mem="24G", force=False,
):
    bdir = os.path.join(REPO_DIR, "batches", f"{profile}__{batch_tag}")
    os.makedirs(bdir, exist_ok=True)
    meta_path = os.path.join(bdir, "meta.json")
    if not force and os.path.exists(meta_path):
        with open(meta_path, encoding="utf-8") as f:
            meta = json.load(f)
        if (
            meta.get("status") == "ok"
            and os.path.exists(os.path.join(bdir, "result.spthy"))
            and set(proves).issubset(set(meta.get("results", {}).keys()))
        ):
            return profile, batch_tag, meta, True

    for fn in ("meta.json", "result.spthy"):
        fp = os.path.join(bdir, fn)
        if os.path.exists(fp):
            os.remove(fp)

    core_cmd = [
        falsify_v2.bare_tool_name(tamarin_bin, "tamarin-prover"),
        os.path.relpath(SPTHY, bdir),
        f"--with-maude={falsify_v2.bare_tool_name(maude_bin, 'maude')}",
        "--derivcheck-timeout=60",
        "--quiet",
    ] + [f"-D={fl}" for fl in flags] + [
        f"--prove={l}" for l in proves
    ] + [
        "--open-chains=1000",
        "--saturation=1000",
        "--output=result.spthy",
    ] + (extra_args or []) + ["+RTS", f"-N{ncpu}", f"-M{mem}", "-RTS"]

    rc, stdout, tam_err, time_block, elapsed = run_tamarin_cmd(
        core_cmd, bdir, timeout_s, tamarin_bin, maude_bin,
    )
    with open(os.path.join(bdir, "analysis.log"), "w", encoding="utf-8") as f:
        f.write(stdout + ("\n" + time_block + "\n" if time_block else ""))
    with open(os.path.join(bdir, "stderr.log"), "w", encoding="utf-8") as f:
        f.write(tam_err + ("\n" if tam_err and not tam_err.endswith("\n") else ""))

    parsed = parse_tamarin_stdout(stdout)
    wall_s, rss_kb = parse_time_stats(time_block)
    if wall_s is None:
        wall_s = elapsed

    missing = [l for l in proves if l not in parsed]
    if rc == 0 and not missing:
        meta = {
            "status": "ok",
            "profile": profile,
            "batch_tag": batch_tag,
            "wall_s": wall_s,
            "rss_kb": rss_kb,
            "n_lemmas": len(proves),
            "results": {l: parsed[l] for l in proves},
            "flags": flags,
            "method": "auto_seqdfs_batch" if (extra_args and "--stop-on-trace=SEQDFS" in extra_args) else "auto_batch",
        }
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)
        return profile, batch_tag, meta, False

    meta = {
        "status": "fail",
        "profile": profile,
        "batch_tag": batch_tag,
        "rc": rc,
        "wall_s": wall_s,
        "rss_kb": rss_kb,
        "missing": missing,
        "solved": len(parsed),
    }
    return profile, batch_tag, meta, False


def get_compiled_reuse_lemmas(flags):
    """Return the set of compiled `[reuse]` lemma names from oid4vci_multi.spthy for `flags`."""
    flags_set = set(flags)
    with open(SPTHY, encoding="utf-8") as f:
        orig_text = f.read()
    out = []
    depth = 0
    active = True
    for lineno, ln in enumerate(orig_text.splitlines(keepends=True), 1):
        s = ln.strip()
        if re.match(r"^#ifdef(?:\s|$)", s):
            depth += 1
            if depth > 1:
                raise ValueError(f"Nested #ifdef (depth={depth}) at line {lineno}")
            active = falsify_v2.eval_ifdef_expr(s[len("#ifdef"):].strip(), flags_set)
        elif re.match(r"^#endif(?:\s|$)", s):
            if s != "#endif":
                raise ValueError(f"Unexpected tokens after #endif at line {lineno}: {s!r}")
            depth -= 1
            if depth < 0:
                raise ValueError(f"Unmatched #endif at line {lineno}")
            active = True
        elif re.match(r"^#(else|elif|ifndef)\b", s):
            raise ValueError(f"Unsupported preprocessor directive at line {lineno}: {s!r}")
        elif active:
            out.append(ln)
    if depth != 0:
        raise ValueError(f"Unbalanced #ifdef/#endif (remaining depth={depth})")
    pp_nc = falsify_v2.strip_comments("".join(out))
    reuse = set()
    for m in re.finditer(
        r"^\s*lemma\s+([A-Za-z0-9_]+)\s*\[([^\]]*)\]\s*:\s*(?:exists-trace|all-traces)?\s*\"",
        pp_nc,
        re.M,
    ):
        if re.search(r"\breuse\b", m.group(2)):
            reuse.add(m.group(1))
    return reuse


def get_phase1_lemmas_for_profile(profile, flags, failing_set, tamarin_bin=None, maude_bin=None):
    compiled = [l for l, _ in get_compiled_lemmas(profile, flags, tamarin_bin, maude_bin)]
    reuse_set = get_compiled_reuse_lemmas(flags)
    helpers = [l for l in compiled if l in reuse_set or l.startswith("helper_")]
    helper_set = set(helpers)
    props_v = [l for l in compiled if l in CORE_PROPS and l not in failing_set and l not in helper_set]
    wits = [l for l in compiled if l.startswith("witness_") and l not in helper_set]
    sans = [l for l in compiled if l in SANITY_LEMMAS and l not in failing_set and l not in helper_set]
    return helpers, props_v, wits, sans


def run_phase0(profiles, spec, target_set, tamarin_bin, maude_bin, force=False):
    tasks = []
    for p in sorted(profiles):
        if p not in target_set or spec["profiles"][p]["kind"] != "exec":
            continue
        compiled = {l for l, _ in get_compiled_lemmas(p, profiles[p], tamarin_bin, maude_bin)}
        for l in spec["profiles"][p]["exec_lemmas"]:
            if l in compiled:
                tasks.append((p, l, profiles[p]))
    print(f"\n=== PHASE 0: EXEC PROFILES ({len(tasks)} trace-exported runs) ===", flush=True)
    t0 = time.time()
    ok = 0
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = [
            ex.submit(run_single_lemma, p, l, fl, tamarin_bin, maude_bin, None, 300, 1, "8G", "auto_single", force)
            for p, l, fl in tasks
        ]
        for f in as_completed(futs):
            rn, meta, cached = f.result()
            tag = "CACHED" if cached else "RUN"
            if meta["status"] == "ok":
                ok += 1
                print(f"  [{tag}] {rn:45s} => {meta['outcome']} ({meta['wall_s']}s, trace={meta['trace']})", flush=True)
            else:
                print(f"  [FAIL] {rn:45s} => rc={meta.get('rc')} ({meta['wall_s']}s)", flush=True)
    print(f"PHASE 0 DONE: {ok}/{len(tasks)} OK in {time.time()-t0:.1f}s", flush=True)
    assert ok == len(tasks), f"Phase 0 failed: {ok}/{len(tasks)}"


def run_phase1_group(
    group_name, prof_list, profiles, failing, tamarin_bin, maude_bin,
    workers, ncpu, mem, timeout_s, force=False,
):
    if not prof_list:
        return []
    print(f"\n=== PHASE 1 ({group_name}): {len(prof_list)} profiles (workers={workers}, -N{ncpu}, -M{mem}, to={timeout_s}s) ===", flush=True)
    t0 = time.time()
    jobs = []
    for p in sorted(prof_list):
        fl = profiles[p]
        helpers, props_v, wits, sans = get_phase1_lemmas_for_profile(p, fl, failing[p], tamarin_bin, maude_bin)
        jobs.append((p, fl, helpers + props_v + wits + sans, "main", None, timeout_s, ncpu, mem))

    ok, fails = 0, []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [
            ex.submit(run_batch_profile, p, fl, pr, tamarin_bin, maude_bin, bt, ea, to, nc, mm, force)
            for p, fl, pr, bt, ea, to, nc, mm in jobs
        ]
        for f in as_completed(futs):
            p, bt, meta, cached = f.result()
            tag = "CACHED" if cached else "RUN"
            if meta["status"] == "ok":
                ok += 1
                rss_gib = round(meta["rss_kb"] / 1048576, 2)
                anomalies = []
                for l, r in meta["results"].items():
                    if l in CORE_PROPS and "verified" not in r["outcome"]:
                        anomalies.append(f"UNEXP_CORE:{l}={r['outcome']}")
                pos_w = [l for l, r in meta["results"].items() if l.startswith("witness_") and "verified" in r["outcome"]]
                s3_out = meta["results"].get("sanity_wallet_uses_serving_as", {}).get("outcome", "")
                s3_tag = " S3=F" if "falsified" in s3_out else (" S3=V" if "verified" in s3_out else "")
                anom_s = f" !!ANOM={anomalies}" if anomalies else ""
                print(f"  [{tag:6s}] {p:32s} OK ({meta['n_lemmas']:2d} lems, {meta['wall_s']:6.1f}s, {rss_gib:4.1f}GiB) POS_W={len(pos_w)}{s3_tag}{anom_s}", flush=True)
            else:
                fails.append((p, bt, meta))
                print(f"  [FAIL  ] {p:32s} rc={meta.get('rc')} ({meta['wall_s']}s) solved={meta.get('solved')}", flush=True)
    print(f"PHASE 1 ({group_name}) DONE: {ok}/{len(jobs)} OK, {len(fails)} fails in {time.time()-t0:.1f}s", flush=True)
    return fails


def run_phase2a(profiles, failing, target_set, tamarin_bin, maude_bin, force=False):
    tasks = []
    for p in sorted(failing):
        if p not in target_set:
            continue
        for l in sorted(failing[p]):
            tasks.append((p, l, profiles[p]))
    print(f"\n=== PHASE 2a: Automatic SEQDFS Direct Falsification ({len(tasks)} cells) ===", flush=True)
    t0 = time.time()
    solved, pending = [], []
    with ThreadPoolExecutor(max_workers=6) as ex:
        fut_map = {}
        for p, l, fl in tasks:
            to = 900 if ("REFRESH" in fl or "DEFERRED" in fl) else 300
            mem = "28G" if ("REFRESH" in fl or "DEFERRED" in fl) else "16G"
            fut_map[
                ex.submit(
                    run_single_lemma, p, l, fl, tamarin_bin, maude_bin,
                    ["--stop-on-trace=SEQDFS"], to, 2, mem, "auto_seqdfs", force,
                )
            ] = (p, l)
        for f in as_completed(fut_map):
            p, l = fut_map[f]
            rn, meta, cached = f.result()
            tag = "CACHED" if cached else "RUN"
            if meta["status"] == "ok":
                solved.append((p, l, meta))
                print(f"  [{tag:6s}] {rn:52s} => {meta['outcome']} ({meta['wall_s']}s, trace={meta['trace']})", flush=True)
            else:
                pending.append((p, l))
                print(f"  [NEED2B] {rn:52s} => rc={meta.get('rc')} ({meta['wall_s']}s)", flush=True)
    print(f"PHASE 2a DONE: {len(solved)}/{len(tasks)} auto-solved, {len(pending)} need Stage 2b ({time.time()-t0:.1f}s)", flush=True)
    return pending


def _run_guided_single_cell(idx, p, l, fl, tamarin_bin, maude_bin):
    rn = f"{p}__{l}"
    out_dir = os.path.join(REPO_DIR, "runs", rn)
    os.makedirs(out_dir, exist_ok=True)
    for fn in ("meta.json", "result.spthy", "trace.dot", "trace.json", "injected.spthy"):
        fp = os.path.join(out_dir, fn)
        if os.path.exists(fp):
            os.remove(fp)

    port = _reserve_interactive_port()
    work_dir = tempfile.mkdtemp(prefix=f".iwork_{idx}_{os.getpid()}_", dir=REPO_DIR)
    ts = time.time()
    try:
        load_to = 900 if ("REFRESH" in fl or "DEFERRED" in fl) else 360
        proof, msg = falsify_v2.falsify_one_lemma(
            SPTHY, fl, l, work_dir, port,
            max_steps=220, load_timeout=load_to,
            tamarin_bin=tamarin_bin, maude_bin=maude_bin,
        )
    finally:
        _release_interactive_port(port)
        shutil.rmtree(work_dir, ignore_errors=True)

    if not proof:
        return rn, False, f"search_failed({msg}, {time.time()-ts:.1f}s)"
    chk_to = 900 if ("REFRESH" in fl or "DEFERRED" in fl) else 420
    verified, info = falsify_v2.batch_kernel_verify(
        SPTHY, fl, l, proof, out_dir,
        timeout_s=chk_to, tamarin_bin=tamarin_bin, maude_bin=maude_bin,
    )
    if not verified:
        return rn, False, f"kernel_check_failed({info})"
    meta = {
        "status": "ok",
        "profile": p,
        "lemma": l,
        "quant": info["quant"],
        "outcome": info["outcome"],
        "steps": info["steps"],
        "wall_s": info["wall_s"],
        "rss_kb": info["rss_kb"],
        "trace": info["trace"],
        "method": "guided_kernel_checked",
        "search_note": msg,
        "flags": fl,
    }
    with open(os.path.join(out_dir, "meta.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2)
    return rn, True, f"{meta['outcome']} (search={msg}, kernel={meta['wall_s']}s, trace={meta['trace']})"


def run_phase2b(profiles, failing, target_set, tamarin_bin, maude_bin, force=False):
    pending = []
    for p in sorted(failing):
        if p not in target_set:
            continue
        for l in sorted(failing[p]):
            rn = f"{p}__{l}"
            rdir = os.path.join(REPO_DIR, "runs", rn)
            meta_path = os.path.join(rdir, "meta.json")
            if not force and os.path.exists(meta_path):
                with open(meta_path, encoding="utf-8") as f:
                    m = json.load(f)
                if m.get("status") == "ok" and os.path.exists(os.path.join(rdir, "result.spthy")):
                    continue
            pending.append((p, l, profiles[p]))
    print(f"\n=== PHASE 2b: Interactive-Guided + Batch-Kernel-Checked Falsification ({len(pending)} cells) ===", flush=True)
    if not pending:
        return []
    t0 = time.time()
    ok, still_failed = 0, []

    with ThreadPoolExecutor(max_workers=5) as ex:
        futs = [
            ex.submit(_run_guided_single_cell, i, p, l, fl, tamarin_bin, maude_bin)
            for i, (p, l, fl) in enumerate(pending)
        ]
        for f in as_completed(futs):
            rn, good, desc = f.result()
            if good:
                ok += 1
                print(f"  [VERIFIED] {rn:52s} => {desc}", flush=True)
            else:
                still_failed.append((rn, desc))
                print(f"  [FAILED  ] {rn:52s} => {desc}", flush=True)
    print(f"PHASE 2b DONE: {ok}/{len(pending)} kernel-verified, {len(still_failed)} failed ({time.time()-t0:.1f}s)", flush=True)
    return still_failed


def run_phase2c(profiles, spec, target_set, tamarin_bin, maude_bin, force=False):
    """Export individual .dot/.json traces for POS witnesses, canonical exec_*, and canonical reach_cap_*."""
    wanted = {(p, l) for p, l in get_canonical_reaches(spec) if p in target_set}
    missing_batches = []
    for p in sorted(profiles):
        if p not in target_set or spec["profiles"][p]["kind"] != "adversarial":
            continue
        for exl in get_canonical_exec_for_profile(p, spec):
            wanted.add((p, exl))
        mp = os.path.join(REPO_DIR, "batches", f"{p}__main", "meta.json")
        if os.path.exists(mp):
            with open(mp, encoding="utf-8") as f:
                m = json.load(f)
            for l, r in m.get("results", {}).items():
                if l.startswith("witness_") and "verified" in r["outcome"]:
                    wanted.add((p, l))
        else:
            missing_batches.append(p)

    if missing_batches:
        print(
            f"  [WARN] Phase 1 batch meta.json missing for {len(missing_batches)} profile(s) "
            f"(POS witnesses not discovered for: {missing_batches[:5]}{'...' if len(missing_batches) > 5 else ''})",
            flush=True,
        )

    new_reply_reaches = {
        "reach_cap_authz_reply", "reach_cap_authz_noiss_reply",
        "reach_cap_token_rt_reply", "reach_cap_defer_tx_reply",
    }
    tasks = [(p, l, profiles[p]) for p, l in sorted(wanted)]
    light_tasks = [t for t in tasks if "REFRESH" not in t[2] and "DEFERRED" not in t[2]]
    heavy_tasks = [t for t in tasks if "REFRESH" in t[2] or "DEFERRED" in t[2]]
    print(f"\n=== PHASE 2c: Individual Trace Exports ({len(tasks)} total: {len(light_tasks)} light/std + {len(heavy_tasks)} heavy) ===", flush=True)
    t0 = time.time()
    ok = 0
    retry_seqdfs = []
    retry_guided = []
    fails = []

    def run_group(tlist, workers, ncpu, mem, to, force_seqdfs=False):
        nonlocal ok
        if not tlist:
            return
        with ThreadPoolExecutor(max_workers=workers) as ex:
            fut_map = {}
            for p, l, fl in tlist:
                use_seqdfs = force_seqdfs or (l in new_reply_reaches)
                extra = ["--stop-on-trace=SEQDFS"] if use_seqdfs else None
                meth = "auto_seqdfs" if use_seqdfs else "auto_single"
                fut_map[
                    ex.submit(
                        run_single_lemma, p, l, fl, tamarin_bin, maude_bin,
                        extra, to, ncpu, mem, meth, force if not force_seqdfs else True,
                    )
                ] = (p, l, fl, use_seqdfs)
            for f in as_completed(fut_map):
                p, l, fl, used_seqdfs = fut_map[f]
                rn, meta, cached = f.result()
                tag = "CACHED" if cached else "RUN"
                if meta["status"] == "ok" and meta["trace"] == "yes":
                    ok += 1
                    print(f"  [{tag:6s}] {rn:52s} => {meta['outcome']} ({meta['wall_s']}s, trace=yes)", flush=True)
                elif not used_seqdfs:
                    retry_seqdfs.append((p, l, fl))
                    print(f"  [RETRY ] {rn:52s} => auto_single failed; queueing SEQDFS retry", flush=True)
                else:
                    retry_guided.append((p, l, fl))
                    print(f"  [RETRY ] {rn:52s} => SEQDFS failed; queueing Stage-2b guided fallback", flush=True)

    run_group(light_tasks, workers=7, ncpu=2, mem="18G", to=420)
    run_group(heavy_tasks, workers=4, ncpu=3, mem="30G", to=900)

    if retry_seqdfs:
        print(f"  Retrying {len(retry_seqdfs)} trace export(s) with --stop-on-trace=SEQDFS...", flush=True)
        light_r = [t for t in retry_seqdfs if "REFRESH" not in t[2] and "DEFERRED" not in t[2]]
        heavy_r = [t for t in retry_seqdfs if "REFRESH" in t[2] or "DEFERRED" in t[2]]
        run_group(light_r, workers=6, ncpu=2, mem="18G", to=420, force_seqdfs=True)
        run_group(heavy_r, workers=3, ncpu=3, mem="30G", to=900, force_seqdfs=True)

    if retry_guided:
        print(f"  Falling back to guided kernel-checked search for {len(retry_guided)} trace export(s)...", flush=True)
        with ThreadPoolExecutor(max_workers=4) as ex:
            futs = [
                ex.submit(_run_guided_single_cell, i, p, l, fl, tamarin_bin, maude_bin)
                for i, (p, l, fl) in enumerate(retry_guided)
            ]
            for f in as_completed(futs):
                rn, good, desc = f.result()
                if good:
                    ok += 1
                    print(f"  [GUIDED] {rn:52s} => {desc}", flush=True)
                else:
                    fails.append((rn, desc))
                    print(f"  [FAIL  ] {rn:52s} => {desc}", flush=True)

    print(f"PHASE 2c DONE: {ok}/{len(tasks)} exported with trace=yes, {len(fails)} fails ({time.time()-t0:.1f}s)", flush=True)
    return fails


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for ch in iter(lambda: f.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


def build_manifest(profiles, spec):
    print("\n=== PHASE 3: Building Complete manifest.txt ===", flush=True)
    canon_reaches = get_canonical_reaches(spec)
    rows = []
    for p in sorted(profiles):
        fl = profiles[p]
        entry = spec["profiles"][p]
        compiled = get_compiled_lemmas(p)
        if entry["kind"] == "exec":
            exec_set = set(entry["exec_lemmas"])
            target_lemmas = [l for l, _ in compiled if l in exec_set]
        else:
            canon_execs = set(get_canonical_exec_for_profile(p, spec))
            reuse_set = get_compiled_reuse_lemmas(fl)
            target_lemmas = [
                l for l, _ in compiled
                if l in reuse_set or l.startswith("helper_") or l in CORE_PROPS or l.startswith("witness_")
                or l in SANITY_LEMMAS or l in canon_execs or (p, l) in canon_reaches
            ]

        batch_data = {}
        mp = os.path.join(REPO_DIR, "batches", f"{p}__main", "meta.json")
        if os.path.exists(mp):
            with open(mp, encoding="utf-8") as f:
                m = json.load(f)
            if m.get("status") == "ok":
                for l, r in m["results"].items():
                    batch_data[l] = (f"batches/{p}__main", r, m["wall_s"], m["rss_kb"], m["method"])

        for l in target_lemmas:
            rn = f"{p}__{l}"
            rmp = os.path.join(REPO_DIR, "runs", rn, "meta.json")
            if os.path.exists(rmp):
                with open(rmp, encoding="utf-8") as f:
                    rm = json.load(f)
                if rm.get("status") == "ok":
                    rows.append((
                        f"runs/{rn}", p, l, rm["quant"], rm["outcome"], rm["steps"],
                        rm["wall_s"], rm["rss_kb"], rm["trace"], rm["method"], " ".join(fl),
                    ))
                    continue
            if l in batch_data:
                bpath, r, bw, brss, bmeth = batch_data[l]
                rows.append((
                    bpath, p, l, r["quant"], r["outcome"], r["steps"],
                    bw, brss, "no", bmeth, " ".join(fl),
                ))
            else:
                rows.append((
                    "MISSING", p, l, "unknown", "MISSING", 0, 0.0, 0, "no", "missing", " ".join(fl),
                ))

    model_sha = sha256_file(SPTHY)
    spec_sha = sha256_file(SPEC)
    lines = [
        "# OpenID4VCI 1.1 Multi-Principal Tamarin Verification Campaign Manifest",
        f"# Model SHA-256: {model_sha}",
        f"# Spec  SHA-256: {spec_sha}",
        "#",
        "# Columns: artifact_path | profile | lemma | quantifier | outcome | steps | wall_s | max_rss_kb | trace_exported | method | flags",
    ]
    for r in rows:
        lines.append(" | ".join(str(x) for x in r))
    man_path = os.path.join(REPO_DIR, "manifest.txt")
    with open(man_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    missing_cnt = sum(1 for r in rows if r[4] == "MISSING")
    print(f"Wrote {man_path}: {len(rows)} entries across {len(profiles)} profiles (missing={missing_cnt})", flush=True)
    return rows, missing_cnt


def main():
    ap = argparse.ArgumentParser(
        description="Self-contained Tamarin 1.12.0 verification campaign runner for multi-principal OpenID4VCI 1.1."
    )
    ap.add_argument(
        "--phase",
        choices=["wf", "phase0", "phase1_pac", "phase1_std", "phase1_hvy", "phase2a", "phase2b", "phase2c", "manifest", "all"],
        required=True,
    )
    ap.add_argument("--force", action="store_true", help="Re-run even if cached outputs exist.")
    ap.add_argument("--tamarin", default=None, help="Path to tamarin-prover (overrides TAMARIN_BIN / PATH).")
    ap.add_argument("--maude", default=None, help="Path to maude (overrides MAUDE_BIN / PATH).")
    ap.add_argument(
        "--profile", default=None,
        help="Optional comma-separated profile name(s) to restrict execution phases (not valid with --phase manifest).",
    )
    args = ap.parse_args()

    profiles, spec = load_profiles_spec()
    failing = get_expected_failing_core_props(spec)

    if args.profile:
        if args.phase == "manifest":
            ap.error("--profile cannot be combined with --phase manifest (manifest always covers all 64 profiles).")
        requested = [p.strip() for p in args.profile.split(",") if p.strip()]
        unknown = [p for p in requested if p not in profiles]
        if unknown:
            ap.error(f"Unknown profile(s): {unknown}")
        target_set = set(requested)
    else:
        target_set = set(profiles.keys())

    adv_profiles = [p for p in sorted(profiles) if spec["profiles"][p]["kind"] == "adversarial" and p in target_set]
    pac_only = [p for p in adv_profiles if "AC" not in profiles[p]]
    heavy = [p for p in adv_profiles if any(k in profiles[p] for k in ("SCOPE_ONLY", "REFRESH", "DEFERRED"))]
    std_ac_full = [p for p in adv_profiles if p not in pac_only and p not in heavy]
    exec_cnt = sum(1 for p in target_set if spec["profiles"][p]["kind"] == "exec")
    fail_cnt = sum(len(failing[p]) for p in target_set)
    print(
        f"Loaded {len(profiles)} profiles from profiles.json "
        f"(selected={len(target_set)}: {exec_cnt} EXEC + {len(pac_only)} PAC-only + "
        f"{len(std_ac_full)} std AC/FULL + {len(heavy)} heavy | {fail_cnt} direct-falsify cells)",
        flush=True,
    )

    tamarin_bin = None
    maude_bin = None
    if args.phase != "manifest":
        tamarin_bin = falsify_v2.resolve_tamarin(args.tamarin)
        maude_bin = falsify_v2.resolve_maude(args.maude)
        print(f"Using Tamarin: {tamarin_bin}", flush=True)
        print(f"Using Maude  : {maude_bin}", flush=True)

    had_failure = False

    if args.phase in ("wf", "all"):
        run_phase_wf(profiles, sorted(target_set), tamarin_bin, maude_bin, args.force)
    if args.phase in ("phase0", "all"):
        run_phase0(profiles, spec, target_set, tamarin_bin, maude_bin, args.force)
    if args.phase in ("phase1_pac", "all"):
        if args.phase == "phase1_pac" and not pac_only:
            print("No selected profiles belong to phase1_pac (PAC-only adversarial profiles).", flush=True)
        elif run_phase1_group("PAC-only", pac_only, profiles, failing, tamarin_bin, maude_bin, workers=6, ncpu=2, mem="12G", timeout_s=600, force=args.force):
            had_failure = True
    if args.phase in ("phase1_std", "all"):
        if args.phase == "phase1_std" and not std_ac_full:
            print("No selected profiles belong to phase1_std (standard AC/FULL adversarial profiles).", flush=True)
        elif run_phase1_group("Std AC/FULL", std_ac_full, profiles, failing, tamarin_bin, maude_bin, workers=5, ncpu=3, mem="20G", timeout_s=1800, force=args.force):
            had_failure = True
    if args.phase in ("phase1_hvy", "all"):
        if args.phase == "phase1_hvy" and not heavy:
            print("No selected profiles belong to phase1_hvy (SCOPE_ONLY/REFRESH/DEFERRED adversarial profiles).", flush=True)
        else:
            scope_p = [p for p in heavy if "SCOPE_ONLY" in profiles[p]]
            rd_p = [p for p in heavy if "SCOPE_ONLY" not in profiles[p]]
            if run_phase1_group("Heavy SCOPE", scope_p, profiles, failing, tamarin_bin, maude_bin, workers=4, ncpu=4, mem="24G", timeout_s=2400, force=args.force):
                had_failure = True
            if run_phase1_group("Heavy REF/DEF", rd_p, profiles, failing, tamarin_bin, maude_bin, workers=2, ncpu=6, mem="36G", timeout_s=3600, force=args.force):
                had_failure = True
    if args.phase in ("phase2a", "all"):
        run_phase2a(profiles, failing, target_set, tamarin_bin, maude_bin, args.force)
    if args.phase in ("phase2b", "all"):
        # In `--phase all`, phase2a just ran (with `args.force`, invalidating stale meta.json on failure),
        # so phase2b should only process remaining unsolved cells rather than overwriting fresh phase2a proofs.
        p2b_force = args.force if args.phase == "phase2b" else False
        if run_phase2b(profiles, failing, target_set, tamarin_bin, maude_bin, p2b_force):
            had_failure = True
    if args.phase in ("phase2c", "all"):
        if run_phase2c(profiles, spec, target_set, tamarin_bin, maude_bin, args.force):
            had_failure = True
    if args.phase == "manifest" or (args.phase == "all" and not args.profile):
        _, missing_cnt = build_manifest(profiles, spec)
        if missing_cnt > 0:
            had_failure = True
    elif args.phase == "all" and args.profile:
        print("\nSkipping manifest.txt rebuild because --profile subset was specified.", flush=True)

    if had_failure:
        sys.exit(1)


if __name__ == "__main__":
    main()
