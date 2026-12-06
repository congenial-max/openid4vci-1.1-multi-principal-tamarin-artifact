#!/usr/bin/env python3
"""
Standalone automated integrity audit & statistics generator for the multi-principal
OpenID4VCI 1.1 Tamarin 1.12.0 verification artifact.

Completely self-contained: resolves all paths relative to the repository root (or --root),
requires only Python 3 standard library, and verifies:
  1. 64/64 profiles (55 adversarial + 9 EXEC), profiles.json <-> manifest.txt flag parity,
     64/64 clean well-formedness logs (0 warnings, 0 errors), and exact 1-to-1 target-lemma
     completeness across all 1,929 expected entries (0 missing/unexpected/duplicate/timeout).
  2. 498/498 adversarial core properties directly V or F; 55/55 adversarial S3 directly V or F;
     17/17 EXEC, 55/55 adversarial canonical exec_*, and 33/33 canonical reach_cap_* verified.
  3. Verbatim manifest.txt <-> analysis.log (quantifier, outcome, steps) parity for all 1,929
     entries, 0 `sorry` and 0 `SOLVED // trace found` on all complete proofs (V all-traces +
     NEG exists-trace), `SOLVED // trace found` on all F/POS proofs, and 0 `unannotated` steps.
  4. 100% of guided_kernel_checked proofs: verbatim model diff against oid4vci_multi.spthy,
     0 `unannotated`, expected outcome in analysis.log, non-empty trace.dot & non-empty JSON graph.
  5. 100% structured JSON rule-node coverage across exported traces (87/87 unique rules,
     non-empty graph validation on every exported trace.json, explicitly checking all 4
     wait-pattern adversary reply rules & all 5 Wallet wait patterns).
  6. Exact adversarial distance-1 ablation pairs & full stats summary.
  7. Strict SHA-256 checks for bundled model & specification files against toolchain.txt and
     manifest.txt headers, plus recorded 64-hex upstream toolchain digests (and optional local
     binary check if tamarin-prover / maude are installed).
"""
import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import sys
from collections import Counter, defaultdict

DEFAULT_ROOT = os.path.dirname(os.path.abspath(__file__))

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


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for ch in iter(lambda: f.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


def parse_manifest(man_path):
    rows = []
    headers = {}
    with open(man_path, encoding="utf-8") as f:
        for ln in f:
            ln = ln.strip()
            if not ln:
                continue
            if ln.startswith("#"):
                m = re.match(r"^#\s*(Model|Spec)\s+SHA-256:\s*([0-9a-f]{64})\s*$", ln)
                if m:
                    headers[m.group(1)] = m.group(2)
                continue
            parts = [x.strip() for x in ln.split("|")]
            rows.append({
                "path": parts[0],
                "profile": parts[1],
                "lemma": parts[2],
                "quant": parts[3],
                "outcome": parts[4],
                "steps": int(parts[5]),
                "wall_s": float(parts[6]),
                "rss_kb": int(parts[7]),
                "trace": parts[8],
                "method": parts[9],
                "flags": parts[10].split(),
            })
    return rows, headers


def parse_wf_lemmas(wf_txt):
    lemmas = []
    in_sum = False
    for line in wf_txt.splitlines():
        if "summary of summaries:" in line:
            in_sum = True
            continue
        if in_sum:
            m = re.match(r"\s+([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):", line)
            if m:
                lemmas.append((m.group(1), m.group(2)))
    return lemmas


def parse_analysis_log_summaries(log_txt):
    out = {}
    for m in re.finditer(r"^\s+([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):\s+(.+?)\s*$", log_txt, re.M):
        lem, q, outcome = m.group(1), m.group(2), m.group(3).strip()
        if "analysis incomplete" in outcome:
            continue
        sm = re.search(r"\((\d+)\s+steps?\)", outcome)
        steps = int(sm.group(1)) if sm else 0
        out[lem] = (q, outcome, steps)
    return out


def validate_trace_json(json_path):
    """Return (is_valid_nonempty, parsed_data_or_none)."""
    if not (os.path.exists(json_path) and os.path.getsize(json_path) > 0):
        return False, None
    try:
        with open(json_path, encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        return False, None
    graphs = data.get("graphs", [])
    if not isinstance(graphs, list) or not any(g.get("jgNodes") for g in graphs if isinstance(g, dict)):
        return False, data
    return True, data


def _is_executable(path):
    return bool(path) and os.path.isfile(path) and os.access(path, os.X_OK)


def discover_optional_binary(env_var, exe_name, fallback_path=None):
    cand = os.environ.get(env_var)
    if cand:
        expanded = os.path.expanduser(cand.strip())
        has_sep = (os.path.sep in expanded) or (os.path.altsep and os.path.altsep in expanded)
        resolved = expanded if has_sep else shutil.which(expanded)
        if _is_executable(resolved):
            return os.path.abspath(resolved), None
        return None, f"{env_var} is set ({cand}) but not executable"
    found = shutil.which(exe_name)
    if found:
        return os.path.abspath(found), None
    if fallback_path and _is_executable(fallback_path):
        return os.path.abspath(fallback_path), None
    return None, None


def main():
    ap = argparse.ArgumentParser(description="Audit integrity of the OpenID4VCI 1.1 Tamarin artifact.")
    ap.add_argument("--root", default=DEFAULT_ROOT, help="Repository root directory (default: script directory).")
    args = ap.parse_args()

    root = os.path.abspath(args.root)
    sp_path = os.path.join(root, "oid4vci_multi.spthy")
    spec_path = os.path.join(root, "openid-4-verifiable-credential-issuance-1_1_commit-9115217.md")
    man_path = os.path.join(root, "manifest.txt")
    tc_path = os.path.join(root, "toolchain.txt")
    prof_path = os.path.join(root, "profiles.json")

    failures = []

    rows, man_headers = parse_manifest(man_path)
    profs = {}
    by_prof = defaultdict(dict)
    dup_rows = []
    for r in rows:
        if r["profile"] in profs and profs[r["profile"]] != r["flags"]:
            failures.append(f"inconsistent flags within manifest for {r['profile']}")
        profs[r["profile"]] = r["flags"]
        if r["lemma"] in by_prof[r["profile"]]:
            dup_rows.append((r["profile"], r["lemma"]))
        by_prof[r["profile"]][r["lemma"]] = r

    adv_profs = sorted(p for p, fl in profs.items() if "EXEC" not in fl)
    exec_profs = sorted(p for p, fl in profs.items() if "EXEC" in fl)
    print("=== 1. PROFILES & MANIFEST OVERVIEW ===")
    print(f"Repository root: {root}")
    print(f"Total profiles: {len(profs)} ({len(adv_profs)} adversarial + {len(exec_profs)} EXEC)")
    print(f"Total manifest entries: {len(rows)}")
    if dup_rows:
        print(f"Duplicate manifest rows: {len(dup_rows)} (sample: {dup_rows[:5]})")
        failures.append(f"duplicate manifest rows: {len(dup_rows)}")

    # Cross-check profiles.json <-> manifest.txt parity
    pdoc = None
    if os.path.exists(prof_path):
        with open(prof_path, encoding="utf-8") as f:
            pdoc = json.load(f)
        spec_profs = {p: e["flags"] for p, e in pdoc.get("profiles", {}).items()}
        prof_parity = (spec_profs == profs)
        print(f"profiles.json <-> manifest.txt parity: {'MATCH' if prof_parity else 'MISMATCH'} ({len(spec_profs)} profiles)")
        if not prof_parity:
            failures.append("profiles.json does not match manifest.txt profile flags")
    else:
        print("profiles.json: MISSING")
        failures.append("profiles.json missing")

    # Check WF logs and parse compiled lemmas
    wf_bad = []
    wf_compiled = {}
    all_check_profs = sorted(set(profs) | (set(pdoc.get("profiles", {})) if pdoc else set()))
    for p in all_check_profs:
        wfp = os.path.join(root, "wellformedness", f"{p}.wellformedness.log")
        if not os.path.exists(wfp):
            wf_bad.append((p, "missing"))
            continue
        with open(wfp, encoding="utf-8") as f:
            t = f.read()
        if "All wellformedness checks were successful." not in t:
            wf_bad.append((p, "no_success_banner"))
        if "WARNING:" in t:
            wf_bad.append((p, "has_warning"))
        wf_compiled[p] = parse_wf_lemmas(t)
    print(f"Well-formedness logs: {len(all_check_profs) - len(wf_bad)}/{len(all_check_profs)} clean | bad={wf_bad}")
    if wf_bad:
        failures.append(f"wellformedness issues: {len(wf_bad)}")

    # Verify exact 1-to-1 target-lemma completeness against profiles.json + compiled WF logs
    if pdoc:
        expected_pairs = set()
        for p, entry in pdoc.get("profiles", {}).items():
            compiled = [l for l, _ in wf_compiled.get(p, [])]
            if entry["kind"] == "exec":
                exec_set = set(entry.get("exec_lemmas", []))
                for l in compiled:
                    if l in exec_set:
                        expected_pairs.add((p, l))
            else:
                canon_execs = set(entry.get("canonical_exec", []))
                canon_reaches = set(entry.get("canonical_reaches", []))
                for l in compiled:
                    if (
                        l.startswith("helper_")
                        or l in CORE_PROPS
                        or l.startswith("witness_")
                        or l in SANITY_LEMMAS
                        or l in canon_execs
                        or l in canon_reaches
                    ):
                        expected_pairs.add((p, l))
        manifest_pairs = {(r["profile"], r["lemma"]) for r in rows}
        missing_pairs = sorted(expected_pairs - manifest_pairs)
        extra_pairs = sorted(manifest_pairs - expected_pairs)
        print(
            f"Expected target-lemma coverage: {len(manifest_pairs & expected_pairs)}/{len(expected_pairs)} present "
            f"(missing={len(missing_pairs)}, unexpected={len(extra_pairs)})"
        )
        if missing_pairs:
            print("  MISSING PAIRS (sample):", missing_pairs[:10])
            failures.append(f"missing expected manifest entries: {len(missing_pairs)}")
        if extra_pairs:
            print("  UNEXPECTED PAIRS (sample):", extra_pairs[:10])
            failures.append(f"unexpected manifest entries: {len(extra_pairs)}")

    # Check missing/timeouts/incomplete
    bad_rows = [r for r in rows if any(k in r["outcome"] for k in ("MISSING", "TIMEOUT", "FAIL", "incomplete"))]
    print(f"Bad/missing/timeout rows: {len(bad_rows)}")
    for b in bad_rows[:10]:
        print("  BAD:", b)
    if bad_rows:
        failures.append(f"bad/missing/timeout manifest rows: {len(bad_rows)}")

    # Outcome & method breakdown
    cats = Counter()
    methods = Counter()
    for r in rows:
        methods[r["method"]] += 1
        if r["quant"] == "all-traces":
            if "verified" in r["outcome"]:
                cats["V"] += 1
            elif "falsified" in r["outcome"]:
                cats["F"] += 1
        elif r["quant"] == "exists-trace":
            if "verified" in r["outcome"]:
                cats["POS"] += 1
            elif "falsified" in r["outcome"]:
                cats["NEG"] += 1
    print(f"Outcomes: {dict(cats)} (sum={sum(cats.values())})")
    print(f"Methods : {dict(methods)}")
    if sum(cats.values()) != len(rows):
        failures.append(f"unclassified outcome rows: {len(rows) - sum(cats.values())}")

    # Check 498/498 adversarial core properties, 55/55 S3, 17/17 EXEC, 55/55 adv exec_*, 33/33 reach_cap_*
    print("\n=== 2. CORE PROPERTY, SANITY & EXECUTABILITY COMPLETENESS ===")
    core_v, core_f, core_miss = 0, 0, []
    core_f_methods = Counter()
    for p in adv_profs:
        fl = profs[p]
        exp_core = [c for c in CORE_PROPS if c != "issuer_state_origin" or "ISSUER_STATE" in fl]
        for c in exp_core:
            if c not in by_prof[p]:
                core_miss.append((p, c))
            else:
                r = by_prof[p][c]
                if "verified" in r["outcome"]:
                    core_v += 1
                elif "falsified" in r["outcome"]:
                    core_f += 1
                    core_f_methods[r["method"]] += 1
                else:
                    core_miss.append((p, c))
    print(f"Adversarial core properties: {core_v + core_f} total -> {core_v} V, {core_f} F, {len(core_miss)} missing")
    print(f"Direct F methods (core props): {dict(core_f_methods)}")
    if core_miss:
        failures.append(f"missing core properties: {len(core_miss)}")

    s3_v = sum(1 for p in adv_profs if "verified" in by_prof[p].get("sanity_wallet_uses_serving_as", {}).get("outcome", ""))
    s3_f = sum(1 for p in adv_profs if "falsified" in by_prof[p].get("sanity_wallet_uses_serving_as", {}).get("outcome", ""))
    print(f"Adversarial S3: {s3_v + s3_f}/{len(adv_profs)} -> {s3_v} V, {s3_f} F")
    if s3_v + s3_f != len(adv_profs):
        failures.append(f"incomplete S3 coverage: {s3_v + s3_f}/{len(adv_profs)}")

    if pdoc:
        exec_exp = [(p, l) for p, e in sorted(pdoc["profiles"].items()) if e["kind"] == "exec" for l in e.get("exec_lemmas", [])]
        exec_ok = sum(1 for p, l in exec_exp if "verified" in by_prof[p].get(l, {}).get("outcome", ""))
        adv_exec_exp = [(p, l) for p, e in sorted(pdoc["profiles"].items()) if e["kind"] == "adversarial" for l in e.get("canonical_exec", [])]
        adv_exec_ok = sum(1 for p, l in adv_exec_exp if "verified" in by_prof[p].get(l, {}).get("outcome", ""))
        reach_exp = [(p, l) for p, e in sorted(pdoc["profiles"].items()) if e["kind"] == "adversarial" for l in e.get("canonical_reaches", [])]
        reach_ok = sum(1 for p, l in reach_exp if "verified" in by_prof[p].get(l, {}).get("outcome", ""))
        print(f"Executability & capability reachability: EXEC={exec_ok}/{len(exec_exp)}, adv exec_*={adv_exec_ok}/{len(adv_exec_exp)}, reach_cap_*={reach_ok}/{len(reach_exp)}")
        if exec_ok != len(exec_exp):
            failures.append(f"unverified EXEC lemmas: {exec_ok}/{len(exec_exp)}")
        if adv_exec_ok != len(adv_exec_exp):
            failures.append(f"unverified adversarial canonical exec_*: {adv_exec_ok}/{len(adv_exec_exp)}")
        if reach_ok != len(reach_exp):
            failures.append(f"unverified canonical reach_cap_*: {reach_ok}/{len(reach_exp)}")

    # Check manifest <-> analysis.log verbatim parity, 0 `sorry` and 0 `SOLVED // trace found` on complete proofs,
    # `SOLVED // trace found` on all F/POS proofs, 0 `unannotated` across all entries, and trace files for trace=yes.
    print("\n=== 3. ZERO-SORRY, LOG PARITY & COMPLETE PROOF-TREE AUDIT ===")
    spthy_cache = {}
    log_cache = {}
    sorry_fails = []
    spurious_solved_fails = []
    trace_marker_fails = []
    unann_fails = []
    log_parity_fails = []
    manifest_trace_fails = []
    checked_proofs = 0
    for r in rows:
        art_dir = os.path.join(root, r["path"])
        lp = os.path.join(art_dir, "analysis.log")
        if lp not in log_cache:
            if os.path.exists(lp):
                with open(lp, encoding="utf-8") as f:
                    log_cache[lp] = parse_analysis_log_summaries(f.read())
            else:
                log_cache[lp] = {}
        log_entry = log_cache[lp].get(r["lemma"])
        expected_tuple = (r["quant"], r["outcome"], r["steps"])
        if log_entry != expected_tuple:
            log_parity_fails.append((r["profile"], r["lemma"], expected_tuple, log_entry))

        rp = os.path.join(art_dir, "result.spthy")
        if rp not in spthy_cache:
            if os.path.exists(rp):
                with open(rp, encoding="utf-8") as f:
                    spthy_cache[rp] = f.read()
            else:
                spthy_cache[rp] = ""
        sp_txt_r = spthy_cache[rp]
        m_blk = re.search(
            rf"^lemma {re.escape(r['lemma'])}\b[^\n]*:\n(.*?)(?=^lemma |^restriction |^rule |^end\b)",
            sp_txt_r, re.M | re.S,
        )
        if not m_blk:
            sorry_fails.append((r["profile"], r["lemma"], "LEMMA_NOT_FOUND"))
            continue
        blk = m_blk.group(1)
        if "unannotated" in blk:
            unann_fails.append((r["profile"], r["lemma"]))
        needs_complete_tree = (
            (r["quant"] == "all-traces" and "verified" in r["outcome"])
            or (r["quant"] == "exists-trace" and "falsified" in r["outcome"])
        )
        if needs_complete_tree:
            checked_proofs += 1
            if re.search(r"\bsorry\b", blk):
                sorry_fails.append((r["profile"], r["lemma"], "HAS_SORRY"))
            if "SOLVED // trace found" in blk:
                spurious_solved_fails.append((r["profile"], r["lemma"]))
        else:
            if "SOLVED // trace found" not in blk:
                trace_marker_fails.append((r["profile"], r["lemma"]))

        if r["trace"] == "yes":
            dot_p = os.path.join(art_dir, "trace.dot")
            json_p = os.path.join(art_dir, "trace.json")
            dot_ok = os.path.exists(dot_p) and os.path.getsize(dot_p) > 0
            json_ok, _ = validate_trace_json(json_p)
            if not (dot_ok and json_ok):
                manifest_trace_fails.append((r["profile"], r["lemma"], dot_ok, json_ok))

    print(
        f"Checked {checked_proofs} complete proofs (V all-traces + NEG exists-trace): "
        f"{len(sorry_fails)} sorry, {len(spurious_solved_fails)} spurious SOLVED | "
        f"all {len(rows)} entries: {len(log_parity_fails)} analysis.log mismatches, "
        f"{len(unann_fails)} unannotated, {len(trace_marker_fails)} missing SOLVED, "
        f"{len(manifest_trace_fails)} invalid trace=yes exports"
    )
    for sf in sorry_fails[:10]:
        print("  SORRY ISSUE:", sf)
    for spf in spurious_solved_fails[:10]:
        print("  SPURIOUS SOLVED ISSUE:", spf)
    for lpf in log_parity_fails[:10]:
        print("  LOG PARITY ISSUE:", lpf)
    for uf in unann_fails[:10]:
        print("  UNANNOTATED ISSUE:", uf)
    for tf in trace_marker_fails[:10]:
        print("  MISSING SOLVED ISSUE:", tf)
    for mtf in manifest_trace_fails[:10]:
        print("  INVALID TRACE=YES ISSUE:", mtf)
    if sorry_fails:
        failures.append(f"sorry/missing-lemma proof issues: {len(sorry_fails)}")
    if spurious_solved_fails:
        failures.append(f"complete proofs containing SOLVED trace marker: {len(spurious_solved_fails)}")
    if log_parity_fails:
        failures.append(f"manifest <-> analysis.log mismatches: {len(log_parity_fails)}")
    if unann_fails:
        failures.append(f"unannotated proof steps: {len(unann_fails)}")
    if trace_marker_fails:
        failures.append(f"missing SOLVED trace markers: {len(trace_marker_fails)}")
    if manifest_trace_fails:
        failures.append(f"invalid/empty trace files on trace=yes entries: {len(manifest_trace_fails)}")

    # Check guided_kernel_checked verbatim integrity & 0 unannotated
    print("\n=== 4. GUIDED KERNEL-CHECKED INTEGRITY AUDIT ===")
    with open(sp_path, encoding="utf-8") as f:
        orig_model = f.read()
    guided_rows = [r for r in rows if r["method"] == "guided_kernel_checked"]
    guided_bad = []
    for r in guided_rows:
        d = os.path.join(root, r["path"])
        res_path = os.path.join(d, "result.spthy")
        inj_path = os.path.join(d, "injected.spthy")
        log_path = os.path.join(d, "analysis.log")
        dot_path = os.path.join(d, "trace.dot")
        json_path = os.path.join(d, "trace.json")
        if not (os.path.exists(res_path) and os.path.exists(inj_path) and os.path.exists(log_path)):
            guided_bad.append((r["profile"], r["lemma"], "missing_files"))
            continue
        with open(res_path, encoding="utf-8") as f:
            res_sp = f.read()
        with open(inj_path, encoding="utf-8") as f:
            inj_sp = f.read()
        with open(log_path, encoding="utf-8") as f:
            log = f.read()
        dot_ok = os.path.exists(dot_path) and os.path.getsize(dot_path) > 0
        json_ok, _ = validate_trace_json(json_path)
        expected_str = "falsified - found trace" if r["quant"] == "all-traces" else "verified ("
        if "unannotated" in res_sp or expected_str not in log or not dot_ok or not json_ok:
            guided_bad.append((r["profile"], r["lemma"], "unannotated/missing_or_empty_trace"))
        # Verify injected.spthy contains exact original rules/restrictions/lemmas:
        # Remove the single injected proof block immediately following target lemma formula.
        inj_lines = inj_sp.splitlines(keepends=True)
        out_lines = []
        i = 0
        removed_blocks = 0
        while i < len(inj_lines):
            ln = inj_lines[i]
            out_lines.append(ln)
            i += 1
            if re.match(rf"^lemma {re.escape(r['lemma'])}\b", ln):
                while i < len(inj_lines):
                    fln = inj_lines[i]
                    out_lines.append(fln)
                    i += 1
                    if fln.rstrip().endswith('"'):
                        break
                if i < len(inj_lines) and (inj_lines[i].startswith("simplify") or inj_lines[i].startswith("solve(")):
                    removed_blocks += 1
                    depth = 0
                    while i < len(inj_lines):
                        pln = inj_lines[i]
                        i += 1
                        s = pln.strip()
                        if s.startswith("solve("):
                            depth += 1
                        elif s == "qed":
                            depth -= 1
                            if depth == 0:
                                if i < len(inj_lines) and inj_lines[i] == "\n":
                                    i += 1
                                break
        if removed_blocks == 0 or "".join(out_lines) != orig_model:
            guided_bad.append((r["profile"], r["lemma"], f"model_diff_mismatch(removed={removed_blocks})"))
    print(f"Guided kernel-checked falsifications/proofs: {len(guided_rows)} total, {len(guided_bad)} issues")
    for gb in guided_bad[:10]:
        print("  GUIDED ISSUE:", gb)
    if guided_bad:
        failures.append(f"guided kernel-checked issues: {len(guided_bad)}")

    # Rule coverage across exported traces (.json / .dot)
    print("\n=== 5. RULE COVERAGE & WAIT-PATTERN TRACE AUDIT ===")
    all_rules = sorted(set(re.findall(r"^rule\s+([A-Za-z0-9_]+):", orig_model, re.M)))
    all_rule_defs = len(re.findall(r"^rule\s+[A-Za-z0-9_]+:", orig_model, re.M))
    all_lemmas = sorted(set(re.findall(r"^lemma\s+([A-Za-z0-9_]+)\b", orig_model, re.M)))
    all_tactics = sorted(set(re.findall(r"^tactic:\s+([A-Za-z0-9_]+)", orig_model, re.M)))
    print(f"Model stats: {len(all_rules)} unique rule names ({all_rule_defs} rule blocks), {len(all_lemmas)} unique lemma names, {len(all_tactics)} tactics")

    dot_files = glob.glob(os.path.join(root, "runs", "*", "trace.dot"))
    json_files = glob.glob(os.path.join(root, "runs", "*", "trace.json"))
    all_rules_set = set(all_rules)
    fired_rules = set()
    rule_traces = defaultdict(list)
    empty_traces = []
    for jf in sorted(json_files):
        rname = os.path.basename(os.path.dirname(jf))
        ok_j, data = validate_trace_json(jf)
        if not ok_j:
            empty_traces.append(rname)
            continue
        seen_here = set()
        for g in data.get("graphs", []):
            for nd in g.get("jgNodes", []):
                lbl = nd.get("jgnLabel", "")
                if nd.get("jgnType") == "isProtocolRule" and lbl in all_rules_set:
                    seen_here.add(lbl)
        for rn in sorted(seen_here):
            fired_rules.add(rn)
            if len(rule_traces[rn]) < 3:
                rule_traces[rn].append(rname)
    uncovered = sorted(all_rules_set - fired_rules)
    print(
        f"Exported traces: {len(dot_files)} .dot / {len(json_files)} .json ({len(empty_traces)} empty) | "
        f"Structured JSON rule-node coverage: {len(fired_rules)}/{len(all_rules)} unique rules"
    )
    if len(dot_files) != len(json_files):
        failures.append(f"dot/json trace count mismatch: {len(dot_files)} vs {len(json_files)}")
    if empty_traces:
        print(f"  EMPTY/INVALID TRACE JSON: {empty_traces[:10]}")
        failures.append(f"empty/invalid trace.json files: {len(empty_traces)}")
    if uncovered:
        print(f"  UNCOVERED RULES: {uncovered}")
        failures.append(f"uncovered rules: {len(uncovered)}")
    for key_r in [
        "AdvAS_Authz_Reply", "AdvAS_Authz_NoIss_Reply", "AdvAS_TokenRT_Reply", "AdvISS_Defer_TxReply",
        "W_Callback", "W_Callback_NoIss", "W_Callback_RT", "W_Refresh", "W_DeferReq",
    ]:
        print(f"  Rule {key_r:26s}: fired={key_r in fired_rules} examples={rule_traces[key_r][:2]}")

    # Adversarial distance-1 ablation pairs
    print("\n=== 6. ADVERSARIAL DISTANCE-1 ABLATION PAIRS ===")
    d1_pairs = []
    d1_common_flips = 0
    d1_any_flips = 0
    for i in range(len(adv_profs)):
        for j in range(i + 1, len(adv_profs)):
            p1, p2 = adv_profs[i], adv_profs[j]
            s1, s2 = set(profs[p1]), set(profs[p2])
            sym = s1 ^ s2
            if len(sym) == 1:
                fl = next(iter(sym))
                w1_all = {l: ("POS" if "verified" in r["outcome"] else "NEG") for l, r in by_prof[p1].items() if l.startswith("witness_")}
                w2_all = {l: ("POS" if "verified" in r["outcome"] else "NEG") for l, r in by_prof[p2].items() if l.startswith("witness_")}
                common = set(w1_all) & set(w2_all)
                c_flips = sorted(w for w in common if w1_all[w] != w2_all[w])
                pos1 = {w for w, v in w1_all.items() if v == "POS"}
                pos2 = {w for w, v in w2_all.items() if v == "POS"}
                if c_flips:
                    d1_common_flips += 1
                if pos1 != pos2:
                    d1_any_flips += 1
                d1_pairs.append((p1, p2, fl, bool(c_flips), c_flips))
    print(f"Adversarial distance-1 pairs: {len(d1_pairs)} total, {d1_common_flips} common-witness POS<->NEG flips ({d1_any_flips} incl. mode-toggle)")
    for p1, p2, fl, flip, diff in d1_pairs:
        if "noISS" in p1 or "noISS" in p2:
            print(f"  noISS pair: {p1} <-> {p2} (flag={fl}, flip={flip}, diff={diff})")

    # Compute, bundled artifact SHA-256 verification, and toolchain provenance check
    uniq_runs = {}
    for r in rows:
        uniq_runs[r["path"]] = (r["wall_s"], r["rss_kb"])
    tot_cpu_wall = sum(v[0] for v in uniq_runs.values())
    max_rss_gb = max((v[1] for v in uniq_runs.values()), default=0) / 1048576
    print("\n=== 7. COMPUTE, ARTIFACT DIGESTS & TOOLCHAIN PROVENANCE ===")
    print(f"Unique Tamarin invocations: {len(uniq_runs)} | Cumulative invocation time: {tot_cpu_wall/3600:.2f}h | Peak RSS: {max_rss_gb:.2f}GiB")

    with open(tc_path, encoding="utf-8") as f:
        tc_txt = f.read()
    model_sha = sha256_file(sp_path)
    spec_sha = sha256_file(spec_path)
    bundled_checks = [
        ("Model SHA-256", model_sha, man_headers.get("Model", "")),
        ("Spec SHA-256", spec_sha, man_headers.get("Spec", "")),
    ]
    bundled_bad = []
    for lbl, actual, man_val in bundled_checks:
        m = re.search(rf"{re.escape(lbl)}\s*:\s*([0-9a-f]+)", tc_txt)
        tc_val = m.group(1) if m else ""
        if len(tc_val) != 64 or tc_val != actual or man_val != actual:
            bundled_bad.append((lbl, tc_val, man_val, actual))
    print(f"Bundled artifact SHA-256 checks (toolchain.txt & manifest.txt): {len(bundled_checks) - len(bundled_bad)}/{len(bundled_checks)} match | bad={bundled_bad}")
    if bundled_bad:
        failures.append(f"bundled SHA-256 mismatch: {bundled_bad}")

    upstream_labels = ["Tarball SHA-256", "Binary SHA-256", "Maude SHA-256"]
    recorded_digests = {}
    upstream_bad = []
    for lbl in upstream_labels:
        m = re.search(rf"{re.escape(lbl)}\s*:\s*([0-9a-f]+)", tc_txt)
        val = m.group(1) if m else ""
        recorded_digests[lbl] = val
        if len(val) != 64:
            upstream_bad.append((lbl, val))
    print(f"Recorded upstream toolchain 64-hex digests in toolchain.txt: {len(upstream_labels) - len(upstream_bad)}/{len(upstream_labels)} valid")
    if upstream_bad:
        failures.append(f"malformed upstream digests in toolchain.txt: {upstream_bad}")

    print(f"Model SHA-256: {model_sha}")
    print(f"Spec  SHA-256: {spec_sha}")

    # Optional non-fatal check if user has local tamarin-prover / maude available
    local_tam, tam_warn = discover_optional_binary("TAMARIN_BIN", "tamarin-prover", os.path.join(root, "tools", "tamarin-prover"))
    local_maude, maude_warn = discover_optional_binary("MAUDE_BIN", "maude", os.path.join(root, "tools", "maude"))
    if local_tam:
        h_tam = sha256_file(local_tam)
        status = "EXACT MATCH with Linux x86_64 release" if h_tam == recorded_digests["Binary SHA-256"] else "differs from recorded Linux x86_64 release"
        print(f"Local tamarin-prover (optional): {local_tam} [{status}]")
    elif tam_warn:
        print(f"Local tamarin-prover (optional): WARNING — {tam_warn}")
    else:
        print("Local tamarin-prover (optional): not on PATH (not required for proof audit)")
    if local_maude:
        h_maude = sha256_file(local_maude)
        status = "EXACT MATCH with recorded Maude 3.4" if h_maude == recorded_digests["Maude SHA-256"] else "differs from recorded Maude 3.4 build"
        print(f"Local maude (optional)         : {local_maude} [{status}]")
    elif maude_warn:
        print(f"Local maude (optional)         : WARNING — {maude_warn}")
    else:
        print("Local maude (optional)         : not on PATH (not required for proof audit)")

    print("\n=== AUDIT VERDICT ===")
    if failures:
        print(f"AUDIT FAILED ({len(failures)} issue(s)): {failures}")
        sys.exit(1)
    print("AUDIT PASSED (0 integrity failures)")


if __name__ == "__main__":
    main()
