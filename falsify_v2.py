#!/usr/bin/env python3
"""
Interactive-guided counterexample / trace-witness search + independent batch Tamarin kernel proof checker.

Used strictly as:
  - Stage 2b fallback for universal (all-traces) properties that do not auto-falsify
    under Stage 2a (--stop-on-trace=SEQDFS), producing `falsified - found trace`; and
  - Stage 2c fallback for existential (exists-trace) reachability lemmas (such as
    `reach_cap_defer_read`) that do not auto-solve under Stage 2c (`auto_single` /
    `--stop-on-trace=SEQDFS`), producing `verified (N steps)` with a trace witness.

Every trace proof found interactively is:
  1. Pruned to its single solved linear trace branch (zero `sorry`, `contradiction`, or
     `induction`).
  2. Injected verbatim into the single active `#ifdef`-compiled target `lemma` block in
     a copy of `oid4vci_multi.spthy` (asserting `injected_blocks == 1` and exact
     single-removal byte-for-byte round-trip back to `oid4vci_multi.spthy`).
  3. Independently verified from scratch by official Tamarin 1.12.0 in batch kernel
     proof-checking mode (without --prove), asserting rc == 0, `falsified - found trace`
     (for all-traces) or `verified (` (for exists-trace), zero `/* unannotated */`
     steps, and non-empty trace.dot & trace.json exports.
"""
import glob
import heapq
import html as html_mod
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request

REPO_DIR = os.path.dirname(os.path.abspath(__file__))


def _is_executable(path):
    return bool(path) and os.path.isfile(path) and os.access(path, os.X_OK)


def _resolve_binary_spec(spec):
    """Resolve a user-supplied binary path or bare command name (supporting ~ expansion)."""
    expanded = os.path.expanduser(spec.strip())
    has_sep = (os.path.sep in expanded) or (os.path.altsep and os.path.altsep in expanded)
    resolved = expanded if has_sep else shutil.which(expanded)
    if _is_executable(resolved):
        return os.path.abspath(resolved)
    return None


def resolve_tamarin(explicit=None):
    """Locate tamarin-prover via explicit path, TAMARIN_BIN, PATH, or ./tools/tamarin-prover."""
    if explicit:
        resolved = _resolve_binary_spec(explicit)
        if resolved:
            return resolved
        raise FileNotFoundError(f"Explicit tamarin-prover binary not found or not executable: {explicit}")
    env_bin = os.environ.get("TAMARIN_BIN")
    if env_bin:
        resolved = _resolve_binary_spec(env_bin)
        if resolved:
            return resolved
        raise FileNotFoundError(f"TAMARIN_BIN is set but not executable: {env_bin}")
    found = shutil.which("tamarin-prover")
    if found:
        return os.path.abspath(found)
    local_bin = os.path.join(REPO_DIR, "tools", "tamarin-prover")
    if _is_executable(local_bin):
        return local_bin
    raise FileNotFoundError(
        "tamarin-prover not found. Install Tamarin 1.12.0 on PATH, set TAMARIN_BIN, "
        "or place the extracted binary at ./tools/tamarin-prover."
    )


def resolve_maude(explicit=None):
    """Locate Maude via explicit path, MAUDE_BIN, PATH, or ./tools/maude."""
    if explicit:
        resolved = _resolve_binary_spec(explicit)
        if resolved:
            return resolved
        raise FileNotFoundError(f"Explicit maude binary not found or not executable: {explicit}")
    env_bin = os.environ.get("MAUDE_BIN")
    if env_bin:
        resolved = _resolve_binary_spec(env_bin)
        if resolved:
            return resolved
        raise FileNotFoundError(f"MAUDE_BIN is set but not executable: {env_bin}")
    found = shutil.which("maude")
    if found:
        return os.path.abspath(found)
    local_bin = os.path.join(REPO_DIR, "tools", "maude")
    if _is_executable(local_bin):
        return local_bin
    raise FileNotFoundError("maude not found. Install Maude 3.4 on PATH or set MAUDE_BIN.")


def bare_tool_name(binary_path, default_name):
    """Return bare executable name so no host directory path leaks into solver logs."""
    if not binary_path:
        return default_name
    name = os.path.basename(binary_path.strip())
    return name or default_name


def _resolve_tool_dirs(binary):
    """Return deduplicated directory paths for a binary spec (resolving bare names via PATH and symlinks)."""
    if not binary:
        return []
    spec = os.path.expanduser(binary.strip())
    has_sep = (os.path.sep in spec) or (os.path.altsep and os.path.altsep in spec)
    resolved = spec if has_sep else shutil.which(spec)
    if not resolved:
        return []
    dirs = []
    for p in (os.path.abspath(resolved), os.path.realpath(resolved)):
        d = os.path.dirname(p)
        if d and d not in dirs:
            dirs.append(d)
    return dirs


def _same_path(p1, p2):
    if not p1 or not p2:
        return False
    if os.path.normpath(os.path.abspath(p1)) == os.path.normpath(os.path.abspath(p2)):
        return True
    try:
        return os.path.samefile(p1, p2)
    except OSError:
        return False


def _same_exec(p1, p2):
    return _same_path(p1, p2)


def _choose_unambiguous_path(tam_path, tam_name, maude_path, maude_name, base_entries):
    tam_dir = os.path.dirname(tam_path)
    maude_dir = os.path.dirname(maude_path)
    candidates = [[tam_dir]] if _same_path(tam_dir, maude_dir) else [[tam_dir, maude_dir], [maude_dir, tam_dir]]
    for require_exact in (True, False):
        for prefix in candidates:
            cand_path = os.pathsep.join(prefix + base_entries)
            w_tam = shutil.which(tam_name, path=cand_path)
            w_maude = shutil.which(maude_name, path=cand_path)
            if require_exact:
                ok = (
                    w_tam is not None and os.path.normpath(os.path.abspath(w_tam)) == os.path.normpath(os.path.abspath(tam_path))
                    and w_maude is not None and os.path.normpath(os.path.abspath(w_maude)) == os.path.normpath(os.path.abspath(maude_path))
                )
            else:
                ok = _same_exec(w_tam, tam_path) and _same_exec(w_maude, maude_path)
            if ok:
                return cand_path
    return None


def make_env(tamarin_bin=None, maude_bin=None):
    env = os.environ.copy()
    orig_path_str = env.get("PATH", "")
    path_entries = [p for p in orig_path_str.split(os.pathsep) if p]

    tam_path = None
    if tamarin_bin:
        tam_path = _resolve_binary_spec(tamarin_bin)
        if not tam_path:
            raise FileNotFoundError(f"tamarin_bin not found or not executable: {tamarin_bin}")
    maude_path = None
    if maude_bin:
        maude_path = _resolve_binary_spec(maude_bin)
        if not maude_path:
            raise FileNotFoundError(f"maude_bin not found or not executable: {maude_bin}")

    tam_name = bare_tool_name(tam_path, "tamarin-prover") if tam_path else None
    maude_name = bare_tool_name(maude_path, "maude") if maude_path else None
    tam_dir = os.path.dirname(tam_path) if tam_path else None
    maude_dir = os.path.dirname(maude_path) if maude_path else None

    exclude_dirs = [d for d in (tam_dir, maude_dir) if d]
    base_entries = [p for p in path_entries if not any(_same_path(p, ed) for ed in exclude_dirs)]

    if tam_dir and maude_dir:
        chosen_path = _choose_unambiguous_path(tam_path, tam_name, maude_path, maude_name, base_entries)
        if chosen_path is None:
            raise RuntimeError(
                f"Unresolvable PATH collision: tamarin_bin={tam_path!r} and maude_bin={maude_path!r} "
                f"mutually shadow each other across {tam_dir!r} and {maude_dir!r}; place the intended "
                f"binaries in non-conflicting directories."
            )
        env["PATH"] = chosen_path
    elif tam_dir:
        default_path = os.pathsep.join([tam_dir] + base_entries)
        env_maude = env.get("MAUDE_BIN")
        other_maude = _resolve_binary_spec(env_maude) if env_maude else shutil.which("maude", path=orig_path_str)
        if other_maude:
            om_name = bare_tool_name(other_maude, "maude")
            om_dir = os.path.dirname(os.path.abspath(other_maude))
            if not _same_exec(shutil.which(om_name, path=default_path), other_maude):
                b2 = [p for p in base_entries if not _same_path(p, om_dir)]
                alt = _choose_unambiguous_path(tam_path, tam_name, os.path.abspath(other_maude), om_name, b2)
                if alt is not None:
                    default_path = alt
                elif env_maude:
                    raise RuntimeError(
                        f"Unresolvable PATH collision: tamarin_bin={tam_path!r} and MAUDE_BIN={other_maude!r} "
                        f"mutually shadow each other across {tam_dir!r} and {om_dir!r}."
                    )
        env["PATH"] = default_path
    elif maude_dir:
        default_path = os.pathsep.join([maude_dir] + base_entries)
        env_tam = env.get("TAMARIN_BIN")
        other_tam = _resolve_binary_spec(env_tam) if env_tam else shutil.which("tamarin-prover", path=orig_path_str)
        if other_tam:
            ot_name = bare_tool_name(other_tam, "tamarin-prover")
            ot_dir = os.path.dirname(os.path.abspath(other_tam))
            if not _same_exec(shutil.which(ot_name, path=default_path), other_tam):
                b2 = [p for p in base_entries if not _same_path(p, ot_dir)]
                alt = _choose_unambiguous_path(os.path.abspath(other_tam), ot_name, maude_path, maude_name, b2)
                if alt is not None:
                    default_path = alt
                elif env_tam:
                    raise RuntimeError(
                        f"Unresolvable PATH collision: TAMARIN_BIN={other_tam!r} and maude_bin={maude_path!r} "
                        f"mutually shadow each other across {ot_dir!r} and {maude_dir!r}."
                    )
        env["PATH"] = default_path

    if maude_bin:
        ld_entries = [p for p in env.get("LD_LIBRARY_PATH", "").split(os.pathsep) if p]
        for mdir in reversed(_resolve_tool_dirs(maude_bin)):
            ld_entries = [p for p in ld_entries if p != mdir]
            ld_entries.insert(0, mdir)
        if ld_entries:
            env["LD_LIBRARY_PATH"] = os.pathsep.join(ld_entries)
    return env


_GNU_TIME_OK = None
_TIMEOUT_BIN_OK = None


def _probe_gnu_time(time_path="/usr/bin/time"):
    """Return True only if time_path supports GNU `-v` output cleanly."""
    if not (sys.platform.startswith("linux") and _is_executable(time_path)):
        return False
    true_bin = shutil.which("true")
    if not true_bin:
        return False
    try:
        p = subprocess.run([time_path, "-v", true_bin], capture_output=True, text=True, timeout=5)
        return p.returncode == 0 and "Maximum resident set size" in p.stderr
    except Exception:
        return False


def _probe_timeout_bin():
    """Return path to `timeout` if it supports positional `<seconds> <cmd>` syntax."""
    timeout_bin = shutil.which("timeout")
    true_bin = shutil.which("true")
    if not (timeout_bin and true_bin):
        return None
    try:
        p = subprocess.run([timeout_bin, "5", true_bin], capture_output=True, text=True, timeout=5)
        return timeout_bin if p.returncode == 0 else None
    except Exception:
        return None


def wrap_timed_command(core_cmd, timeout_s):
    """Wrap command with GNU /usr/bin/time -v and `timeout` only when probed functional."""
    global _GNU_TIME_OK, _TIMEOUT_BIN_OK
    if _GNU_TIME_OK is None:
        _GNU_TIME_OK = _probe_gnu_time("/usr/bin/time")
    if _TIMEOUT_BIN_OK is None:
        _TIMEOUT_BIN_OK = _probe_timeout_bin() or ""

    cmd = list(core_cmd)
    if _TIMEOUT_BIN_OK:
        cmd = ["timeout", str(timeout_s)] + cmd
        py_timeout = timeout_s + 30
    else:
        py_timeout = timeout_s
    if _GNU_TIME_OK:
        cmd = ["/usr/bin/time", "-v"] + cmd
    return cmd, py_timeout


def strip_tags(s):
    return html_mod.unescape(re.sub(r"<[^>]+>", "", s)).replace("\xa0", " ")


def is_honest_sig_goal(gtxt):
    g = " ".join(gtxt.split())
    if re.search(r"!KU\(\s*sign\(<'(access_token|key_attestation|credential|wallet_attestation)'", g):
        return True
    if re.search(r"!KU\(\s*sign\(<'(openid4vci_proof|dpop)'[^)]*,\s*~(bsk|dsk)\b", g):
        return True
    return False


def is_honest_pk_goal(gtxt):
    g = " ".join(gtxt.split())
    return bool(re.search(r"!KU\(\s*pk\(\s*~(bsk|dsk|wik|ka|li|w)\b", g))


def goal_rank(gtxt):
    g = " ".join(gtxt.split())
    if g.startswith("simplify"):
        return (0, 0)
    if "∃" in g or "∥" in g:
        return (0, 0)
    if any(k in g for k in [
        "!LtkI(", "!LtkAS(", "!LtkWP(", "!PkI(", "!PkAS(", "!PkWP(",
        "!Serves(", "!Scope(", "!ASAcct(", "!Portal(", "!Wallet(",
        "!WalletAtt(", "!DSK(", "!BSK(", "!CNonce(", "!IState(", "!Meta(",
        "!CompromisedIssuer(", "!CompromisedAS(", "!WalletCompromised(",
    ]):
        return (0, 1)
    if any(k in g for k in ["DeferredTx(", "AS_Code(", "PreAuthz(", "!AS_RT(", "SMS(", "SMS_Tap("]):
        return (1, 0)
    if any(k in g for k in ["ReqTLS(", "DefReqTLS(", "RTReqTLS(", "RefReqTLS("]):
        return (1, 1)
    if any(k in g for k in ["W_cred(", "W_cred_def("]):
        return (1, 2)
    if g.startswith("splitEqs"):
        return (1, 3)
    if re.search(r"!KU\(\s*~(ka|li|w|bsk|dsk|wik)\b", g):
        return (1, 5)
    if re.search(r"!KU\(\s*~(cid|cid2)\b", g):
        return (1, 6)
    if re.search(r"!KU\(\s*~(code|pac|txc|rt|cv|p)\b", g):
        return (1, 8)
    if re.search(r"!KU\(\s*sign\(<'credential'", g):
        return (2, 0)
    if re.search(r"!KU\(\s*sign\(<'access_token'", g):
        return (2, 1)
    if re.search(r"!KU\(\s*sign\(<'(key_attestation|openid4vci_proof)'", g):
        return (2, 3)
    if re.search(r"!KU\(\s*sign\(<'dpop'", g):
        return (2, 4)
    if re.search(r"!KU\(\s*sign\(<'wallet_", g):
        return (2, 5)
    if any(k in g for k in ["RespTLS(", "DefRespTLS(", "RTRespTLS(", "FC_Slot(", "FC_Req(", "TLS_Authz(", "TLS_RT(", "TLS_Cred("]):
        return (3, 0)
    if re.search(r"!KU\(\s*~(p|cn|jti|txid|aik|absk|ist)\b", g):
        return (3, 1)
    if re.search(r"!KU\(\s*~(cidn|cidu|st)\b", g):
        return (4, 2)
    if re.search(r"!KU\(\s*~", g):
        return (3, 2)
    if any(k in g for k in ["W_tok(", "W_authz(", "W_rt_wait(", "U_ua(", "NonceReady("]):
        return (4, 0)
    if re.search(r"!KU\(\s*(pk|h)\(", g):
        return (6, 0)
    if "!KU(" in g:
        return (5, 0)
    return (4, 5)


def path_priority(p, lemma="", flags=None, extra_pen=0, n_goals=10):
    flags = set(flags or [])
    penalty = extra_pen
    counts = {}

    is_no_wallet_p34 = lemma in ("auth_issuance", "token_for_issuer")
    is_def_noaud_p4 = (
        lemma == "token_for_issuer"
        and "TOKEN_AUD" in flags and "DEFERRED" in flags and "DEFERRED_TOKAUD" not in flags
    )
    is_def_notokaud_p3 = (
        lemma == "auth_issuance"
        and "DEFERRED" in flags and "TOKEN_AUD" not in flags
    )
    is_w8c = (
        (
            "FRONT_CHANNEL_REQ" in flags
            or ("FRONT_CHANNEL" in flags and "PKCE" not in flags)
        )
        and lemma in ("proof_subject", "wallet_receives_own")
    )
    is_proof_replay = lemma in ("proof_subject", "proof_for_issuer", "issuance_agreement", "one_issuance_per_key") and not is_w8c
    is_p8 = lemma == "one_issuance_per_key"
    is_s3 = lemma == "sanity_wallet_uses_serving_as"
    is_hb = lemma == "holder_binding"
    # Sub-mechanisms for holder_binding determined purely by profile flags:
    hb_tenant_mint = is_hb and ("PAC" in flags) and ("TOKEN_AUD" not in flags)
    hb_offer_sub = is_hb and ("PAC" in flags) and ("TOKEN_AUD" in flags) and ("TXCODE_ISSUER" not in flags) and ("TXCODE_ENDPOINT" not in flags)
    hb_pac_cotenant = is_hb and ("PAC" in flags) and ("TOKEN_AUD" in flags) and ("TXCODE_ENDPOINT" in flags)
    hb_ac_cotenant = (
        is_hb and ("AC" in flags) and ("PAC" not in flags) and ("ISS_CHECK" in flags)
        and ("AS_NO_ISS" not in flags) and ("FRONT_CHANNEL" not in flags)
    )

    always_bad_replies = {
        "AdvAS_Authz_Reply", "AdvAS_Authz_NoIss_Reply",
        "AdvAS_TokenRT_Reply", "AdvAS_Token_Reply",
        "AdvISS_Cred_Reply", "AdvISS_Defer_Cred_Reply", "AdvISS_Defer_TxReply",
    }
    honest_wallet_rules = {
        "W_Start_AC", "W_Start_AC_Scope", "W_Start_AC_IState", "W_Start_PAC",
        "W_Callback", "W_Callback_NoIss", "W_Callback_RT", "W_Refresh",
        "W_CredReq", "W_CredReq_Att", "W_DeferReq", "W_CredResp", "W_CredResp_Def",
        "U_Follow_Redirect",
    }

    reusable_ok = {
        "c_h", "c_pk", "c_sign", "c_pair", "c_fst", "c_snd", "fresh",
        "Adv_TLS_Request", "Adv_TLS_Response", "Adv_TLS_DefReq", "Adv_TLS_DefResp",
        "Adv_TLS_RTReq", "Adv_TLS_RTResp", "Adv_TLS_RefReq",
        "Adv_Instance", "Adv_OwnPwd", "Adv_KeyAtt",
        "Issuer_Setup", "AS_Setup", "WP_Setup", "Serves_Setup", "Scope_Setup",
        "Wallet_Setup", "ASAccount_Setup", "Portal_Setup",
        "AdvISS_Cred_Read",
    }

    for c in p:
        if c == "_":
            continue
        base = re.sub(r"_case_\d+$", "", c)
        counts[base] = counts.get(base, 0) + 1
        cnt = counts[base]

        # Global: never waste steps on wallet compromise or irrelevant adversary reply rules
        if base in ("Compromise_Wallet", "Adv_Wallet_Key", "Adv_Wallet_Compromise",
                    "Adv_Wallet_BindingKey", "Adv_Wallet_DpopKey"):
            penalty += 500 * cnt
            continue
        if base in always_bad_replies:
            penalty += 450 * cnt
            continue
        if "AdvAS_AuthzRedirected" in base:
            penalty += 300 * cnt
            continue

        # 1. S3 (sanity_wallet_uses_serving_as)
        if is_s3:
            if base == "Meta_Dishonest":
                penalty += 0 if cnt == 1 else 250 * cnt
            elif base in ("W_Start_PAC", "W_Start_AC", "W_Start_AC_Scope", "W_Start_AC_IState"):
                penalty += 0 if cnt == 1 else 250 * cnt
            elif base in ("Compromise_Issuer", "ISS_Portal", "Adv_SMS_Own"):
                penalty += 0 if cnt <= 2 else 250 * cnt
            elif base.startswith("AdvAS_") or base.startswith("AdvISS_") or base in ("ISS_Credential", "AS_Token_PAC", "SMS_Adv_Read", "SMS_Adv_Inject"):
                penalty += 450 * cnt
            continue

        # 2. P3/P4 (zero-honest-wallet cross-tenant / deferred token replay) and W3 (PAC tenant-mint holder_binding)
        if is_no_wallet_p34 or hb_tenant_mint:
            if base in honest_wallet_rules or base.startswith("AdvAS_") or base.startswith("AdvISS_") or base.startswith("Adv_FrontChannel_") or base in (
                "Compromise_AS", "Reveal_ASPwd", "SMS_Adv_Read", "SMS_Adv_Inject",
                "Meta_Dishonest", "AS_Refresh",
                "AS_Authorize", "AS_Authorize_Scope", "AS_Authorize_IState", "AS_Authorize_NoIss",
            ):
                penalty += 450 * cnt
            elif is_def_noaud_p4 and base == "ISS_Credential":
                penalty += 350 * cnt
            elif is_def_notokaud_p3 and base in ("ISS_Deferred", "ISS_Credential_Defer"):
                penalty += 300 * cnt
            elif base == "Compromise_Issuer":
                penalty += 0 if cnt <= 1 else 300 * cnt
            elif cnt >= 4 and base not in reusable_ok:
                penalty += 50 * cnt
            continue

        # 3. W8c (AC_FC_FULL_REC / AC_FC_PAR_noPKCE proof_subject / wallet_receives_own)
        if is_w8c:
            has_fc_req = "FRONT_CHANNEL_REQ" in flags
            if base in (
                "Compromise_Issuer", "Compromise_AS", "Reveal_ASPwd", "U_Follow_Redirect",
                "SMS_Adv_Read", "SMS_Adv_Inject", "Meta_Dishonest",
                "AS_Authorize_Scope", "AS_Authorize_IState", "AS_Authorize_NoIss",
            ) or (has_fc_req and base in ("AS_Authorize", "Adv_FrontChannel_Steal")) or base.startswith("AdvAS_") or base.startswith("AdvISS_"):
                penalty += 450 * cnt
            elif base in (
                "W_Start_AC", "W_Callback", "W_CredReq", "W_CredResp",
                "Adv_FrontChannel_Inject", "Adv_FrontChannel_ReqRead",
                "Adv_FrontChannel_Steal", "AS_Authorize",
            ):
                penalty += 0 if cnt == 1 else 300 * cnt
            elif cnt >= 4 and base not in reusable_ok:
                penalty += 50 * cnt
            continue

        # 4. Proof-replay family (P2/P5/P7/P8 under ATT_PROOF or noPROOFAUD)
        if is_proof_replay:
            if base in (
                "U_Follow_Redirect", "Compromise_AS", "Meta_Dishonest", "SMS_Adv_Inject",
            ) or base.startswith("AdvAS_") or base.startswith("Adv_FrontChannel_"):
                penalty += 450 * cnt
            elif lemma in ("proof_subject", "proof_for_issuer", "one_issuance_per_key") and base in ("Reveal_ASPwd", "SMS_Adv_Read"):
                penalty += 400 * cnt
            elif base == "AdvISS_Cred_Read":
                penalty += 0 if cnt <= 6 else 300 * cnt
            elif base in ("W_Start_AC", "W_Start_AC_Scope", "W_Start_AC_IState", "W_Start_PAC",
                          "W_Callback", "W_Callback_NoIss", "W_Callback_RT",
                          "W_CredReq", "W_CredReq_Att", "AdvISS_Nonce_Reply", "Compromise_Issuer"):
                penalty += 0 if cnt == 1 else 350 * cnt
            elif is_p8 and base in ("ISS_Credential", "ISS_Credential_Att"):
                penalty += 0 if cnt <= 2 else 300 * cnt
            elif is_p8 and base in ("ISS_Nonce", "ISS_Nonce_Gen"):
                penalty += 0 if cnt <= 2 else 250 * cnt
            elif cnt >= 5 and base not in reusable_ok:
                penalty += 50 * cnt
            continue

        # 5. holder_binding sub-mechanisms (W5 offer substitution, W7/W9p/W2/W9 co-tenant replay)
        if hb_offer_sub:
            if base in (
                "W_Start_AC", "W_Start_AC_Scope", "W_Start_AC_IState",
                "W_Callback", "W_Callback_NoIss", "W_Callback_RT",
                "W_CredReq", "W_CredReq_Att", "W_CredResp", "U_Follow_Redirect",
                "Reveal_ASPwd", "SMS_Adv_Read", "SMS_Adv_Inject",
            ) or base.startswith("AdvISS_") or base.startswith("Adv_FrontChannel_") or (
                base.startswith("AdvAS_") and base != "AdvAS_TokenPAC_Read"
            ):
                penalty += 450 * cnt
            elif base in ("W_Start_PAC", "AdvAS_TokenPAC_Read", "Compromise_AS", "ISS_Portal", "AS_Token_PAC"):
                penalty += 0 if cnt == 1 else 300 * cnt
            elif cnt >= 4 and base not in reusable_ok:
                penalty += 50 * cnt
            continue

        if hb_pac_cotenant or hb_ac_cotenant:
            if base in (
                "U_Follow_Redirect", "Compromise_AS", "Reveal_ASPwd", "SMS_Adv_Read", "SMS_Adv_Inject",
            ) or base.startswith("AdvAS_") or base.startswith("Adv_FrontChannel_"):
                penalty += 450 * cnt
            elif base == "AdvISS_Cred_Read":
                penalty += 0 if cnt <= 6 else 300 * cnt
            elif base in ("W_Start_AC", "W_Start_AC_Scope", "W_Start_AC_IState", "W_Start_PAC",
                          "W_Callback", "W_CredReq", "Compromise_Issuer", "Meta_Dishonest",
                          "AdvISS_Nonce_Reply", "AdvISS_Nonce_Read"):
                penalty += 0 if cnt <= 2 else 300 * cnt
            elif cnt >= 4 and base not in reusable_ok:
                penalty += 50 * cnt
            continue

        # 6. Generic fallback (covers noISS mixup W1 and any remaining cases)
        if base == "U_Follow_Redirect":
            penalty += 0 if cnt == 1 else 400 * cnt
        elif base == "AdvISS_Cred_Read":
            penalty += 0 if cnt <= 2 else 200 * cnt
        elif base in ("W_CredReq", "W_CredReq_Att"):
            penalty += 5 if cnt == 1 else 250 * cnt
        elif base in ("W_Callback", "W_Callback_NoIss", "W_Callback_RT"):
            penalty += 0 if cnt == 1 else 150 * cnt
        elif lemma in ("holder_binding", "holder_binding_cross") and base in ("Reveal_ASPwd", "SMS_Adv_Read"):
            penalty += 300 * cnt
        elif lemma == "holder_binding_cross" and base in ("Compromise_Issuer", "Compromise_AS"):
            penalty += 400 * cnt
        elif lemma in ("proof_subject", "wallet_receives_own") and base == "SMS_Adv_Inject":
            penalty += 300 * cnt
        elif cnt >= 4 and base not in (
            "c_h", "c_pk", "c_sign", "c_pair", "c_fst", "c_snd", "fresh",
            "Adv_TLS_Request", "Adv_TLS_Response",
        ):
            penalty += 50 * cnt

    if len(p) > 75:
        penalty += (len(p) - 75) * 15
    last = p[-1] if p else ""
    lbase = re.sub(r"_case_\d+$", "", last)
    if lbase in ("fresh", "c_h", "c_pk", "c_sign", "c_pair", "c_fst", "c_snd"):
        last_rank = 0
    elif is_w8c and lbase in ("Adv_FrontChannel_Inject", "Adv_FrontChannel_ReqRead", "Adv_FrontChannel_Steal", "AS_Authorize_Adv"):
        last_rank = 0
    elif is_s3 and lbase == "Meta_Dishonest":
        last_rank = 0
    elif (hb_pac_cotenant or hb_ac_cotenant) and lbase == "AdvISS_Cred_Read":
        last_rank = 1
    elif lbase in (
        "Adv_Instance", "Adv_OwnPwd", "Adv_KeyAtt",
        "Adv_TLS_Request", "Adv_TLS_DefReq", "Adv_TLS_RTReq", "Adv_TLS_RefReq",
        "Adv_TLS_Response", "Adv_TLS_DefResp", "Adv_TLS_RTResp",
    ):
        last_rank = 1
    elif any(k in lbase for k in [
        "Setup", "ISS_Nonce", "ISS_Portal", "ISS_Credential", "ISS_Deferred",
        "AS_Authorize", "AS_Token", "AS_Refresh", "W_Start_", "W_Callback", "W_Refresh", "W_DeferReq",
        "Meta_Dishonest", "Adv_Tenant_PreAuth", "Adv_SMS_Own", "No_IState", "No_Nonce",
        "Adv_FrontChannel",
    ]):
        last_rank = 2
    elif any(lbase.startswith(k) for k in ["AdvAS_", "AdvISS_"]):
        last_rank = 3
    elif any(k in lbase for k in [
        "Compromise_Issuer", "Compromise_AS", "Reveal_ASPwd",
        "SMS_Adv_Read", "SMS_Adv_Inject", "W_CredReq",
    ]):
        last_rank = 3
    else:
        last_rank = 4
    return (penalty, -len(p), last_rank, n_goals)


def prune_to_solved_branch(spthy_txt, lemma):
    m = re.search(rf"(^lemma {re.escape(lemma)}\b.*?\*/\n)(.*?)(?=^lemma |^end\b)", spthy_txt, re.M | re.S)
    assert m, f"lemma {lemma} not found in downloaded theory"
    lines = m.group(2).splitlines()

    def parse_block(i, base_ind):
        stmts = []
        while i < len(lines):
            ln = lines[i]
            s = ln.strip()
            if not s:
                i += 1
                continue
            ind = len(ln) - len(ln.lstrip(" "))
            if ind < base_ind:
                break
            if s in ("next", "qed"):
                break
            if s == "simplify":
                stmts.append(("simplify", ln))
                i += 1
            elif s.startswith("solve("):
                hdr = [ln]
                i += 1
                while i < len(lines):
                    ns = lines[i].strip()
                    nind = len(lines[i]) - len(lines[i].lstrip(" "))
                    if ns.startswith("case ") and nind == ind + 2:
                        break
                    hdr.append(lines[i])
                    i += 1
                cases = []
                while i < len(lines):
                    ns = lines[i].strip()
                    nind = len(lines[i]) - len(lines[i].lstrip(" "))
                    if nind == ind and ns == "qed":
                        i += 1
                        break
                    if nind == ind and ns == "next":
                        i += 1
                        continue
                    if nind == ind + 2 and ns.startswith("case "):
                        cln = lines[i]
                        i += 1
                        cbody, i = parse_block(i, ind + 2)
                        cases.append((cln, cbody))
                    else:
                        break
                stmts.append(("solve", ind, hdr, cases))
            else:
                stmts.append(("leaf", ln))
                i += 1
        return stmts, i

    ast, _ = parse_block(0, 0)

    def has_solved(stmts):
        for st in stmts:
            if st[0] == "leaf" and "SOLVED // trace found" in st[1]:
                return True
            if st[0] == "solve" and any(has_solved(cb) for _, cb in st[3]):
                return True
        return False

    def emit_solved(stmts):
        out = []
        for st in stmts:
            if st[0] in ("simplify", "leaf"):
                out.append(st[1])
            elif st[0] == "solve":
                _, ind, hdr, cases = st
                out.extend(hdr)
                for cln, cb in cases:
                    if has_solved(cb):
                        out.append(cln)
                        out.extend(emit_solved(cb))
                        break
                out.append(" " * ind + "qed")
        return out

    return "\n".join(emit_solved(ast))


def falsify_one_lemma(
    spthy_path, flags, lemma, work_dir, port,
    max_steps=200, load_timeout=600, tamarin_bin=None, maude_bin=None,
):
    tamarin = resolve_tamarin(tamarin_bin)
    maude = resolve_maude(maude_bin)
    false_bin = shutil.which("false") or "/bin/false"

    os.makedirs(work_dir, exist_ok=True)
    shutil.copyfile(spthy_path, os.path.join(work_dir, "oid4vci_multi.spthy"))
    cmd = [
        bare_tool_name(tamarin, "tamarin-prover"), "interactive", ".",
        f"--with-maude={bare_tool_name(maude, 'maude')}",
        f"--with-dot={bare_tool_name(false_bin, 'false')}",
        "--derivcheck-timeout=60",
        f"--port={port}",
        "--no-logging",
        "--quiet",
    ] + [f"-D={f}" for f in flags] + [
        "--open-chains=1000",
        "--saturation=1000",
        "+RTS", "-N2", "-M32G", "-RTS",
    ]
    proc = subprocess.Popen(
        cmd, cwd=work_dir, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        env=make_env(tamarin, maude),
    )
    url = f"http://127.0.0.1:{port}"

    def get(p, to=60):
        return urllib.request.urlopen(url + p, timeout=to).read().decode("utf-8", "ignore")

    try:
        ready = False
        for _ in range(100):
            try:
                get("/", 2)
                ready = True
                break
            except Exception:
                time.sleep(0.3)
        if not ready:
            return None, "server_start_failed"

        get("/thy/trace/1/overview/help", load_timeout)
        r0 = json.loads(get(f"/thy/trace/1/main/method/{lemma}/1", 60))
        cur_thy = int(re.search(r"/thy/trace/(\d+)/", r0["redirect"]).group(1))

        visited, pushed, path_extra_pen, pq = set(), set(), {}, []
        ov = get(f"/thy/trace/{cur_thy}/overview/proof/{lemma}", 30)
        for ps in sorted(set(re.findall(rf'/thy/trace/\d+/main/proof/{re.escape(lemma)}/([^"]+)', ov))):
            if ps not in pushed:
                pushed.add(ps)
                path_extra_pen[ps] = 0
                heapq.heappush(pq, (path_priority(ps.split("/"), lemma=lemma, flags=flags, extra_pen=0), ps))

        solved = False
        flags_set = set(flags)
        want_meta_dishonest = (
            lemma == "sanity_wallet_uses_serving_as"
            or (lemma == "holder_binding" and "META_DISHONEST" in flags_set and "SCOPE_ONLY" in flags_set and "ISS_CHECK" in flags_set)
        )
        is_def_noaud_p4 = (
            lemma == "token_for_issuer"
            and "TOKEN_AUD" in flags_set and "DEFERRED" in flags_set and "DEFERRED_TOKAUD" not in flags_set
        )
        is_hb_cotenant = (
            lemma == "holder_binding"
            and (
                ("PAC" in flags_set and "TOKEN_AUD" in flags_set and "TXCODE_ENDPOINT" in flags_set)
                or (
                    "AC" in flags_set and "PAC" not in flags_set
                    and "ISS_CHECK" in flags_set
                    and "AS_NO_ISS" not in flags_set
                    and "FRONT_CHANNEL" not in flags_set
                )
            )
        )
        live_steps = 0
        pops = 0
        while live_steps < max_steps and pops < max_steps * 5:
            chosen = None
            while pq:
                prio, p_str = heapq.heappop(pq)
                if p_str not in visited:
                    visited.add(p_str)
                    chosen = (prio, p_str)
                    break
            if not chosen:
                break
            pops += 1
            _, p_str = chosen
            try:
                mp = json.loads(get(f"/thy/trace/{cur_thy}/main/proof/{lemma}/{p_str}", 30))["html"]
            except Exception:
                break
            if "SOLVED" in mp and "trace found" in mp:
                solved = True
                break
            methods = re.findall(
                rf'href="/thy/trace/\d+/main/method/{re.escape(lemma)}/(\d+)/[^"]*">(.*?)</a>',
                mp, re.S,
            )
            clean_m = [(int(idx), strip_tags(txt)) for idx, txt in methods if "contradiction" not in strip_tags(txt)]
            if not clean_m:
                continue
            live_steps += 1
            scored = [(goal_rank(txt), idx, txt) for idx, txt in clean_m]
            scored.sort()
            _, best_idx, best_txt = scored[0]
            try:
                rm = json.loads(get(f"/thy/trace/{cur_thy}/main/method/{lemma}/{best_idx}/{p_str}", 60))
            except Exception:
                break
            mm = re.search(r"/thy/trace/(\d+)/", rm.get("redirect", ""))
            if mm:
                cur_thy = int(mm.group(1))
            ov = get(f"/thy/trace/{cur_thy}/overview/proof/{lemma}", 30)
            if "SOLVED" in ov and "trace found" in ov:
                solved = True
                break
            prefix = p_str + "/"
            children = sorted(set(re.findall(
                rf'/thy/trace/\d+/main/proof/{re.escape(lemma)}/({re.escape(prefix)}[^/"]+)',
                ov,
            )))
            honest_sig = is_honest_sig_goal(best_txt)
            honest_pk = is_honest_pk_goal(best_txt)
            wa_or_dpop = ("sign(<'wallet_attestation'" in best_txt) or ("sign(<'dpop'" in best_txt)
            base_pen = path_extra_pen.get(p_str, 0)
            for ch in children:
                if ch in pushed:
                    continue
                pushed.add(ch)
                leaf = ch.rsplit("/", 1)[-1]
                lbase = re.sub(r"_case_\d+$", "", leaf)
                add = 300 if (honest_sig and lbase == "c_sign") else 0
                if honest_pk and lbase == "c_pk":
                    add += 300
                if "sign(<'wallet_attestation'" in best_txt and lbase == "Wallet_Setup":
                    add += 80
                if wa_or_dpop and lbase in (
                    "AdvAS_TokenAC_Read", "AdvAS_TokenPAC_Read",
                    "AdvAS_TokenRT_Read", "AdvAS_Refresh_Read",
                ):
                    add += 60
                if want_meta_dishonest and "!Meta(" in best_txt and lbase == "Serves_Setup":
                    add += 350
                if is_def_noaud_p4 and "TokenAccepted(" in best_txt and lbase == "ISS_Credential_Defer":
                    add += 350
                if is_hb_cotenant and "sign(<'access_token'" in best_txt and lbase == "Adv_TLS_Response":
                    add += 350
                if is_hb_cotenant and "DPOP" in flags_set and "DPOP_HTU" not in flags_set and "sign(<'dpop'" in best_txt and lbase == "c_sign":
                    add += 350
                ep = base_pen + add
                pre_prio = path_priority(ch.split("/"), lemma=lemma, flags=flags, extra_pen=ep, n_goals=10)
                n_goals = 10
                has_fast_ctor = any(re.sub(r"_case_\d+$", "", c.rsplit("/", 1)[-1]) in ("c_h", "c_pk", "c_sign", "fresh") for c in children)
                if 2 <= len(children) <= 28 and not has_fast_ctor and not is_def_noaud_p4 and pre_prio[0] < 300 and not leaf.startswith("W_CredReq"):
                    try:
                        cmp_html = json.loads(get(f"/thy/trace/{cur_thy}/main/proof/{lemma}/{ch}", 10))["html"]
                        if "SOLVED" in cmp_html and "trace found" in cmp_html:
                            solved = True
                            break
                        cm = re.findall(
                            rf'href="/thy/trace/\d+/main/method/{re.escape(lemma)}/(\d+)/[^"]*">(.*?)</a>',
                            cmp_html, re.S,
                        )
                        live = [strip_tags(t) for _, t in cm if "contradiction" not in strip_tags(t)]
                        if not live:
                            visited.add(ch)
                            continue
                        n_goals = len(live)
                    except Exception:
                        pass
                path_extra_pen[ch] = ep
                heapq.heappush(pq, (path_priority(ch.split("/"), lemma=lemma, flags=flags, extra_pen=ep, n_goals=n_goals), ch))
            if solved:
                break

        if solved:
            src = get(f"/thy/trace/{cur_thy}/download/OID4VCI_MultiPrincipal.spthy", 60)
            pruned_proof = prune_to_solved_branch(src, lemma)
            return pruned_proof, f"solved_in_{live_steps}_steps"
        return None, f"not_solved_in_{live_steps}_steps"
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except Exception:
            proc.kill()
        shutil.rmtree(work_dir, ignore_errors=True)


def eval_ifdef_expr(expr, flags_set):
    """Evaluate a Tamarin #ifdef boolean guard expression (not, &, |, parentheses, flag IDs)."""
    tokens = re.findall(r"\(|\)|&|\||\bnot\b|[A-Za-z_][A-Za-z0-9_]*|\S", expr)
    if not tokens:
        raise ValueError(f"Empty #ifdef expression: {expr!r}")
    pos = [0]

    def parse_or():
        val = parse_and()
        while pos[0] < len(tokens) and tokens[pos[0]] == "|":
            pos[0] += 1
            rhs = parse_and()
            val = val or rhs
        return val

    def parse_and():
        val = parse_not()
        while pos[0] < len(tokens) and tokens[pos[0]] == "&":
            pos[0] += 1
            rhs = parse_not()
            val = val and rhs
        return val

    def parse_not():
        if pos[0] < len(tokens) and tokens[pos[0]] == "not":
            pos[0] += 1
            return not parse_not()
        return parse_atom()

    def parse_atom():
        if pos[0] >= len(tokens):
            raise ValueError(f"Unexpected end of #ifdef expression: {expr!r}")
        tok = tokens[pos[0]]
        if tok == "(":
            pos[0] += 1
            val = parse_or()
            if pos[0] >= len(tokens) or tokens[pos[0]] != ")":
                raise ValueError(f"Missing ')' in #ifdef expression: {expr!r}")
            pos[0] += 1
            return val
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", tok) and tok != "not":
            pos[0] += 1
            return tok in flags_set
        raise ValueError(f"Unexpected token {tok!r} in #ifdef expression: {expr!r}")

    res = parse_or()
    if pos[0] != len(tokens):
        raise ValueError(f"Trailing token {tokens[pos[0]]!r} in #ifdef expression: {expr!r}")
    return res


PREPROC_DIR_RE = re.compile(r"^\s*#\s*(ifdef|endif|else|elif|ifndef|define|undef|include)\b")


def strip_comments(text, strip_strings=False):
    """
    Strip nested /* ... */ and // ... comments from Tamarin text while tracking double-quoted strings.

    Replaces single-line block comments with a space (preventing token pasting) and preserves
    newlines so line-anchored regexes see accurate line boundaries. When `strip_strings=True`,
    double-quoted string interiors are replaced with spaces (preserving quotes and newlines).
    """
    out = []
    i = 0
    n = len(text)
    bc_depth = 0
    in_str = False
    while i < n:
        if bc_depth > 0:
            if text.startswith("/*", i):
                bc_depth += 1
                i += 2
            elif text.startswith("*/", i):
                bc_depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            ch = text[i]
            if ch == '"':
                in_str = False
                out.append('"')
            elif strip_strings:
                out.append("\n" if ch == "\n" else " ")
            else:
                out.append(ch)
            i += 1
        elif text.startswith("/*", i):
            bc_depth = 1
            out.append(" ")
            i += 2
        elif text.startswith("//", i):
            nl = text.find("\n", i + 2)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        else:
            ch = text[i]
            if ch == '"':
                in_str = True
            out.append(ch)
            i += 1
    return "".join(out)


def has_uncommented_solved_trace(text):
    """Return True iff `text` contains an uncommented, unquoted `SOLVED // trace found` step."""
    if "SOLVED // trace found" not in text:
        return False
    if not re.search(r"^\s*SOLVED\s*$", strip_comments(text, strip_strings=True), re.M):
        return False
    bc_depth = 0
    in_str = False
    found_solved_line = False
    for ln in text.splitlines():
        out = []
        i = 0
        n = len(ln)
        while i < n:
            if bc_depth > 0:
                if ln.startswith("/*", i):
                    bc_depth += 1
                    i += 2
                elif ln.startswith("*/", i):
                    bc_depth -= 1
                    if bc_depth == 0:
                        out.append(" ")
                    i += 2
                else:
                    i += 1
            elif in_str:
                if ln[i] == '"':
                    in_str = False
                    out.append('"')
                i += 1
            else:
                if ln.startswith("/*", i):
                    bc_depth = 1
                    out.append(" ")
                    i += 2
                elif ln.startswith("*/", i):
                    return False
                elif ln.startswith("//", i):
                    out.append(ln[i:])
                    break
                elif ln[i] == '"':
                    in_str = True
                    out.append('"')
                    i += 1
                else:
                    out.append(ln[i])
                    i += 1
        if not in_str and bc_depth == 0 and re.match(r"^\s*SOLVED // trace found\s*$", "".join(out)):
            found_solved_line = True
    if bc_depth != 0 or in_str:
        return False
    return found_solved_line


def _strip_line_comments_strict(line, bc_depth, in_str=False):
    """Return (code_only_line, new_bc_depth, new_in_str, stray_close) with nested /* ... */ tracking."""
    bc = int(bc_depth)
    out = []
    i = 0
    n = len(line)
    stray_close = False
    while i < n:
        if bc > 0:
            if line.startswith("/*", i):
                bc += 1
                i += 2
            elif line.startswith("*/", i):
                bc -= 1
                if bc == 0:
                    out.append(" ")
                i += 2
            else:
                i += 1
        elif in_str:
            out.append(line[i])
            if line[i] == '"':
                in_str = False
            i += 1
        else:
            if line.startswith("/*", i):
                bc = 1
                out.append(" ")
                i += 2
            elif line.startswith("*/", i):
                stray_close = True
                i += 2
            elif line.startswith("//", i):
                break
            else:
                if line[i] == '"':
                    in_str = True
                out.append(line[i])
                i += 1
    return "".join(out), bc, in_str, stray_close


def _strip_line_comments(line, in_block_comment, in_str=False):
    """Return (code_only_line, new_bc_depth, new_in_str) with nested /* ... */ tracking."""
    code, bc, st, _ = _strip_line_comments_strict(line, in_block_comment, in_str)
    return code, bc, st


def _advance_solve_parens(line, paren, start_idx=0):
    """
    Advance parenthesis depth across a `solve(...)` or `by solve(...)` line (already comment-stripped).
    Returns (new_paren, trailing_text). If paren drops below 0, returns (-1, "").
    When paren reaches 0, `trailing_text` is any non-whitespace remainder after the closing ')'.
    """
    in_sq = False
    in_dq = False
    for idx in range(start_idx, len(line)):
        ch = line[idx]
        if in_sq:
            if ch == "'":
                in_sq = False
        elif in_dq:
            if ch == '"':
                in_dq = False
        elif ch == "'":
            in_sq = True
        elif ch == '"':
            in_dq = True
        elif ch == "(":
            paren += 1
        elif ch == ")":
            paren -= 1
            if paren < 0:
                return -1, ""
            if paren == 0:
                return 0, line[idx + 1:].strip()
    return paren, ""


def _scan_lemma_formula_end(lines, start_idx, lemma):
    """Return (end_idx, end_bc_depth) for the formula string '...' of the lemma starting at start_idx."""
    seen_colon = False
    bdepth = 0
    in_str = False
    bc = 0
    idx = start_idx
    while idx < len(lines):
        ln = lines[idx]
        j = 0
        n = len(ln)
        while j < n:
            if bc > 0:
                if ln.startswith("/*", j):
                    bc += 1
                    j += 2
                elif ln.startswith("*/", j):
                    bc -= 1
                    j += 2
                else:
                    j += 1
            elif in_str:
                if ln[j] == '"':
                    # Scan remainder of this line outside strings to keep block-comment state synchronized
                    rem_bc = 0
                    k = j + 1
                    while k < n:
                        if rem_bc > 0:
                            if ln.startswith("/*", k):
                                rem_bc += 1
                                k += 2
                            elif ln.startswith("*/", k):
                                rem_bc -= 1
                                k += 2
                            else:
                                k += 1
                        elif ln.startswith("/*", k):
                            rem_bc = 1
                            k += 2
                        elif ln.startswith("*/", k):
                            raise ValueError(f"Stray '*/' after formula string for lemma {lemma!r}")
                        elif ln.startswith("//", k):
                            break
                        else:
                            k += 1
                    return idx, rem_bc
                j += 1
            else:
                if ln.startswith("/*", j):
                    bc = 1
                    j += 2
                elif ln.startswith("*/", j):
                    raise ValueError(f"Stray '*/' in header for lemma {lemma!r}")
                elif ln.startswith("//", j):
                    break
                elif not seen_colon:
                    if ln[j] == "[":
                        bdepth += 1
                    elif ln[j] == "]":
                        bdepth = max(0, bdepth - 1)
                    elif ln[j] == ":" and bdepth == 0:
                        seen_colon = True
                    j += 1
                elif ln[j] == '"':
                    in_str = True
                    j += 1
                else:
                    j += 1
        idx += 1
    raise ValueError(f"Unterminated formula string for lemma {lemma!r}")


def _consume_proof_block(lines, start_idx, lemma, initial_bc=0):
    """If lines[start_idx] begins a Tamarin proof block, return (proof_lines, next_idx), else ([], start_idx)."""
    if start_idx >= len(lines):
        return [], start_idx
    if int(initial_bc) != 0:
        raise ValueError(f"Unclosed block comment before proof block for lemma {lemma!r}")
    code0, _, _, stray0 = _strip_line_comments_strict(lines[start_idx], 0, False)
    if stray0:
        return [], start_idx
    s0 = code0.strip()
    if not (
        s0 == "simplify"
        or s0.startswith("solve(")
        or s0 == "induction"
        or s0.startswith("by ")
        or s0 == "SOLVED"
        or s0.startswith("SOLVED ")
        or s0 in ("sorry", "contradiction")
    ):
        return [], start_idx
    proof_lines = []
    i = start_idx
    depth = 0
    paren = 0
    paren_is_by_solve = False
    bc = 0
    in_str = False
    while i < len(lines):
        pln = lines[i]
        code_ln, bc, in_str, stray = _strip_line_comments_strict(pln, bc, in_str)
        ps = code_ln.strip()
        if paren > 0:
            if PREPROC_DIR_RE.match(pln):
                raise ValueError(f"Preprocessor directive inside proof block for lemma {lemma!r}: {pln.strip()!r}")
            if stray:
                raise ValueError(f"Stray '*/' inside proof block for lemma {lemma!r}")
            proof_lines.append(pln)
            i += 1
            if ps:
                paren, trail = _advance_solve_parens(ps, paren, 0)
                if paren < 0 or trail:
                    raise ValueError(f"Malformed solve(...) continuation for lemma {lemma!r}: {ps[:80]!r}")
                if paren == 0 and paren_is_by_solve:
                    paren_is_by_solve = False
                    if depth == 0:
                        break
            continue

        if depth == 0:
            if ps == "simplify":
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                proof_lines.append(pln)
                i += 1
                continue
            if ps.startswith("solve("):
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                paren, trail = _advance_solve_parens(ps, 0, ps.index("("))
                if paren < 0 or trail:
                    raise ValueError(f"Malformed solve(...) step for lemma {lemma!r}: {ps[:80]!r}")
                proof_lines.append(pln)
                depth += 1
                i += 1
                continue
            if ps == "induction":
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                proof_lines.append(pln)
                depth += 1
                i += 1
                continue
            if ps.startswith("by solve("):
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                paren, trail = _advance_solve_parens(ps, 0, ps.index("("))
                if paren < 0 or trail:
                    raise ValueError(f"Malformed by solve(...) step for lemma {lemma!r}: {ps[:80]!r}")
                proof_lines.append(pln)
                i += 1
                if paren == 0:
                    break
                paren_is_by_solve = True
                continue
            if ps in ("SOLVED", "sorry", "contradiction", "by contradiction", "by simplify", "by sorry"):
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                proof_lines.append(pln)
                i += 1
                break
            break
        else:
            if PREPROC_DIR_RE.match(pln):
                raise ValueError(f"Preprocessor directive inside proof block for lemma {lemma!r}: {pln.strip()!r}")
            if stray:
                raise ValueError(f"Stray '*/' inside proof block for lemma {lemma!r}")
            if ps == "":
                proof_lines.append(pln)
                i += 1
                continue
            if ps.startswith("solve("):
                paren, trail = _advance_solve_parens(ps, 0, ps.index("("))
                if paren < 0 or trail:
                    raise ValueError(f"Malformed solve(...) step inside proof block for lemma {lemma!r}: {ps[:80]!r}")
                proof_lines.append(pln)
                depth += 1
                i += 1
                continue
            if ps == "induction":
                proof_lines.append(pln)
                depth += 1
                i += 1
                continue
            if ps == "qed":
                proof_lines.append(pln)
                depth -= 1
                i += 1
                if depth == 0:
                    break
                continue
            if ps.startswith("by solve("):
                paren, trail = _advance_solve_parens(ps, 0, ps.index("("))
                if paren < 0 or trail:
                    raise ValueError(f"Malformed by solve(...) step inside proof block for lemma {lemma!r}: {ps[:80]!r}")
                proof_lines.append(pln)
                i += 1
                if paren > 0:
                    paren_is_by_solve = True
                continue
            if (
                ps in ("simplify", "next", "SOLVED", "sorry", "contradiction", "by contradiction", "by simplify", "by sorry")
                or re.fullmatch(r"case\s+[A-Za-z0-9_]+", ps)
            ):
                proof_lines.append(pln)
                i += 1
                continue
            raise ValueError(f"Unexpected non-proof line inside proof block for lemma {lemma!r}: {ps[:80]!r}")
    if depth != 0 or bc != 0 or paren != 0 or in_str:
        raise ValueError(
            f"Unclosed proof block (depth={depth}, bc={bc}, paren={paren}, in_str={in_str}) for lemma {lemma!r}"
        )
    return proof_lines, i


def strip_injected_proof(spthy_text, flags, lemma):
    """
    Depth-1 #ifdef-evaluating single-span proof extractor/remover.

    Returns (restored_text, removed_active_blocks, extracted_active_proofs, inactive_proof_blocks).
    Only removes proof blocks attached to `lemma` inside ACTIVE #ifdef branches; any proof
    attached to `lemma` in an inactive branch is left in `restored_text` and counted in
    `inactive_proof_blocks`.
    """
    flags_set = set(flags)
    lines = spthy_text.splitlines(keepends=True)
    out_lines = []
    extracted = []
    removed_blocks = 0
    inactive_blocks = 0
    depth = 0
    active = True
    bc = 0
    in_str = False
    lem_re = re.compile(rf"^\s*lemma\s+{re.escape(lemma)}(?:\s|\[|:|$)")

    i = 0
    while i < len(lines):
        ln = lines[i]
        s = ln.strip()
        if re.match(r"^#ifdef(?:\s|$)", s):
            depth += 1
            if depth > 1:
                raise ValueError(f"Nested #ifdef (depth={depth}) at line {i + 1}")
            active = eval_ifdef_expr(s[len("#ifdef"):].strip(), flags_set)
            out_lines.append(ln)
            i += 1
            continue
        if re.match(r"^#endif(?:\s|$)", s):
            if s != "#endif":
                raise ValueError(f"Unexpected tokens after #endif at line {i + 1}: {s!r}")
            depth -= 1
            if depth < 0:
                raise ValueError(f"Unmatched #endif at line {i + 1}")
            active = True
            out_lines.append(ln)
            i += 1
            continue
        if re.match(r"^#(else|elif|ifndef)\b", s):
            raise ValueError(f"Unsupported preprocessor directive at line {i + 1}: {s!r}")

        prev_bc, prev_str = bc, in_str
        code_ln, bc, in_str, stray = _strip_line_comments_strict(ln, bc, in_str)
        if stray:
            raise ValueError(f"Stray '*/' at line {i + 1}")
        if prev_bc == 0 and not prev_str and lem_re.match(code_ln):
            end_idx, end_bc = _scan_lemma_formula_end(lines, i, lemma)
            out_lines.extend(lines[i:end_idx + 1])
            bc = end_bc
            in_str = False
            if end_bc == 0:
                proof_lines, next_i = _consume_proof_block(lines, end_idx + 1, lemma, initial_bc=0)
            else:
                proof_lines, next_i = [], end_idx + 1
            if proof_lines:
                if active:
                    removed_blocks += 1
                    extracted.append("".join(proof_lines))
                else:
                    inactive_blocks += 1
                    out_lines.extend(proof_lines)
            i = next_i
            continue

        out_lines.append(ln)
        i += 1

    if depth != 0:
        raise ValueError(f"Unbalanced #ifdef/#endif (remaining depth={depth})")
    if bc != 0 or in_str:
        raise ValueError(f"Unclosed comment or string at EOF (bc={bc}, in_str={in_str})")
    return "".join(out_lines), removed_blocks, extracted, inactive_blocks


def inject_pruned_proof(orig_text, flags, lemma, pruned_proof, require_trace_proof=True):
    """
    Depth-1 #ifdef-evaluating single-span proof injector.

    Evaluates every #ifdef guard against `flags`, locates the EXACT single active compiled
    `lemma <lemma>` declaration, and injects `pruned_proof` ONLY into that single active
    block. Asserts:
      1. `injected_blocks == 1` (raises ValueError on 0 or >1),
      2. zero `sorry` inside `pruned_proof` (and zero `contradiction`/`induction` plus
         presence of `SOLVED // trace found` when `require_trace_proof=True`),
      3. exact single-removal round-trip (`removed_blocks == 1`, `inactive_blocks == 0`,
         and byte-for-byte identity back to `orig_text`).
    """
    proof_body = pruned_proof.strip("\n")
    if not proof_body.strip():
        raise ValueError(f"Empty pruned_proof for lemma {lemma!r}")
    for pln in proof_body.splitlines():
        if PREPROC_DIR_RE.match(pln):
            raise ValueError(f"Refusing to inject proof containing preprocessor directive for lemma {lemma!r}: {pln.strip()!r}")
    if re.search(r"\bsorry\b", proof_body):
        raise ValueError(f"Refusing to inject proof containing 'sorry' for lemma {lemma!r}")
    if require_trace_proof:
        if re.search(r"\bcontradiction\b", proof_body):
            raise ValueError(f"Refusing to inject trace proof containing 'contradiction' for lemma {lemma!r}")
        if re.search(r"\binduction\b", proof_body):
            raise ValueError(f"Refusing to inject trace proof containing 'induction' for lemma {lemma!r}")
        if not has_uncommented_solved_trace(proof_body):
            raise ValueError(f"Refusing to inject trace proof missing uncommented 'SOLVED // trace found' for lemma {lemma!r}")

    flags_set = set(flags)
    lines = orig_text.splitlines(keepends=True)
    out_lines = []
    injected_blocks = 0
    depth = 0
    active = True
    bc = 0
    in_str = False
    lem_re = re.compile(rf"^\s*lemma\s+{re.escape(lemma)}(?:\s|\[|:|$)")

    i = 0
    while i < len(lines):
        ln = lines[i]
        s = ln.strip()
        if re.match(r"^#ifdef(?:\s|$)", s):
            depth += 1
            if depth > 1:
                raise ValueError(f"Nested #ifdef (depth={depth}) at line {i + 1}")
            active = eval_ifdef_expr(s[len("#ifdef"):].strip(), flags_set)
            out_lines.append(ln)
            i += 1
            continue
        if re.match(r"^#endif(?:\s|$)", s):
            if s != "#endif":
                raise ValueError(f"Unexpected tokens after #endif at line {i + 1}: {s!r}")
            depth -= 1
            if depth < 0:
                raise ValueError(f"Unmatched #endif at line {i + 1}")
            active = True
            out_lines.append(ln)
            i += 1
            continue
        if re.match(r"^#(else|elif|ifndef)\b", s):
            raise ValueError(f"Unsupported preprocessor directive at line {i + 1}: {s!r}")

        prev_bc, prev_str = bc, in_str
        code_ln, bc, in_str, stray = _strip_line_comments_strict(ln, bc, in_str)
        if stray:
            raise ValueError(f"Stray '*/' at line {i + 1}")
        if active and prev_bc == 0 and not prev_str and lem_re.match(code_ln):
            end_idx, end_bc = _scan_lemma_formula_end(lines, i, lemma)
            existing_proof, _ = _consume_proof_block(lines, end_idx + 1, lemma, initial_bc=end_bc)
            if existing_proof:
                raise ValueError(f"Refusing to inject proof into lemma {lemma!r} that already has an attached proof block")
            chunk = list(lines[i:end_idx + 1])
            if chunk and not chunk[-1].endswith("\n"):
                chunk[-1] = chunk[-1] + "\n"
            out_lines.extend(chunk)
            out_lines.append(proof_body + "\n")
            injected_blocks += 1
            bc = end_bc
            in_str = False
            i = end_idx + 1
            continue

        out_lines.append(ln)
        i += 1

    if depth != 0:
        raise ValueError(f"Unbalanced #ifdef/#endif (remaining depth={depth})")
    if bc != 0 or in_str:
        raise ValueError(f"Unclosed comment or string at EOF (bc={bc}, in_str={in_str})")
    if injected_blocks != 1:
        raise ValueError(
            f"Expected exactly 1 active compiled block for lemma {lemma!r} under flags "
            f"{sorted(flags_set)}, found {injected_blocks}"
        )

    injected = "".join(out_lines)
    restored, removed_blocks, extracted, inactive_blocks = strip_injected_proof(injected, flags, lemma)
    if removed_blocks != 1 or inactive_blocks != 0 or restored != orig_text:
        raise ValueError(
            f"Model integrity round-trip failed for lemma {lemma!r} "
            f"(removed_blocks={removed_blocks}, inactive_blocks={inactive_blocks}, exact={restored == orig_text})"
        )
    if len(extracted) != 1 or extracted[0] != proof_body + "\n":
        raise ValueError(f"Extracted proof mismatch during round-trip check for lemma {lemma!r}")
    return injected


def batch_kernel_verify(
    spthy_path, flags, lemma, pruned_proof, out_dir,
    timeout_s=600, tamarin_bin=None, maude_bin=None,
):
    """Inject pruned_proof verbatim into the single active #ifdef block and run batch kernel check (NO --prove!)."""
    tamarin = resolve_tamarin(tamarin_bin)
    maude = resolve_maude(maude_bin)

    os.makedirs(out_dir, exist_ok=True)
    with open(spthy_path, encoding="utf-8") as f:
        orig = f.read()
    injected = inject_pruned_proof(orig, flags, lemma, pruned_proof, require_trace_proof=True)

    inj_path = os.path.join(out_dir, "injected.spthy")
    with open(inj_path, "w", encoding="utf-8") as f:
        f.write(injected)

    for fn in ("meta.json", "result.spthy", "trace.dot", "trace.json"):
        fp = os.path.join(out_dir, fn)
        if os.path.exists(fp):
            os.remove(fp)

    core_cmd = [
        bare_tool_name(tamarin, "tamarin-prover"), "injected.spthy",
        f"--with-maude={bare_tool_name(maude, 'maude')}",
        "--derivcheck-timeout=60",
        "--quiet",
    ] + [f"-D={fl}" for fl in flags] + [
        "--open-chains=1000",
        "--saturation=1000",
        "--output=result.spthy",
        "--output-dot=trace.dot",
        "--output-json=trace.json",
        "+RTS", "-N2", "-M32G", "-RTS",
    ]
    cmd, py_timeout = wrap_timed_command(core_cmd, timeout_s)
    t0 = time.time()
    try:
        p = subprocess.run(
            cmd, cwd=out_dir, capture_output=True, text=True,
            env=make_env(tamarin, maude), timeout=py_timeout,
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

    with open(os.path.join(out_dir, "analysis.log"), "w", encoding="utf-8") as f:
        f.write(stdout)
        if time_block:
            f.write("\n" + time_block + "\n")
    with open(os.path.join(out_dir, "stderr.log"), "w", encoding="utf-8") as f:
        f.write(tamarin_stderr + ("\n" if tamarin_stderr and not tamarin_stderr.endswith("\n") else ""))

    # Parse target lemma outcome strictly inside `summary of summaries:`
    quant_found, out_found = None, None
    in_sum = False
    sum_re = re.compile(rf"^\s+{re.escape(lemma)}\s+\((all-traces|exists-trace)\):\s+(.+?)\s*$")
    for line in stdout.splitlines():
        if "summary of summaries:" in line:
            in_sum = True
            continue
        if in_sum:
            if line.strip().startswith("====="):
                break
            sm_line = sum_re.match(line)
            if sm_line:
                quant_found, out_found = sm_line.group(1), sm_line.group(2).strip()
                break
    res_path = os.path.join(out_dir, "result.spthy")
    if os.path.exists(res_path):
        with open(res_path, encoding="utf-8") as f:
            res_spthy = f.read()
    else:
        res_spthy = ""
    dot_path = os.path.join(out_dir, "trace.dot")
    json_path = os.path.join(out_dir, "trace.json")
    dot_ok = os.path.exists(dot_path) and os.path.getsize(dot_path) > 0
    json_ok = False
    if os.path.exists(json_path) and os.path.getsize(json_path) > 0:
        try:
            with open(json_path, encoding="utf-8") as f:
                jdata = json.load(f)
            json_ok = any(g.get("jgNodes") for g in jdata.get("graphs", []))
        except Exception:
            json_ok = False

    expected_ok = False
    if quant_found and out_found:
        if quant_found == "all-traces":
            expected_ok = out_found.startswith("falsified - found trace (")
        elif quant_found == "exists-trace":
            expected_ok = out_found.startswith("verified (")

    stderr_warn = any(
        bad in tamarin_stderr
        for bad in ("WARNING:", "[Open Chains]", "Too many chain constraints")
    )
    if rc != 0 or not expected_ok or "unannotated" in res_spthy or not (dot_ok and json_ok) or stderr_warn:
        return False, {
            "rc": rc,
            "outcome": out_found if out_found else f"FAIL(rc={rc})",
            "unannotated": ("unannotated" in res_spthy),
            "dot_ok": dot_ok,
            "json_ok": json_ok,
            "stderr_warn": stderr_warn,
            "wall_s": elapsed,
        }

    outcome = out_found
    sm = re.search(r"\((\d+)\s+steps?\)", outcome)
    steps = int(sm.group(1)) if sm else 0
    rm = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", time_block)
    rss_kb = int(rm.group(1)) if rm else 0
    wm = re.search(r"Elapsed \(wall clock\) time.*?:\s*(?:(\d+):)?(\d+):([\d.]+)", time_block)
    wall_s = round((int(wm.group(1)) * 3600 if wm.group(1) else 0) + int(wm.group(2)) * 60 + float(wm.group(3)), 2) if wm else elapsed

    return True, {
        "quant": quant_found,
        "outcome": outcome,
        "steps": steps,
        "wall_s": wall_s,
        "rss_kb": rss_kb,
        "trace": "yes",
        "method": "guided_kernel_checked",
    }
