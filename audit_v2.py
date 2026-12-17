#!/usr/bin/env python3
"""
Standalone automated integrity audit & statistics generator for the multi-principal
OpenID4VCI 1.1 Tamarin 1.12.0 verification artifact.

Completely self-contained: resolves all paths relative to the repository root (or --root),
requires only Python 3 standard library, and enforces 11 integrity checks:
  1. Well-formedness logs: every profile in profiles.json has a clean WF log with
     success banner, 0 WARNING:, 0 [Open Chains], 0 Too many chain constraints, and
     compiled (lemma, quantifier) list matching #ifdef evaluation of oid4vci_multi.spthy.
  2. Exact 1-to-1 target-lemma completeness: 0 missing/extra/duplicate/timeout rows;
     all compiled [reuse] helpers, S1, S2 strictly V; S3 == F iff META_DISHONEST in flags.
  3. stderr.log cleanliness: 0 warnings/errors/OOMs/timeouts/signals across all
     batches/*/stderr.log and runs/*/stderr.log.
  4. meta.json <-> manifest.txt <-> analysis.log <-> result.spthy provenance parity:
     anchored outcome/step regexes, Exit status: 0, exact -D= flag set parity,
     wall_s/rss_kb parity, compiled rules/restrictions/lemmas parity against active
     #ifdef evaluation, and Tamarin 1.12.0 / Maude 3.4 / WF-clean footer in result.spthy.
  5. Complete proof-tree soundness: 0 sorry and 0 SOLVED // trace found on complete
     universal proofs (V all-traces + NEG exists-trace); SOLVED // trace found and
     trace=yes on all F/POS rows; 0 unannotated steps; 0 axiom/sorry in oid4vci_multi.spthy.
  6. Guided kernel-checked integrity (injected.spthy): exact removed_blocks == 1 inside
     the active #ifdef branch, byte-for-byte identity with oid4vci_multi.spthy outside
     that proof block, 0 sorry/contradiction/induction inside the injected proof,
     batch kernel-check command omitting --prove, and all compiled [reuse] helpers V
     with 0 sorry in batches/<profile>__main/result.spthy.
  7. Zero orphan directories/files in wellformedness/, batches/, and runs/.
  8. Exported traces (trace.json + trace.dot): valid non-empty trace.json graph on every
     F/POS row, 100% unique protocol-rule coverage across manifest-referenced traces
     (dynamically derived from oid4vci_multi.spthy, explicitly checking all 4 wait-pattern
     reply rules & 5 Wallet wait patterns), trace.dot syntax validity, and exact
     protocol-rule node-label parity between trace.dot and trace.json.
  9. Source #ifdef hygiene: max_depth <= 1, balanced #ifdef/#endif, and 0 dead rule,
     lemma, or restriction blocks across all profiles in profiles.json.
 10. Complete 16-witness-to-property cross-consistency invariants.
 11. Host-path portability hygiene across repository scripts, metadata, manifests, logs,
     and WF logs, plus strict SHA-256 checks for bundled model/spec files and upstream digests.
"""
import argparse
import glob
import hashlib
import json
import math
import os
import re
import shlex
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
WAIT_PATTERN_REPLY_RULES = [
    "AdvAS_Authz_Reply",
    "AdvAS_Authz_NoIss_Reply",
    "AdvAS_TokenRT_Reply",
    "AdvISS_Defer_TxReply",
]
WALLET_WAIT_RULES = [
    "W_Callback",
    "W_Callback_NoIss",
    "W_Callback_RT",
    "W_Refresh",
    "W_DeferReq",
]
WITNESS_PROPERTY_IMPLICATIONS = {
    "witness_mixup": ["holder_binding"],
    "witness_offer_substitution": ["holder_binding"],
    "witness_offer_cotenant": ["holder_binding"],
    "witness_pkce_redirect_theft": ["holder_binding"],
    "witness_dishonest_meta_scope": ["holder_binding"],
    "witness_dishonest_meta_pac": ["holder_binding"],
    "witness_cotenant_replay": ["holder_binding", "auth_issuance", "token_for_issuer"],
    "witness_tenant_mint": ["holder_binding", "auth_issuance", "token_for_issuer"],
    "witness_cross_tenant_self": ["auth_issuance", "token_for_issuer"],
    "witness_cross_tenant_self_pac": ["auth_issuance", "token_for_issuer"],
    "witness_proof_replay": ["proof_subject", "proof_for_issuer", "issuance_agreement", "one_issuance_per_key"],
    "witness_att_proof_replay": ["proof_subject", "proof_for_issuer", "issuance_agreement", "one_issuance_per_key"],
    "witness_pkce_theft": ["holder_binding", "holder_binding_cross", "proof_subject", "wallet_receives_own"],
    "witness_pkce_code_injection": ["proof_subject", "wallet_receives_own"],
    "witness_deferred_cotenant_replay": ["token_for_issuer"],
    "witness_istate_injection": ["issuer_state_origin"],
}

# Built dynamically so audit_v2.py itself passes its own Check #11 hygiene scan.
FORBIDDEN_PATH_TOKENS = (
    "/h" + "ome/",
    "/r" + "oot/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "C:\\\\Us" + "ers\\\\",
)
FORBIDDEN_HYGIENE_TOKENS = FORBIDDEN_PATH_TOKENS
FORBIDDEN_MAUDE_BANNER_TOKENS = FORBIDDEN_PATH_TOKENS
FORBIDDEN_WINDOWS_HOME_RE = re.compile(
    r"(?<![A-Za-z0-9_])[A-Za-z]:(?:\\/|\\{1,2}|/)" + "us" + "ers" + r"(?:\\/|\\{1,2}|/)",
    re.IGNORECASE,
)
FORBIDDEN_JSON_UNIX_HOME_RE = re.compile(
    r"\\/(?:" + "h" + "ome|" + "r" + "oot|" + "Us" + "ers" + r")\\/"
)

ALLOWED_BATCH_METHODS = frozenset({"auto_batch", "auto_seqdfs_batch"})
ALLOWED_RUN_METHODS = frozenset({"auto_single", "auto_seqdfs", "guided_kernel_checked"})

ANCHORED_OUTCOME_RE = re.compile(
    r"^(verified|falsified - found trace|falsified - no trace found)\s+\((\d+)\s+steps?\)$"
)
ANCHORED_SUMMARY_LINE_RE = re.compile(
    r"^\s+([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):\s+"
    r"((?:verified|falsified - found trace|falsified - no trace found)\s+\((\d+)\s+steps?\))\s*$"
)
MAUDE_BANNER_LINE_RE = re.compile(r"^maude tool:\s*'(?:[^'\s]*[/\\])?maude[A-Za-z0-9._-]*'\s*$")

ALLOWED_TAMARIN_STDERR_LINE_RES = [
    MAUDE_BANNER_LINE_RE,
    re.compile(r"^\s*checking version:\s*[0-9.]+\.\s*OK\.\s*$"),
    re.compile(r"^\s*checking installation:\s*OK\.\s*$"),
    re.compile(
        r"^\[Theory [A-Za-z0-9_]+\]\s+"
        r"(?:Theory loaded|Theory translated|Derivation checks started|Derivation checks ended|Theory closed)\s*$"
    ),
    re.compile(r"^\[Saturating Sources\]\s+(?:Step [0-9]+ \(Max [0-9]+\)|Done)\s*$"),
]
ALLOWED_GNU_TIME_STDERR_LINE_RES = [
    re.compile(r"^\tCommand being timed:\s*\".*\"\s*$"),
    re.compile(r"^\tUser time \(seconds\):\s*[0-9]+(?:\.[0-9]+)?\s*$"),
    re.compile(r"^\tSystem time \(seconds\):\s*[0-9]+(?:\.[0-9]+)?\s*$"),
    re.compile(r"^\tPercent of CPU this job got:\s*(?:[0-9]+|\?)%\s*$"),
    re.compile(r"^\tElapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(?:[0-9]+:)?[0-9]+:[0-9]+(?:\.[0-9]+)?\s*$"),
    re.compile(r"^\tAverage (?:shared text|unshared data|stack|total|resident set) size \(kbytes\):\s*[0-9]+\s*$"),
    re.compile(r"^\tMaximum resident set size \(kbytes\):\s*[0-9]+\s*$"),
    re.compile(r"^\t(?:Major \(requiring I/O\)|Minor \(reclaiming a frame\)) page faults:\s*[0-9]+\s*$"),
    re.compile(r"^\t(?:Voluntary|Involuntary) context switches:\s*[0-9]+\s*$"),
    re.compile(r"^\tSwaps:\s*[0-9]+\s*$"),
    re.compile(r"^\tFile system (?:inputs|outputs):\s*[0-9]+\s*$"),
    re.compile(r"^\tSocket messages (?:sent|received):\s*[0-9]+\s*$"),
    re.compile(r"^\tSignals delivered:\s*0\s*$"),
    re.compile(r"^\tPage size \(bytes\):\s*[0-9]+\s*$"),
    re.compile(r"^\tExit status:\s*0\s*$"),
]
ALLOWED_STDERR_LINE_RES = ALLOWED_TAMARIN_STDERR_LINE_RES + ALLOWED_GNU_TIME_STDERR_LINE_RES
STDERR_FATAL_SUBSTRINGS = (
    "WARNING:",
    "Heap exhausted",
    "Out of memory",
    "Killed",
    "Terminated",
    "Segmentation fault",
    "Bus error",
    "Aborted",
    "Stack overflow",
    "Fatal error",
    "parse error",
    "tamarin-prover:",
    "Command terminated by signal",
    "Command exited with non-zero status",
    "Exception",
    "[Open Chains]",
    "Too many chain constraints",
)
GNU_TIME_TELEMETRY_PREFIXES = (
    "\tCommand being timed:",
    "\tExit status:",
    "\tMaximum resident set size (kbytes):",
    "\tElapsed (wall clock) time",
    "\tSignals delivered:",
)


CMD_MAUDE_ARG_RE = re.compile(r"--with-maude=(?:[^'\"\s]*[/\\])?maude[A-Za-z0-9._-]*")
CMD_DERIV_ARG_RE = re.compile(r"--derivcheck-timeout=[1-9][0-9]*")
CMD_DFLAG_ARG_RE = re.compile(r"-D=([A-Za-z0-9_]+)")
CMD_PROVE_ARG_RE = re.compile(r"--prove=([A-Za-z0-9_]+)")
CMD_RTS_N_RE = re.compile(r"-N[1-9][0-9]*")
CMD_RTS_M_RE = re.compile(r"-M[1-9][0-9]*[KMGkmg]?")
CMD_TIMEOUT_DUR_RE = re.compile(r"(?:[1-9][0-9]*(?:\.[0-9]+)?|0?\.[0-9]*[1-9][0-9]*)[smhd]?")
CMD_TIMEOUT_EXE_RE = re.compile(r"(?:[^'\"\\\s]*/)?timeout")
CMD_TAMARIN_EXE_RE = re.compile(r"(?:[^'\"\s]*[/\\])?tamarin-prover")


def _is_strict_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _is_finite_number(x):
    if not isinstance(x, (int, float)) or isinstance(x, bool):
        return False
    try:
        return math.isfinite(float(x))
    except OverflowError:
        return False


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for ch in iter(lambda: f.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


def eval_ifdef_expr(expr, flags_set):
    """Evaluate a Tamarin #ifdef boolean expression (not, &, |, parentheses, flag names)."""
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


def _strip_line_for_decls(line, bc_depth, in_str=False):
    """Return (code_without_comments_or_string_contents, new_bc_depth, new_in_str, stray_close)."""
    bc = int(bc_depth)
    if bc > 0:
        if "/*" not in line and "*/" not in line:
            return "", bc, in_str, False
    elif in_str:
        if '"' not in line:
            return "", 0, True, False
    else:
        if "/*" not in line and "*/" not in line and "//" not in line and '"' not in line:
            return line, 0, False, False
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
            if line[i] == '"':
                in_str = False
                out.append('"')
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


def _advance_solve_parens_with_arg(line, paren, start_idx=0, has_arg=False):
    """
    Advance parenthesis depth across a `solve(...)` or `by solve(...)` line (already comment-stripped).
    Returns (new_paren, trailing_text, has_arg). If paren drops below 0, returns (-1, "", has_arg).
    When paren reaches 0, `trailing_text` is any non-whitespace remainder after the closing ')',
    and `has_arg` is True iff at least one non-whitespace char occurred inside the outer `(...)`.
    """
    in_sq = False
    in_dq = False
    for idx in range(start_idx, len(line)):
        ch = line[idx]
        if in_sq:
            has_arg = True
            if ch == "'":
                in_sq = False
        elif in_dq:
            has_arg = True
            if ch == '"':
                in_dq = False
        elif ch == "'":
            if paren > 0:
                has_arg = True
            in_sq = True
        elif ch == '"':
            if paren > 0:
                has_arg = True
            in_dq = True
        elif ch == "(":
            paren += 1
        elif ch == ")":
            paren -= 1
            if paren < 0:
                return -1, "", has_arg
            if paren == 0:
                return 0, line[idx + 1:].strip(), has_arg
        else:
            if paren > 0 and not ch.isspace():
                has_arg = True
    return paren, "", has_arg


def _advance_solve_parens(line, paren, start_idx=0):
    """
    Advance parenthesis depth across a `solve(...)` or `by solve(...)` line (already comment-stripped).
    Returns (new_paren, trailing_text). If paren drops below 0, returns (-1, "").
    When paren reaches 0, `trailing_text` is any non-whitespace remainder after the closing ')'.
    """
    new_paren, trail, _ = _advance_solve_parens_with_arg(line, paren, start_idx, False)
    return new_paren, trail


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
    """If lines[start_idx] starts a Tamarin proof block, return (proof_lines, next_idx)."""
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
    pending_zero = []
    pending_zero_state = None
    i = start_idx
    depth = 0
    paren = 0
    paren_is_by_solve = False
    paren_has_arg = False
    bc = 0
    in_str = False
    while i < len(lines):
        pln = lines[i]
        prev_bc, prev_in_str = bc, in_str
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
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ps, paren, 0, paren_has_arg)
                if paren < 0 or trail:
                    raise ValueError(f"Malformed solve(...) continuation for lemma {lemma!r}: {ps[:80]!r}")
                if paren == 0:
                    if not paren_has_arg:
                        raise ValueError(f"Empty solve(...) argument for lemma {lemma!r}")
                    if paren_is_by_solve:
                        paren_is_by_solve = False
                        if depth == 0:
                            break
            continue

        if depth == 0:
            if ps == "" and proof_lines:
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                if pending_zero_state is None:
                    pending_zero_state = (i, prev_bc, prev_in_str)
                pending_zero.append(pln)
                i += 1
                continue
            if ps == "simplify":
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                if pending_zero:
                    proof_lines.extend(pending_zero)
                    pending_zero = []
                    pending_zero_state = None
                proof_lines.append(pln)
                i += 1
                continue
            if ps.startswith("solve("):
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ps, 0, ps.index("("), False)
                if paren < 0 or trail:
                    raise ValueError(f"Malformed solve(...) step for lemma {lemma!r}: {ps[:80]!r}")
                if paren == 0 and not paren_has_arg:
                    raise ValueError(f"Empty solve(...) argument for lemma {lemma!r}")
                if pending_zero:
                    proof_lines.extend(pending_zero)
                    pending_zero = []
                    pending_zero_state = None
                proof_lines.append(pln)
                depth += 1
                i += 1
                continue
            if ps == "induction":
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                if pending_zero:
                    proof_lines.extend(pending_zero)
                    pending_zero = []
                    pending_zero_state = None
                proof_lines.append(pln)
                depth += 1
                i += 1
                continue
            if ps.startswith("by solve("):
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ps, 0, ps.index("("), False)
                if paren < 0 or trail:
                    raise ValueError(f"Malformed by solve(...) step for lemma {lemma!r}: {ps[:80]!r}")
                if paren == 0 and not paren_has_arg:
                    raise ValueError(f"Empty by solve(...) argument for lemma {lemma!r}")
                if pending_zero:
                    proof_lines.extend(pending_zero)
                    pending_zero = []
                    pending_zero_state = None
                proof_lines.append(pln)
                i += 1
                if paren == 0:
                    break
                paren_is_by_solve = True
                continue
            if ps in ("SOLVED", "sorry", "contradiction", "by contradiction", "by simplify", "by sorry"):
                if PREPROC_DIR_RE.match(pln) or stray:
                    raise ValueError(f"Invalid line inside proof block for lemma {lemma!r}: {pln.strip()!r}")
                if pending_zero:
                    proof_lines.extend(pending_zero)
                    pending_zero = []
                    pending_zero_state = None
                proof_lines.append(pln)
                i += 1
                break
            if pending_zero_state is not None:
                i, bc, in_str = pending_zero_state
                pending_zero = []
                pending_zero_state = None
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
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ps, 0, ps.index("("), False)
                if paren < 0 or trail:
                    raise ValueError(f"Malformed solve(...) step inside proof block for lemma {lemma!r}: {ps[:80]!r}")
                if paren == 0 and not paren_has_arg:
                    raise ValueError(f"Empty solve(...) argument inside proof block for lemma {lemma!r}")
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
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ps, 0, ps.index("("), False)
                if paren < 0 or trail:
                    raise ValueError(f"Malformed by solve(...) step inside proof block for lemma {lemma!r}: {ps[:80]!r}")
                if paren == 0 and not paren_has_arg:
                    raise ValueError(f"Empty by solve(...) argument inside proof block for lemma {lemma!r}")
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
    if pending_zero_state is not None and bc == 0 and not in_str:
        i = pending_zero_state[0]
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


def preprocess_spthy_depth1(orig_text, flags):
    """Evaluate depth-1 #ifdef blocks in orig_text against `flags` and return compiled text."""
    flags_set = set(flags)
    out = []
    depth = 0
    active = True
    for lineno, ln in enumerate(orig_text.splitlines(keepends=True), 1):
        s = ln.strip()
        if re.match(r"^#ifdef(?:\s|$)", s):
            depth += 1
            if depth > 1:
                raise ValueError(f"Nested #ifdef (depth={depth}) at line {lineno}")
            active = eval_ifdef_expr(s[len("#ifdef"):].strip(), flags_set)
        elif re.match(r"^#endif(?:\s|$)", s):
            if s != "#endif":
                raise ValueError(f"Unexpected tokens after #endif at line {lineno}: {s!r}")
            depth -= 1
            if depth < 0:
                raise ValueError(f"Unmatched #endif at line {lineno}")
            active = True
        elif re.match(r"^#(else|elif|ifndef)\b", s):
            raise ValueError(f"Unsupported preprocessor directive at line {lineno}: {s!r}")
        else:
            if active:
                out.append(ln)
    if depth != 0:
        raise ValueError(f"Unbalanced #ifdef/#endif (remaining depth={depth})")
    return "".join(out)


def evaluate_spthy_for_flags(orig_text, flags):
    """Return compiled rules, restrictions, (lemma, quant) pairs, and [reuse] lemmas for `flags`."""
    pp = preprocess_spthy_depth1(orig_text, flags)
    pp_nc = strip_comments(pp)
    rules = re.findall(r"^\s*rule\s+([A-Za-z0-9_]+)\s*(?:\[[^\]]*\])?:", pp_nc, re.M)
    restrictions = re.findall(r"^\s*restriction\s+([A-Za-z0-9_]+)\s*:", pp_nc, re.M)
    lemmas = []
    reuse_lemmas = []
    for m in re.finditer(
        r"^\s*lemma\s+([A-Za-z0-9_]+)\s*(?:\[([^\]]*)\])?\s*:\s*(exists-trace|all-traces)?\s*\"",
        pp_nc,
        re.M,
    ):
        lname = m.group(1)
        attrs = m.group(2) or ""
        quant = m.group(3) or "all-traces"
        lemmas.append((lname, quant))
        if re.search(r"\breuse\b", attrs):
            reuse_lemmas.append(lname)
    return {
        "rules": rules,
        "restrictions": restrictions,
        "lemmas": lemmas,
        "reuse_lemmas": reuse_lemmas,
    }


def check_source_ifdef_hygiene(orig_text, profiles_spec):
    """Verify max_depth <= 1, balanced #ifdef/#endif, valid guards, and 0 dead rule/lemma/restriction blocks."""
    issues = []
    depth = 0
    max_depth = 0
    blocks = []
    cur = None
    for lineno, ln in enumerate(orig_text.splitlines(), 1):
        s = ln.strip()
        if re.match(r"^#ifdef(?:\s|$)", s):
            depth += 1
            max_depth = max(max_depth, depth)
            expr = s[len("#ifdef"):].strip()
            if depth > 1:
                issues.append(f"nested_ifdef_L{lineno}(depth={depth})")
            else:
                try:
                    eval_ifdef_expr(expr, set())
                except Exception as exc:
                    issues.append(f"invalid_ifdef_expr_L{lineno}: {exc}")
                cur = (lineno, expr, [])
        elif re.match(r"^#endif(?:\s|$)", s):
            if s != "#endif":
                issues.append(f"trailing_endif_tokens_L{lineno}: {s}")
            depth -= 1
            if depth < 0:
                issues.append(f"unmatched_endif_L{lineno}")
                depth = 0
            elif depth == 0 and cur is not None:
                blocks.append(cur)
                cur = None
        elif re.match(r"^#(else|elif|ifndef)\b", s):
            issues.append(f"unsupported_directive_L{lineno}: {s}")
        elif cur is not None and depth == 1:
            cur[2].append(ln)

    if depth != 0:
        issues.append(f"unclosed_ifdef(remaining_depth={depth})")

    flag_sets = [set(entry["flags"]) for entry in profiles_spec.values()]
    dead_blocks = []
    for start_ln, expr, blines in blocks:
        body_nc = strip_comments("\n".join(blines))
        decls = re.findall(r"^\s*(?:rule|lemma|restriction)\s+([A-Za-z0-9_]+)\b", body_nc, re.M)
        if not decls:
            continue
        try:
            active_anywhere = any(eval_ifdef_expr(expr, fset) for fset in flag_sets)
        except Exception:
            active_anywhere = False
        if not active_anywhere:
            dead_blocks.append((start_ln, expr, decls))
    return max_depth, len(blocks), dead_blocks, issues


def parse_manifest(man_path):
    rows = []
    headers = {}
    parse_errors = []
    with open(man_path, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            ln = raw.strip()
            if not ln:
                continue
            if ln.startswith("#"):
                m = re.match(r"^#\s*(Model|Spec)\s+SHA-256:\s*([0-9a-f]{64})\s*$", ln)
                if m:
                    headers[m.group(1)] = m.group(2)
                continue
            parts = [x.strip() for x in ln.split("|")]
            if len(parts) != 11:
                parse_errors.append(f"manifest L{lineno}: expected 11 columns, got {len(parts)}")
                continue
            try:
                if not re.fullmatch(r"[0-9]+", parts[5]):
                    raise ValueError(f"invalid steps: {parts[5]!r}")
                if not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", parts[6]):
                    raise ValueError(f"invalid wall_s: {parts[6]!r}")
                if not re.fullmatch(r"[0-9]+", parts[7]):
                    raise ValueError(f"invalid rss_kb: {parts[7]!r}")
                steps_val = int(parts[5])
                wall_val = float(parts[6])
                rss_val = int(parts[7])
                if not math.isfinite(wall_val):
                    raise ValueError(f"non-finite wall_s: {parts[6]!r}")
                if steps_val < 0 or wall_val < 0 or rss_val < 0:
                    raise ValueError(
                        f"negative numeric field: steps={steps_val}, wall_s={wall_val}, rss_kb={rss_val}"
                    )
                rows.append({
                    "path": parts[0],
                    "profile": parts[1],
                    "lemma": parts[2],
                    "quant": parts[3],
                    "outcome": parts[4],
                    "steps": steps_val,
                    "wall_s": wall_val,
                    "rss_kb": rss_val,
                    "trace": parts[8],
                    "method": parts[9],
                    "flags": parts[10].split(),
                })
            except (ValueError, OverflowError) as exc:
                parse_errors.append(f"manifest L{lineno}: {exc}")
    return rows, headers, parse_errors


def parse_wf_lemmas(wf_txt):
    lemmas = []
    in_sum = False
    for raw_line in wf_txt.split("\n"):
        line = raw_line[:-1] if raw_line.endswith("\r") else raw_line
        if re.fullmatch(r"[ \t]*summary of summaries:[ \t]*", line):
            in_sum = True
            continue
        if in_sum:
            if re.match(r"^[ \t]*=====", line):
                break
            m = re.match(r"^\s+([A-Za-z0-9_]+)\s+\((all-traces|exists-trace)\):", line)
            if m:
                lemmas.append((m.group(1), m.group(2)))
    return lemmas


def parse_analysis_log_summaries(log_txt):
    """Parse anchored (quant, outcome, steps) strictly from `summary of summaries:`, plus duplicate lemma names."""
    out = {}
    dups = []
    in_sum = False
    for raw_line in log_txt.split("\n"):
        line = raw_line[:-1] if raw_line.endswith("\r") else raw_line
        if re.fullmatch(r"[ \t]*summary of summaries:[ \t]*", line):
            in_sum = True
            continue
        if not in_sum:
            continue
        if re.match(r"^[ \t]*=====", line):
            break
        m = ANCHORED_SUMMARY_LINE_RE.match(line)
        if m:
            lem, q, outcome = m.group(1), m.group(2), m.group(3).strip()
            try:
                steps = int(m.group(4))
            except (ValueError, OverflowError):
                steps = None
            if lem in out:
                dups.append(lem)
            out[lem] = (q, outcome, steps)
    return out, dups


def extract_time_block_info(log_txt, stderr_txt):
    """Extract GNU /usr/bin/time -v telemetry from analysis.log (or stderr.log fallback), requiring exactly 1 timed block."""
    log_cnt = log_txt.count("\tCommand being timed:")
    err_cnt = stderr_txt.count("\tCommand being timed:")
    if log_cnt + err_cnt != 1:
        return None
    if log_cnt == 1:
        timed_stream, other = log_txt, stderr_txt
    else:
        timed_stream, other = stderr_txt, log_txt
    idx = timed_stream.index("\tCommand being timed:")
    if idx > 0 and timed_stream[idx - 1] != "\n":
        return None
    prefix, src = timed_stream[:idx], timed_stream[idx:]
    # Reject spoofed GNU time telemetry leaking before Command being timed, in the non-timed stream, or duplicated in src
    for spoof_tok in GNU_TIME_TELEMETRY_PREFIXES:
        if spoof_tok in other or spoof_tok in prefix or src.count(spoof_tok) > 1:
            return None
    cm_all = re.findall(r"^\tCommand being timed:\s*\"([^\"\r\n]+)\"\s*$", src, re.M)
    wm_all = re.findall(
        r"^\tElapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*(?:([0-9]+):)?([0-9]+):([0-9]+(?:\.[0-9]+)?)\s*$",
        src,
        re.M,
    )
    rm_all = re.findall(r"^\tMaximum resident set size \(kbytes\):\s*([0-9]+)\s*$", src, re.M)
    em_all = re.findall(r"^\tExit status:\s*([0-9]+)\s*$", src, re.M)
    sm_all = re.findall(r"^\tSignals delivered:\s*([0-9]+)\s*$", src, re.M)
    cmd_str = cm_all[0] if len(cm_all) == 1 else None
    cmd_parse_error = False
    if cmd_str:
        try:
            shlex.split(cmd_str)
        except ValueError:
            cmd_parse_error = True
        cmd_toks = cmd_str.split()
    else:
        cmd_toks = []
    dflags = []
    malformed_dflags = []
    _DEFINE_PREFIXES = ("--def", "--defi", "--defin", "--define", "--defines")
    for tok in cmd_toks:
        if tok.startswith("-D") or any(tok == p or tok.startswith(p + "=") for p in _DEFINE_PREFIXES):
            m_df = re.fullmatch(r"-D=([A-Za-z0-9_]+)", tok)
            if m_df:
                dflags.append(m_df.group(1))
            else:
                malformed_dflags.append(tok)
    wall_s = None
    if len(wm_all) == 1:
        h_s, m_s, s_s = wm_all[0]
        try:
            h = int(h_s) if h_s else 0
            cand_wall = round(h * 3600 + int(m_s) * 60 + float(s_s), 2)
            if math.isfinite(cand_wall):
                wall_s = cand_wall
        except (ValueError, OverflowError):
            wall_s = None
    rss_kb = None
    if len(rm_all) == 1:
        try:
            rss_kb = int(rm_all[0])
        except (ValueError, OverflowError):
            rss_kb = None
    exit_status = None
    if len(em_all) == 1:
        try:
            exit_status = int(em_all[0])
        except (ValueError, OverflowError):
            exit_status = None
    signals = None
    if len(sm_all) == 1:
        try:
            signals = int(sm_all[0])
        except (ValueError, OverflowError):
            signals = None
    return {
        "command": cmd_str,
        "cmd_parse_error": cmd_parse_error,
        "dflags": dflags,
        "malformed_dflags": malformed_dflags,
        "wall_s": wall_s,
        "rss_kb": rss_kb,
        "exit_status": exit_status,
        "signals": signals,
    }


def _has_clean_path_separators(path_str):
    return not (("/" in path_str and "\\" in path_str) or "\\\\" in path_str)


def validate_tamarin_command(
    cmd_str,
    method,
    expected_flags,
    needs_trace_out,
    is_run=False,
    run_lemma=None,
    required_proves=None,
    exact_proves=None,
    cmd_parse_error=False,
):
    """
    Validate a GNU time `Command being timed:` Tamarin invocation against a strict token allowlist.

    Returns (issues_list, pos_args, cmd_prove_names).
    """
    issues = []
    if not cmd_str:
        issues.append("missing_command_being_timed")
        if cmd_parse_error:
            issues.append("cmd_unbalanced_quotes")
        return issues, [], []

    if not cmd_parse_error:
        try:
            shlex.split(cmd_str)
        except ValueError:
            cmd_parse_error = True
    if cmd_parse_error:
        issues.append("cmd_unbalanced_quotes")
        return issues, [], []
    if "'" in cmd_str or '"' in cmd_str:
        issues.append("cmd_disallowed_quotes")

    # GNU /usr/bin/time -v joins raw argv tokens with spaces without shell escaping;
    # split strictly on whitespace so shell-quoting/escaping tricks cannot hide mangled flags.
    cmd_tok_list = cmd_str.split()
    cmd_idx = 0
    if cmd_tok_list and (cmd_tok_list[0] == "timeout" or cmd_tok_list[0].endswith("/timeout")):
        if (
            CMD_TIMEOUT_EXE_RE.fullmatch(cmd_tok_list[0])
            and len(cmd_tok_list) >= 3
            and CMD_TIMEOUT_DUR_RE.fullmatch(cmd_tok_list[1])
        ):
            cmd_idx = 2
        else:
            issues.append("malformed_timeout_wrapper_in_cmd")
            cmd_idx = len(cmd_tok_list)
    cmd_exe = cmd_tok_list[cmd_idx] if cmd_idx < len(cmd_tok_list) else ""
    if not (CMD_TAMARIN_EXE_RE.fullmatch(cmd_exe) and _has_clean_path_separators(cmd_exe)):
        issues.append(f"invalid_cmd_executable({cmd_exe})")
    cmd_args = cmd_tok_list[cmd_idx + 1:]

    pos_args = []
    maude_cnt = 0
    deriv_cnt = 0
    quiet_cnt = 0
    dflags = []
    prove_names = []
    open_chains_cnt = 0
    saturation_cnt = 0
    output_cnt = 0
    dot_cnt = 0
    json_cnt = 0
    sot_cnt = 0
    in_rts = False
    rts_blocks = 0
    rts_block_args = 0
    rts_n_cnt = 0
    rts_m_cnt = 0
    disallowed = []

    for tok in cmd_args:
        if tok == "+RTS":
            if in_rts:
                issues.append("cmd_nested_+RTS")
            else:
                in_rts = True
                rts_blocks += 1
                rts_block_args = 0
                rts_n_cnt = 0
                rts_m_cnt = 0
            continue
        if tok == "-RTS":
            if not in_rts:
                issues.append("cmd_unmatched_-RTS")
            else:
                if rts_block_args == 0:
                    issues.append("cmd_empty_+RTS_block")
                in_rts = False
            continue
        if in_rts:
            if CMD_RTS_N_RE.fullmatch(tok):
                rts_n_cnt += 1
                rts_block_args += 1
                if rts_n_cnt > 1:
                    issues.append("cmd_duplicate_rts_-N")
            elif CMD_RTS_M_RE.fullmatch(tok):
                rts_m_cnt += 1
                rts_block_args += 1
                if rts_m_cnt > 1:
                    issues.append("cmd_duplicate_rts_-M")
            else:
                disallowed.append(tok)
            continue

        if CMD_MAUDE_ARG_RE.fullmatch(tok) and _has_clean_path_separators(tok[len("--with-maude="):]):
            maude_cnt += 1
        elif CMD_DERIV_ARG_RE.fullmatch(tok):
            deriv_cnt += 1
        elif tok == "--quiet":
            quiet_cnt += 1
        elif tok == "--open-chains=1000":
            open_chains_cnt += 1
        elif tok == "--saturation=1000":
            saturation_cnt += 1
        elif tok == "--output=result.spthy":
            output_cnt += 1
        elif tok == "--output-dot=trace.dot":
            dot_cnt += 1
        elif tok == "--output-json=trace.json":
            json_cnt += 1
        elif tok == "--stop-on-trace=SEQDFS":
            sot_cnt += 1
        else:
            m_df = CMD_DFLAG_ARG_RE.fullmatch(tok)
            if m_df is not None:
                dflags.append(m_df.group(1))
                continue
            m_pr = CMD_PROVE_ARG_RE.fullmatch(tok)
            if m_pr is not None:
                prove_names.append(m_pr.group(1))
                continue
            if tok and not tok.startswith("-"):
                pos_args.append(tok)
            else:
                disallowed.append(tok)

    if in_rts:
        issues.append("cmd_unclosed_+RTS_block")
    if rts_blocks > 1:
        issues.append(f"cmd_multiple_+RTS_blocks({rts_blocks})")
    if disallowed:
        issues.append(f"cmd_disallowed_tokens({disallowed[:5]})")

    if maude_cnt != 1:
        issues.append(f"cmd_invalid_--with-maude_count({maude_cnt})")
    if deriv_cnt != 1:
        issues.append(f"cmd_invalid_--derivcheck-timeout_count({deriv_cnt})")
    if quiet_cnt > 1:
        issues.append(f"cmd_duplicate_--quiet({quiet_cnt})")
    if open_chains_cnt != 1 or saturation_cnt != 1:
        issues.append(
            f"cmd_invalid_open_chains_or_saturation_1000(oc={open_chains_cnt},sat={saturation_cnt})"
        )
    if output_cnt != 1:
        issues.append(f"cmd_invalid_--output_count({output_cnt})")

    if needs_trace_out:
        if dot_cnt != 1:
            issues.append(f"cmd_invalid_--output-dot_count({dot_cnt})")
        if json_cnt != 1:
            issues.append(f"cmd_invalid_--output-json_count({json_cnt})")
    else:
        if dot_cnt > 1:
            issues.append(f"cmd_invalid_--output-dot_count({dot_cnt})")
        if json_cnt > 1:
            issues.append(f"cmd_invalid_--output-json_count({json_cnt})")

    if len(dflags) != len(set(dflags)):
        issues.append("duplicate_D_flags_in_cmd")
    if expected_flags is not None and set(dflags) != set(expected_flags):
        issues.append("cmd_D_flags_mismatch")

    if len(prove_names) != len(set(prove_names)):
        issues.append("cmd_duplicate_--prove")

    if method == "guided_kernel_checked":
        if pos_args != ["injected.spthy"]:
            issues.append(f"cmd_invalid_guided_spthy({pos_args[:3]})")
        if sot_cnt != 0:
            issues.append("cmd_unexpected_stop_on_trace_for_guided_kernel_checked")
        if prove_names:
            issues.append("cmd_unexpected_--prove_for_guided_kernel_checked")
    else:
        if len(pos_args) != 1 or pos_args[0] not in ("../../oid4vci_multi.spthy", "oid4vci_multi.spthy"):
            issues.append(f"cmd_invalid_model_spthy({pos_args[:3]})")
        if method in ("auto_seqdfs", "auto_seqdfs_batch"):
            if sot_cnt != 1:
                issues.append(f"cmd_invalid_--stop-on-trace_count({sot_cnt})")
        else:
            if sot_cnt != 0:
                issues.append(f"cmd_unexpected_stop_on_trace_for_{method}")
        if is_run:
            if prove_names != [run_lemma]:
                issues.append(f"cmd_run_--prove_mismatch({prove_names[:3]})")
        else:
            if not prove_names:
                issues.append("cmd_missing_batch_--prove")
        if exact_proves is not None:
            if set(prove_names) != set(exact_proves):
                issues.append(
                    f"cmd_--prove_parity_mismatch(cmd={len(set(prove_names))},exp={len(set(exact_proves))})"
                )
        if required_proves:
            prove_set = set(prove_names)
            for lem in required_proves:
                if lem not in prove_set:
                    issues.append(f"cmd_missing_--prove={lem}")

    return issues, pos_args, prove_names


def check_stderr_clean(stderr_txt, allow_gnu_time=True):
    """Return (is_clean, reason_or_ok) strictly auditing Tamarin stderr.log contents."""
    in_tactic = False
    saw_maude = False
    allowed_res = ALLOWED_STDERR_LINE_RES if allow_gnu_time else ALLOWED_TAMARIN_STDERR_LINE_RES
    for lineno, raw in enumerate(stderr_txt.splitlines(), 1):
        s = raw.rstrip("\r\n")
        for bad in STDERR_FATAL_SUBSTRINGS:
            if bad in s:
                return False, f"L{lineno}: contains {bad!r}"
        if not allow_gnu_time and "\tCommand being timed:" in s:
            return False, f"L{lineno}: unexpected GNU time telemetry in non-timed stderr"
        if s == ">>>>>>>>>>>>>>>>>>>>>>>> START INPUT":
            if in_tactic:
                return False, f"L{lineno}: nested tactic debug block start"
            in_tactic = True
            continue
        if s == ">>>>>>>>>>>>>>>>>>>>>>>> END Tactic call":
            if not in_tactic:
                return False, f"L{lineno}: unexpected tactic debug block end"
            in_tactic = False
            continue
        if in_tactic:
            for tpref in GNU_TIME_TELEMETRY_PREFIXES:
                if tpref in s:
                    return False, f"L{lineno}: spoofed time telemetry inside tactic block ({tpref.strip()!r})"
            continue
        if not s.strip():
            continue
        if MAUDE_BANNER_LINE_RE.match(s):
            saw_maude = True
            continue
        if not any(rx.match(s) for rx in allowed_res):
            return False, f"L{lineno}: unexpected line {s[:120]!r}"
    if in_tactic:
        return False, "unclosed tactic debug block at EOF"
    if not saw_maude:
        return False, "missing maude tool banner (empty or truncated stderr)"
    return True, "ok"


def parse_result_spthy_compiled(res_txt):
    """Extract compiled rules, restrictions, (lemma, quant) pairs, and anchored footer provenance from result.spthy."""
    nc = strip_comments(res_txt)
    rules = re.findall(r"^\s*rule\s+(?:\(modulo E\)\s+)?([A-Za-z0-9_]+)\s*(?:\[[^\]]*\])?:", nc, re.M)
    restrictions = re.findall(r"^\s*restriction\s+([A-Za-z0-9_]+)\s*:", nc, re.M)
    lemmas = [
        (m.group(1), m.group(2) or "all-traces")
        for m in re.finditer(
            r"^\s*lemma\s+([A-Za-z0-9_]+)\s*(?:\[[^\]]*\])?\s*:\s*(exists-trace|all-traces)?\s*\"",
            nc,
            re.M,
        )
    ]
    footer_rx = re.compile(
        r"/\* All wellformedness checks were successful\. \*/\s*\n\s*"
        r"/\*\s*\nGenerated from:\s*\nTamarin version 1\.12\.0\s*\nMaude version 3\.4\b(?:(?!\*/).)*?\*/\s*\n\s*end\s*$",
        re.S,
    )
    footer_ok = bool(footer_rx.search(res_txt))
    missing = []
    if not footer_ok:
        if "/* All wellformedness checks were successful. */" not in res_txt:
            missing.append("wf_banner")
        if "Tamarin version 1.12.0" not in res_txt:
            missing.append("tamarin_1.12.0")
        if "Maude version 3.4" not in res_txt:
            missing.append("maude_3.4")
        if not missing:
            missing.append("malformed_footer_block")
    return {
        "rules": rules,
        "restrictions": restrictions,
        "lemmas": lemmas,
        "footer_ok": footer_ok,
        "missing_footer": missing,
    }


def _extract_after_header_colon(raw_block, start_prev_bc):
    pos = 0
    n = len(raw_block)
    bc = int(start_prev_bc)
    bdepth = 0
    while pos < n:
        if bc > 0:
            if raw_block.startswith("/*", pos):
                bc += 1
                pos += 2
            elif raw_block.startswith("*/", pos):
                bc -= 1
                pos += 2
            else:
                pos += 1
        elif raw_block.startswith("/*", pos):
            bc = 1
            pos += 2
        elif raw_block.startswith("*/", pos):
            return None
        elif raw_block.startswith("//", pos):
            nl = raw_block.find("\n", pos + 2)
            if nl == -1:
                return None
            pos = nl + 1
        elif raw_block[pos] == "[":
            bdepth += 1
            pos += 1
        elif raw_block[pos] == "]":
            bdepth = max(0, bdepth - 1)
            pos += 1
        elif raw_block[pos] == ":" and bdepth == 0:
            return raw_block[pos + 1:]
        else:
            pos += 1
    return None


def index_result_lemma_blocks(res_txt):
    """
    Scan `res_txt` once with full nested-comment/string state tracking and return {lemma_name: block_or_None}.
    Any lemma occurring != 1 time uncommented, any unterminated lemma, or any file with unclosed
    comments/strings or stray `*/` maps to None (or empty dict).
    """
    lines = res_txt.splitlines(keepends=True)
    any_lem_re = re.compile(r"^\s*lemma\s+([A-Za-z0-9_]+)(?:\s|\[|:|$)")
    term_re = re.compile(r"^\s*(?:lemma(?:\s|$)|restriction(?:\s|$)|rule(?:\s|$)|tactic:|end\s*$)")

    bc_depth = 0
    in_str = False
    by_name = defaultdict(list)
    cur_rec = None

    for idx, ln in enumerate(lines):
        prev_bc, prev_str = bc_depth, in_str
        code_ln, bc_depth, in_str, stray = _strip_line_for_decls(ln, bc_depth, in_str)
        if stray:
            return {}
        if not prev_str:
            if cur_rec is not None and term_re.match(code_ln):
                cur_rec[2] = idx
                cur_rec = None
            m_lem = any_lem_re.match(code_ln)
            if m_lem:
                rec = [idx, prev_bc, None]
                by_name[m_lem.group(1)].append(rec)
                cur_rec = rec

    if bc_depth != 0 or in_str:
        return {}

    out = {}
    for lname, recs in by_name.items():
        if len(recs) != 1:
            out[lname] = None
            continue
        start_i, start_prev_bc, end_i = recs[0]
        if end_i is None:
            out[lname] = None
            continue
        out[lname] = _extract_after_header_colon("".join(lines[start_i:end_i]), start_prev_bc)
    return out


def extract_result_lemma_block(res_txt, lemma):
    """
    Scan `res_txt` with full nested-comment/string state tracking to extract the unique uncommented
    top-level `lemma <lemma>` block (body after the declaration colon) up to the next
    uncommented top-level `lemma`/`restriction`/`rule`/`tactic:`/`end` declaration.

    Returns None if uncommented match count != 1, if comment/string state is unclosed at EOF,
    if stray `*/` appears, or if no top-level terminator follows the lemma.
    """
    return index_result_lemma_blocks(res_txt).get(lemma)


def extract_result_proof_body(blk):
    """Extract the Tamarin proof body following the formula string, stripping ONLY leading/trailing comments safely."""
    if blk is None:
        return ""
    # Advance past the opening/closing formula string "..." with nested block-comment tracking
    in_str = False
    bc = 0
    i = 0
    n = len(blk)
    after_formula = None
    while i < n:
        if bc > 0:
            if blk.startswith("/*", i):
                bc += 1
                i += 2
            elif blk.startswith("*/", i):
                bc -= 1
                i += 2
            else:
                i += 1
        elif in_str:
            if blk[i] == '"':
                after_formula = i + 1
                break
            i += 1
        else:
            if blk.startswith("/*", i):
                bc = 1
                i += 2
            elif blk.startswith("*/", i):
                return ""
            elif blk.startswith("//", i):
                nl = blk.find("\n", i + 2)
                if nl == -1:
                    return ""
                i = nl + 1
            elif blk[i] == '"':
                in_str = True
                i += 1
            else:
                i += 1
    if after_formula is None:
        return ""

    # Forward-tokenize `tail` into deterministic segments so trailing comment stripping
    # can NEVER backtrack across uncommented code (e.g., `/* a */ SOLVED /* b */`).
    tail = blk[after_formula:]
    segs = []
    p = 0
    m = len(tail)
    while p < m:
        if tail[p].isspace():
            q = p + 1
            while q < m and tail[q].isspace():
                q += 1
            segs.append(("ws", p, q))
            p = q
        elif tail.startswith("/*", p):
            start_c = p
            cdepth = 1
            p += 2
            while p < m and cdepth > 0:
                if tail.startswith("/*", p):
                    cdepth += 1
                    p += 2
                elif tail.startswith("*/", p):
                    cdepth -= 1
                    p += 2
                else:
                    p += 1
            if cdepth != 0:
                return ""
            segs.append(("bc", start_c, p))
        elif tail.startswith("*/", p):
            return ""
        elif tail.startswith("//", p):
            nl = tail.find("\n", p + 2)
            end_lc = m if nl == -1 else nl + 1
            segs.append(("lc", p, end_lc))
            p = end_lc
        elif tail[p] == '"':
            start_s = p
            p += 1
            while p < m and tail[p] != '"':
                p += 1
            if p >= m:
                return ""
            p += 1
            segs.append(("code", start_s, p))
        else:
            start_t = p
            p += 1
            while (
                p < m
                and not tail[p].isspace()
                and not tail.startswith("/*", p)
                and not tail.startswith("*/", p)
                and not tail.startswith("//", p)
                and tail[p] != '"'
            ):
                p += 1
            segs.append(("code", start_t, p))

    # Strip leading whitespace & comments (such as Tamarin's `/* guarded formula ... */`)
    lo = 0
    while lo < len(segs) and segs[lo][0] in ("ws", "bc", "lc"):
        lo += 1
    # Strip trailing whitespace & balanced block comments ONLY (preserving `// trace found` on code lines)
    hi = len(segs)
    while hi > lo and segs[hi - 1][0] in ("ws", "bc"):
        hi -= 1
    if lo >= hi:
        return ""
    return tail[segs[lo][1]:segs[hi - 1][2]].strip()


def _strip_line_comments_and_keep_lc(line, bc_depth, in_str=False):
    """Return (code_only, code_with_line_comment, new_bc_depth, new_in_str, stray_close)."""
    bc = int(bc_depth)
    out_nc = []
    out_lc = []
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
                    out_nc.append(" ")
                    out_lc.append(" ")
                i += 2
            else:
                i += 1
        elif in_str:
            out_nc.append(line[i])
            out_lc.append(line[i])
            if line[i] == '"':
                in_str = False
            i += 1
        else:
            if line.startswith("/*", i):
                bc = 1
                out_nc.append(" ")
                out_lc.append(" ")
                i += 2
            elif line.startswith("*/", i):
                stray_close = True
                i += 2
            elif line.startswith("//", i):
                out_lc.append(line[i:])
                break
            else:
                if line[i] == '"':
                    in_str = True
                out_nc.append(line[i])
                out_lc.append(line[i])
                i += 1
    return "".join(out_nc), "".join(out_lc), bc, in_str, stray_close


def _validate_proof_tree_lines(
    pbody_nc,
    allow_solved=False,
    allow_sorry=False,
    allow_contradiction=True,
    allow_induction=True,
    raw_pbody=None,
    require_solved_trace=False,
):
    """Strictly validate Tamarin proof-tree structure (solve/case/next/qed/by/SOLVED/sorry)."""
    if not allow_solved and re.search(r"\bSOLVED\b", pbody_nc):
        return False, "SPURIOUS_SOLVED"
    if re.search(r"\b(?:INVALIDATED|UNFINISHABLE)\b", pbody_nc):
        return False, "INVALIDATED_OR_UNFINISHABLE"
    if raw_pbody is not None:
        plines = []
        bc = 0
        in_str = False
        for raw_ln in raw_pbody.splitlines():
            code_nc, code_lc, bc, in_str, stray = _strip_line_comments_and_keep_lc(raw_ln, bc, in_str)
            if stray:
                return False, "STRAY_COMMENT_CLOSE"
            s_nc = code_nc.strip()
            if s_nc:
                plines.append((s_nc, code_lc, bc, in_str))
        if bc != 0 or in_str:
            return False, "UNCLOSED_COMMENT_OR_STRING"
    else:
        plines = [(ln.strip(), None, 0, False) for ln in pbody_nc.splitlines() if ln.strip()]
    if not plines:
        return False, "EMPTY_PROOF"
    first, last = plines[0][0], plines[-1][0]
    valid_start = (
        first == "simplify"
        or first.startswith("solve(")
        or (allow_induction and first == "induction")
        or first.startswith("by ")
        or (allow_solved and first == "SOLVED")
        or (allow_sorry and first == "sorry")
    )
    if not valid_start:
        return False, f"INVALID_PROOF_START({first[:30]})"
    valid_end = (
        last == "qed"
        or last.startswith("by ")
        or last.endswith(")")
        or (allow_solved and last == "SOLVED")
        or (allow_sorry and last == "sorry")
    )
    if not valid_end:
        return False, f"INVALID_PROOF_END({last[:30]})"

    stack = []
    paren = 0
    paren_is_by_solve = False
    paren_has_arg = False
    top_closed = False
    saw_solved_trace_leaf = False

    def _apply_by_close():
        nonlocal top_closed
        if stack:
            stack[-1]["case_closed"] = True
        else:
            top_closed = True

    for ln, ln_lc, ln_bc, ln_in_str in plines:
        if paren > 0:
            paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ln, paren, 0, paren_has_arg)
            if paren < 0:
                return False, "UNBALANCED_SOLVE_PARENS"
            if trail:
                return False, f"TRAILING_TOKENS_AFTER_SOLVE({trail[:30]})"
            if paren == 0:
                if not paren_has_arg:
                    return False, "EMPTY_SOLVE_ARG"
                if paren_is_by_solve:
                    paren_is_by_solve = False
                    _apply_by_close()
            continue

        if top_closed:
            return False, f"TRAILING_STEPS_AFTER_COMPLETE_PROOF({ln[:30]})"

        if ln == "simplify":
            if stack and (not stack[-1]["in_case"] or stack[-1]["case_closed"]):
                return False, "MISPLACED_SIMPLIFY"
            continue

        if ln.startswith("solve(") or (allow_induction and ln == "induction"):
            if stack:
                if not stack[-1]["in_case"]:
                    return False, (
                        "MISSING_CASE_AFTER_NEXT"
                        if stack[-1]["after_next"]
                        else "MISSING_CASE_BEFORE_SOLVE"
                    )
                if stack[-1]["case_closed"]:
                    return False, "EXTRA_STEP_IN_CLOSED_CASE"
                stack[-1]["case_closed"] = True
            stack.append({
                "in_case": False,
                "case_closed": False,
                "after_next": False,
                "seen_case": False,
            })
            if ln.startswith("solve("):
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ln, 0, ln.index("("), False)
                if paren < 0:
                    return False, "UNBALANCED_SOLVE_PARENS"
                if trail:
                    return False, f"TRAILING_TOKENS_AFTER_SOLVE({trail[:30]})"
                if paren == 0 and not paren_has_arg:
                    return False, "EMPTY_SOLVE_ARG"
            continue

        if re.fullmatch(r"case\s+[A-Za-z0-9_]+", ln):
            if not stack:
                return False, "UNBALANCED_PROOF_DEPTH(case_at_depth_0)"
            if stack[-1]["in_case"] and not stack[-1]["case_closed"]:
                return False, "UNCLOSED_CASE_BRANCH"
            if stack[-1]["seen_case"] and not stack[-1]["after_next"]:
                return False, "MISSING_NEXT_BEFORE_CASE"
            stack[-1]["in_case"] = True
            stack[-1]["case_closed"] = False
            stack[-1]["after_next"] = False
            stack[-1]["seen_case"] = True
            continue

        if ln == "next":
            if not stack:
                return False, "UNBALANCED_PROOF_DEPTH(next_at_depth_0)"
            if not stack[-1]["in_case"]:
                return False, "UNEXPECTED_NEXT"
            if not stack[-1]["case_closed"]:
                return False, "UNCLOSED_CASE_BRANCH"
            stack[-1]["in_case"] = False
            stack[-1]["after_next"] = True
            continue

        if ln == "qed":
            if not stack:
                return False, "UNBALANCED_PROOF_DEPTH(negative)"
            top = stack.pop()
            if not top["seen_case"]:
                return False, "EMPTY_SOLVE_BLOCK"
            if top["after_next"]:
                return False, "DANGLING_NEXT_BEFORE_QED"
            if top["in_case"] and not top["case_closed"]:
                return False, "UNCLOSED_CASE_BRANCH"
            if not stack:
                top_closed = True
            continue

        is_by_solve = ln.startswith("by solve(")
        is_valid_leaf = (
            ln == "by simplify"
            or is_by_solve
            or (allow_contradiction and ln == "by contradiction")
            or (allow_solved and ln == "SOLVED")
            or (allow_sorry and ln in ("sorry", "by sorry"))
        )
        if is_valid_leaf:
            if stack:
                if not stack[-1]["in_case"]:
                    return False, (
                        "MISSING_CASE_AFTER_NEXT"
                        if stack[-1]["after_next"]
                        else "MISSING_CASE_BEFORE_BY"
                    )
                if stack[-1]["case_closed"]:
                    return False, "EXTRA_STEP_IN_CLOSED_CASE"
            if is_by_solve:
                paren, trail, paren_has_arg = _advance_solve_parens_with_arg(ln, 0, ln.index("("), False)
                if paren < 0:
                    return False, "UNBALANCED_SOLVE_PARENS"
                if trail:
                    return False, f"TRAILING_TOKENS_AFTER_SOLVE({trail[:30]})"
                if paren > 0:
                    paren_is_by_solve = True
                else:
                    if not paren_has_arg:
                        return False, "EMPTY_SOLVE_ARG"
                    _apply_by_close()
            else:
                if ln == "SOLVED":
                    if raw_pbody is None:
                        saw_solved_trace_leaf = True
                    elif (
                        not ln_in_str
                        and ln_bc == 0
                        and ln_lc is not None
                        and re.match(r"^\s*SOLVED // trace found\s*$", ln_lc)
                    ):
                        saw_solved_trace_leaf = True
                _apply_by_close()
            continue

        return False, f"INVALID_PROOF_STEP({ln[:40]})"

    if paren != 0:
        return False, "UNBALANCED_SOLVE_PARENS"
    if stack:
        return False, f"UNBALANCED_PROOF_DEPTH(unclosed={len(stack)})"
    if not top_closed:
        return False, "INCOMPLETE_PROOF_NO_TERMINAL_STEP"
    if require_solved_trace and not saw_solved_trace_leaf:
        return False, "MISSING_SOLVED"
    return True, "ok"


def check_complete_proof_block(blk):
    """Verify a complete universal/NEG proof block in result.spthy is non-empty, closed, sorry-free, and SOLVED-free."""
    if blk is None:
        return False, "LEMMA_NOT_FOUND"
    if "unannotated" in blk:
        return False, "UNANNOTATED"
    if re.search(r"\bsorry\b", blk):
        return False, "HAS_SORRY"
    if re.search(r"\b(?:INVALIDATED|UNFINISHABLE)\b", blk):
        return False, "INVALIDATED_OR_UNFINISHABLE"
    if "SOLVED // trace found" in blk:
        return False, "SPURIOUS_SOLVED"
    pbody = extract_result_proof_body(blk)
    if not pbody:
        return False, "EMPTY_PROOF"
    pbody_nc = strip_comments(pbody)
    return _validate_proof_tree_lines(
        pbody_nc,
        allow_solved=False,
        allow_sorry=False,
        allow_contradiction=True,
        allow_induction=True,
    )


def check_trace_proof_block(blk, lemma):
    """Verify an F/POS trace proof block in result.spthy is well-formed, free of INVALIDATED/UNFINISHABLE, and has SOLVED."""
    if blk is None:
        return False, "LEMMA_NOT_FOUND"
    if "unannotated" in blk:
        return False, "UNANNOTATED"
    if re.search(r"\b(?:INVALIDATED|UNFINISHABLE)\b", blk):
        return False, "INVALIDATED_OR_UNFINISHABLE"
    pbody = extract_result_proof_body(blk)
    if not pbody:
        return False, "EMPTY_PROOF"
    pbody_nc = strip_comments(pbody)
    raw_lines = pbody.splitlines(keepends=True)
    try:
        consumed, next_i = _consume_proof_block(raw_lines, 0, lemma, initial_bc=0)
    except ValueError as exc:
        return False, f"MALFORMED_TRACE_PROOF({exc})"
    if not consumed:
        return False, "MALFORMED_TRACE_PROOF(empty)"
    if strip_comments("".join(raw_lines[next_i:])).strip():
        return False, "TRAILING_TOKENS_AFTER_TRACE_PROOF"
    # Keep `sorry`/`by sorry` permitted on unselected sibling branches in F/POS result.spthy
    ok_tree, tree_reason = _validate_proof_tree_lines(
        pbody_nc,
        allow_solved=True,
        allow_sorry=True,
        allow_contradiction=True,
        allow_induction=True,
        raw_pbody=pbody,
        require_solved_trace=True,
    )
    if not ok_tree:
        return False, tree_reason
    if not has_uncommented_solved_trace(pbody):
        return False, "MISSING_SOLVED"
    return True, "ok"


def check_guided_injected_proof(proof_txt):
    """Validate an extracted guided injected.spthy proof block (strict case inside solve, no sorry/contradiction/induction)."""
    if re.search(r"\b(?:INVALIDATED|UNFINISHABLE)\b", proof_txt):
        return False, "INVALIDATED_OR_UNFINISHABLE"
    pbody_nc = strip_comments(proof_txt)
    return _validate_proof_tree_lines(
        pbody_nc,
        allow_solved=True,
        allow_sorry=False,
        allow_contradiction=False,
        allow_induction=False,
        raw_pbody=proof_txt,
        require_solved_trace=True,
    )


def validate_trace_json(json_path):
    """Return (is_valid_nonempty, parsed_data_or_none, protocol_rule_counter)."""
    if not (os.path.exists(json_path) and os.path.getsize(json_path) > 0):
        return False, None, Counter()
    try:
        with open(json_path, encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        return False, None, Counter()
    if not isinstance(data, dict):
        return False, None, Counter()
    graphs = data.get("graphs", [])
    if not isinstance(graphs, list) or not any(g.get("jgNodes") for g in graphs if isinstance(g, dict)):
        return False, data, Counter()
    rule_counts = Counter()
    for g in graphs:
        if not isinstance(g, dict):
            continue
        nodes = g.get("jgNodes", [])
        if not isinstance(nodes, list):
            return False, data, Counter()
        for nd in nodes:
            if isinstance(nd, dict) and nd.get("jgnType") == "isProtocolRule":
                lbl = nd.get("jgnLabel", "")
                if not isinstance(lbl, str):
                    return False, data, Counter()
                rule_counts[lbl] += 1
    return True, data, rule_counts


def _dot_id_norm(val):
    """Normalize a DOT ID value (unwrapping outer HTML `<...>` delimiters for keyword/enum matching)."""
    if len(val) >= 2 and val[0] == "<" and val[-1] == ">":
        return val[1:-1].strip()
    return val


def _parse_dot_quoted_string(text, i, n):
    """Parse one DOT double-quoted string starting at `text[i] == '"'`, stripping `\\\\r?\\n` continuations."""
    buf = []
    j = i + 1
    while j < n:
        ch = text[j]
        if ch == "\\" and j + 1 < n:
            nxt = text[j + 1]
            if nxt == "\n":
                j += 2
                continue
            if nxt == "\r" and j + 2 < n and text[j + 2] == "\n":
                j += 3
                continue
            buf.append(text[j:j + 2])
            j += 2
            continue
        if ch == '"':
            return "".join(buf), j + 1
        buf.append(ch)
        j += 1
    return None, i


_DOT_KEYWORDS = frozenset({"strict", "graph", "digraph", "node", "edge", "subgraph"})
_DOT_BARE_ID_RE = re.compile(r"^(?:[A-Za-z_][A-Za-z0-9_]*|-?(?:\.[0-9]+|[0-9]+(?:\.[0-9]*)?))$")


def _parse_dot_attr_list(attr_text):
    """Parse (key, val, is_html, is_quoted) tuples from a DOT `[...]` attribute block (comments already stripped)."""
    attrs = []
    i = 0
    n = len(attr_text)
    _BARE_STOP = set('=,;[]"{}<>+')
    while i < n:
        while i < n and (attr_text[i].isspace() or attr_text[i] in ",;"):
            i += 1
        if i >= n:
            break
        # Parse key (quoted string with optional '+' concat, HTML <...>, or strict bare DOT ID)
        if attr_text[i] == '"':
            kparts = []
            while True:
                kpart, next_i = _parse_dot_quoted_string(attr_text, i, n)
                if kpart is None:
                    return None
                kparts.append(kpart)
                i = next_i
                k = i
                while k < n and attr_text[k].isspace():
                    k += 1
                if k < n and attr_text[k] == "+":
                    k += 1
                    while k < n and attr_text[k].isspace():
                        k += 1
                    if k < n and attr_text[k] == '"':
                        i = k
                        continue
                    return None
                break
            key = "".join(kparts)
        elif attr_text[i] == "<":
            adepth = 1
            j = i + 1
            while j < n and adepth > 0:
                if attr_text[j] == "<":
                    adepth += 1
                elif attr_text[j] == ">":
                    adepth -= 1
                j += 1
            if adepth != 0:
                return None
            key = attr_text[i:j]
            i = j
        else:
            j = i
            while j < n and not attr_text[j].isspace() and attr_text[j] not in _BARE_STOP:
                j += 1
            if j == i:
                return None
            key = attr_text[i:j]
            if not _DOT_BARE_ID_RE.fullmatch(key) or key.lower() in _DOT_KEYWORDS:
                return None
            i = j
        while i < n and attr_text[i].isspace():
            i += 1
        if i >= n or attr_text[i] != "=":
            return None
        i += 1
        while i < n and attr_text[i].isspace():
            i += 1
        if i >= n:
            return None
        # Parse value (quoted string with optional '+' concat, HTML <...>, or strict bare DOT ID)
        if attr_text[i] == '"':
            parts = []
            while True:
                part, next_i = _parse_dot_quoted_string(attr_text, i, n)
                if part is None:
                    return None
                parts.append(part)
                i = next_i
                k = i
                while k < n and attr_text[k].isspace():
                    k += 1
                if k < n and attr_text[k] == "+":
                    k += 1
                    while k < n and attr_text[k].isspace():
                        k += 1
                    if k < n and attr_text[k] == '"':
                        i = k
                        continue
                    return None
                break
            val = "".join(parts)
            is_html = False
            is_quoted = True
        elif attr_text[i] == "<":
            adepth = 1
            j = i + 1
            while j < n and adepth > 0:
                if attr_text[j] == "<":
                    adepth += 1
                elif attr_text[j] == ">":
                    adepth -= 1
                j += 1
            if adepth != 0:
                return None
            val = attr_text[i:j]
            i = j
            is_html = True
            is_quoted = False
        else:
            j = i
            while j < n and not attr_text[j].isspace() and attr_text[j] not in _BARE_STOP:
                j += 1
            if j == i:
                return None
            if j < n and not (attr_text[j].isspace() or attr_text[j] in ",;"):
                return None
            val = attr_text[i:j]
            if not _DOT_BARE_ID_RE.fullmatch(val) or val.lower() in _DOT_KEYWORDS:
                return None
            i = j
            is_html = False
            is_quoted = False
        attrs.append((key, val, is_html, is_quoted))
    return attrs


def _tokenize_dot(s):
    """Tokenize ASCII-only Graphviz digraph text, stripping comments and rejecting `--` and unterminated constructs."""
    tokens = []
    i = 0
    n = len(s)
    at_line_start = True
    while i < n:
        ch = s[i]
        if ch in " \t\r\n":
            if ch == "\n":
                at_line_start = True
            i += 1
            continue
        if s.startswith("//", i) or (at_line_start and ch == "#"):
            nl = s.find("\n", i + (2 if s.startswith("//", i) else 1))
            if nl == -1:
                break
            at_line_start = True
            i = nl + 1
            continue
        if s.startswith("/*", i):
            end_c = s.find("*/", i + 2)
            if end_c == -1:
                return None, "unterminated_comment"
            at_line_start = False
            i = end_c + 2
            continue
        if s.startswith("*/", i):
            return None, "stray_comment_close"

        at_line_start = False
        if s.startswith("--", i):
            return None, "undirected_edge_in_digraph"
        if s.startswith("->", i):
            tokens.append(("ARROW", "->"))
            i += 2
            continue
        if ch == "{":
            tokens.append(("LBRACE", "{"))
            i += 1
            continue
        if ch == "}":
            tokens.append(("RBRACE", "}"))
            i += 1
            continue
        if ch == ";":
            tokens.append(("SEMI", ";"))
            i += 1
            continue
        if ch == ",":
            tokens.append(("COMMA", ","))
            i += 1
            continue
        if ch == "=":
            tokens.append(("EQ", "="))
            i += 1
            continue
        if ch == ":":
            tokens.append(("COLON", ":"))
            i += 1
            continue
        if ch == "+":
            tokens.append(("PLUS", "+"))
            i += 1
            continue
        if ch == "]":
            return None, "negative_bracket_depth"
        if ch == '"':
            val, next_i = _parse_dot_quoted_string(s, i, n)
            if val is None:
                return None, "unterminated_string"
            tokens.append(("QUOTED", val))
            i = next_i
            continue
        if ch == "<":
            start_h = i
            adepth = 1
            i += 1
            while i < n and adepth > 0:
                if s[i] == "<":
                    adepth += 1
                elif s[i] == ">":
                    adepth -= 1
                i += 1
            if adepth != 0:
                return None, "unterminated_html_string"
            tokens.append(("HTML", s[start_h:i]))
            continue
        if ch == "[":
            cur_attr = []
            i += 1
            in_q = False
            blk_line_start = False
            closed_blk = False
            while i < n:
                c = s[i]
                if in_q:
                    if c == "\\" and i + 1 < n:
                        nxt = s[i + 1]
                        if nxt == "\n":
                            i += 2
                            continue
                        if nxt == "\r" and i + 2 < n and s[i + 2] == "\n":
                            i += 3
                            continue
                        cur_attr.append(s[i:i + 2])
                        i += 2
                        continue
                    cur_attr.append(c)
                    if c == '"':
                        in_q = False
                    i += 1
                else:
                    if s.startswith("//", i) or (blk_line_start and c == "#"):
                        nl = s.find("\n", i + (2 if s.startswith("//", i) else 1))
                        if nl == -1:
                            i = n
                            break
                        cur_attr.append("\n")
                        blk_line_start = True
                        i = nl + 1
                    elif s.startswith("/*", i):
                        end_c = s.find("*/", i + 2)
                        if end_c == -1:
                            return None, "unterminated_comment"
                        cur_attr.append(" ")
                        blk_line_start = False
                        i = end_c + 2
                    elif s.startswith("*/", i):
                        return None, "stray_comment_close"
                    elif s.startswith("--", i):
                        return None, "undirected_edge_in_digraph"
                    elif c == '"':
                        in_q = True
                        blk_line_start = False
                        cur_attr.append(c)
                        i += 1
                    elif c == "<":
                        start_h = i
                        adepth = 1
                        i += 1
                        while i < n and adepth > 0:
                            if s[i] == "<":
                                adepth += 1
                            elif s[i] == ">":
                                adepth -= 1
                            i += 1
                        if adepth != 0:
                            return None, "unterminated_html_string"
                        cur_attr.append(s[start_h:i])
                        blk_line_start = False
                    elif c == "[":
                        return None, "nested_bracket_in_attr_list"
                    elif c == "]":
                        i += 1
                        closed_blk = True
                        break
                    else:
                        cur_attr.append(c)
                        if c == "\n":
                            blk_line_start = True
                        elif c not in (" ", "\t", "\r"):
                            blk_line_start = False
                        i += 1
            if in_q:
                return None, "unterminated_string"
            if not closed_blk:
                return None, "unbalanced_brackets(depth=1)"
            tokens.append(("ATTR_BLOCK", "".join(cur_attr)))
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (s[j].isalnum() or s[j] == "_"):
                j += 1
            tokens.append(("IDENT", s[i:j]))
            i = j
            continue
        if (
            ch.isdigit()
            or (ch == "." and i + 1 < n and s[i + 1].isdigit())
            or (
                ch == "-"
                and i + 1 < n
                and (s[i + 1].isdigit() or (s[i + 1] == "." and i + 2 < n and s[i + 2].isdigit()))
            )
        ):
            j = i + 1 if ch == "-" else i
            if s[j] == ".":
                j += 1
                while j < n and s[j].isdigit():
                    j += 1
            else:
                while j < n and s[j].isdigit():
                    j += 1
                if j < n and s[j] == ".":
                    j += 1
                    while j < n and s[j].isdigit():
                        j += 1
            if j < n and (s[j].isalpha() or s[j] == "_" or s[j] == "."):
                return None, "invalid_numeral_token"
            tokens.append(("NUM", s[i:j]))
            i = j
            continue
        return None, f"invalid_dot_token({ch!r})"
    return tokens, "ok"


def validate_trace_dot(dot_path):
    """Validate Graphviz digraph syntax and extract protocol-rule counts strictly coupled per `shape=record` node."""
    if not (os.path.exists(dot_path) and os.path.getsize(dot_path) > 0):
        return False, "missing_or_empty", Counter()
    try:
        with open(dot_path, encoding="utf-8") as f:
            txt = f.read()
    except Exception as exc:
        return False, f"read_error:{exc}", Counter()

    if not txt.isascii():
        return False, "non_ascii_in_dot", Counter()
    if any((ord(ch) < 32 and ch not in "\t\n\r") or ord(ch) == 127 for ch in txt):
        return False, "control_char_in_dot", Counter()

    s = txt.strip()
    if not s:
        return False, "empty", Counter()

    tokens, tok_reason = _tokenize_dot(s)
    if tokens is None:
        return False, tok_reason, Counter()

    # Collapse DOT quoted-string concatenations `"a" + "b"` (outside `[...]`); reject invalid `+`.
    merged = []
    idx = 0
    raw_len = len(tokens)
    while idx < raw_len:
        kind, val = tokens[idx]
        if kind == "PLUS":
            return False, "invalid_string_concat", Counter()
        if kind == "QUOTED":
            parts = [val]
            idx += 1
            while idx < raw_len and tokens[idx][0] == "PLUS":
                if idx + 1 >= raw_len or tokens[idx + 1][0] != "QUOTED":
                    return False, "invalid_string_concat", Counter()
                parts.append(tokens[idx + 1][1])
                idx += 2
            merged.append(("QUOTED", "".join(parts)))
        else:
            merged.append((kind, val))
            idx += 1

    def _is_dot_id(tok):
        k, v = tok
        if k in ("QUOTED", "HTML", "NUM"):
            return True
        return k == "IDENT" and v.lower() not in _DOT_KEYWORDS

    pos = 0
    ntok = len(merged)

    # Parse digraph header: [strict] digraph [ID] '{'
    if pos < ntok and merged[pos][0] == "IDENT" and merged[pos][1].lower() == "strict":
        pos += 1
    if pos >= ntok or merged[pos][0] != "IDENT" or merged[pos][1].lower() != "digraph":
        return False, "invalid_digraph_header", Counter()
    pos += 1
    if pos < ntok and _is_dot_id(merged[pos]):
        pos += 1
    if pos >= ntok or merged[pos][0] != "LBRACE":
        return False, "invalid_digraph_header", Counter()
    pos += 1

    # Non-recursive Graphviz digraph grammar parser (immune to deep-nesting RecursionError)
    attr_groups = []
    frame_stack = ["GRAPH"]

    def _consume_edge_rhs():
        nonlocal pos
        while pos < ntok and merged[pos][0] == "ARROW":
            pos += 1
            if pos >= ntok:
                return False, "invalid_edge_rhs", False
            tk, tv = merged[pos]
            if tk == "LBRACE" or (tk == "IDENT" and tv.lower() == "subgraph"):
                if tk == "IDENT":
                    pos += 1
                    if pos < ntok and _is_dot_id(merged[pos]):
                        pos += 1
                if pos >= ntok or merged[pos][0] != "LBRACE":
                    return False, "expected_lbrace_after_subgraph", False
                pos += 1
                frame_stack.append("EDGE_SUBGRAPH")
                return True, "", True
            if not _is_dot_id(merged[pos]):
                return False, "invalid_edge_rhs", False
            pos += 1
            for _ in range(2):
                if pos < ntok and merged[pos][0] == "COLON":
                    pos += 1
                    if pos >= ntok or not _is_dot_id(merged[pos]):
                        return False, "invalid_port_spec", False
                    pos += 1
                else:
                    break
        blocks = []
        while pos < ntok and merged[pos][0] == "ATTR_BLOCK":
            blocks.append(merged[pos][1])
            pos += 1
        if blocks:
            attr_groups.append({"blocks": blocks, "is_default": False, "is_edge": True})
        return True, "", False

    while frame_stack:
        if pos >= ntok:
            return False, f"unbalanced_braces(depth={len(frame_stack)})", Counter()
        kind, val = merged[pos]
        if kind == "RBRACE":
            pos += 1
            frame = frame_stack.pop()
            if frame == "GRAPH":
                break
            if frame == "SUBGRAPH_START":
                if pos < ntok and merged[pos][0] == "ARROW":
                    ok_e, err_e, _ = _consume_edge_rhs()
                    if not ok_e:
                        return False, err_e, Counter()
                continue
            if frame == "EDGE_SUBGRAPH":
                ok_e, err_e, _ = _consume_edge_rhs()
                if not ok_e:
                    return False, err_e, Counter()
                continue
        if kind == "SEMI":
            pos += 1
            continue
        if kind == "LBRACE" or (kind == "IDENT" and val.lower() == "subgraph"):
            if kind == "IDENT":
                pos += 1
                if pos < ntok and _is_dot_id(merged[pos]):
                    pos += 1
            if pos >= ntok or merged[pos][0] != "LBRACE":
                return False, "expected_lbrace_after_subgraph", Counter()
            pos += 1
            frame_stack.append("SUBGRAPH_START")
            continue
        if kind == "IDENT" and val.lower() in ("graph", "node", "edge"):
            pos += 1
            blocks = []
            while pos < ntok and merged[pos][0] == "ATTR_BLOCK":
                blocks.append(merged[pos][1])
                pos += 1
            if not blocks:
                return False, "expected_attr_list_after_default_keyword", Counter()
            attr_groups.append({"blocks": blocks, "is_default": True, "is_edge": False})
            continue
        if _is_dot_id(merged[pos]):
            first_val = val
            pos += 1
            if pos < ntok and merged[pos][0] == "EQ":
                pos += 1
                if pos >= ntok or not _is_dot_id(merged[pos]):
                    return False, "invalid_graph_attr_assignment", Counter()
                pos += 1
                if _dot_id_norm(first_val).lower() == "shape":
                    return False, "stray_shape_assignment_outside_attributes", Counter()
                continue
            for _ in range(2):
                if pos < ntok and merged[pos][0] == "COLON":
                    pos += 1
                    if pos >= ntok or not _is_dot_id(merged[pos]):
                        return False, "invalid_port_spec", Counter()
                    pos += 1
                else:
                    break
            if pos < ntok and merged[pos][0] == "ARROW":
                ok_e, err_e, _ = _consume_edge_rhs()
                if not ok_e:
                    return False, err_e, Counter()
                continue
            if pos < ntok and merged[pos][0] == "ATTR_BLOCK":
                blocks = []
                while pos < ntok and merged[pos][0] == "ATTR_BLOCK":
                    blocks.append(merged[pos][1])
                    pos += 1
                attr_groups.append({
                    "blocks": blocks,
                    "is_default": False,
                    "is_edge": False,
                    "node_id": _dot_id_norm(first_val),
                })
                continue
            continue
        if kind == "ATTR_BLOCK":
            return False, "unexpected_attr_list_without_subject", Counter()
        if kind == "COMMA":
            return False, "unexpected_comma_outside_attr_list", Counter()
        if kind == "ARROW":
            return False, "unexpected_edge_op", Counter()
        if kind == "EQ":
            return False, "unexpected_assignment_op", Counter()
        return False, f"unexpected_dot_token({kind})", Counter()

    if pos != ntok:
        return False, "trailing_tokens_after_closing_brace", Counter()

    rule_rx = re.compile(r"\{<n\d+>\s*#[^\s:]+\s*:\s*([A-Za-z0-9_]+)(?:\[|\}|\\l|\s)")
    rule_counts = Counter()
    total_records = 0
    node_attrs_by_id = defaultdict(list)
    for grp in attr_groups:
        merged_attrs = []
        for blk in grp["blocks"]:
            attrs = _parse_dot_attr_list(blk)
            if attrs is None:
                return False, "malformed_attribute_list", Counter()
            merged_attrs.extend(attrs)
        if grp["is_default"] or grp["is_edge"]:
            all_shapes = [_dot_id_norm(v) for k, v, _, _ in merged_attrs if _dot_id_norm(k).lower() == "shape"]
            rec_shapes = [v for v in all_shapes if v.lower() == "record"]
            if grp["is_default"]:
                if rec_shapes:
                    return False, "default_attr_shape_record", Counter()
            else:
                if rec_shapes:
                    return False, "edge_attr_shape_record", Counter()
            continue
        node_attrs_by_id[grp["node_id"]].extend(merged_attrs)

    for merged_attrs in node_attrs_by_id.values():
        all_shapes = [_dot_id_norm(v) for k, v, _, _ in merged_attrs if _dot_id_norm(k).lower() == "shape"]
        rec_shapes = [v for v in all_shapes if v.lower() == "record"]
        if not rec_shapes:
            continue
        if len(all_shapes) != 1:
            return False, f"duplicate_or_conflicting_shape_in_node({len(all_shapes)})", Counter()
        total_records += 1
        label_entries = [
            (v, is_html, is_quoted)
            for k, v, is_html, is_quoted in merged_attrs
            if _dot_id_norm(k).lower() == "label"
        ]
        if len(label_entries) != 1:
            return False, f"record_node_label_count({len(label_entries)})", Counter()
        lbl_val, lbl_is_html, lbl_is_quoted = label_entries[0]
        if lbl_is_html or not lbl_is_quoted:
            return False, "record_node_non_quoted_label", Counter()
        rule_ms = list(rule_rx.finditer(lbl_val))
        if len(rule_ms) != 1:
            return (
                False,
                f"record_node_label_rule_mismatch(matches={len(rule_ms)})",
                Counter(),
            )
        rule_counts[rule_ms[0].group(1)] += 1

    if total_records == 0 or sum(rule_counts.values()) != total_records:
        return False, "no_protocol_rule_nodes", Counter()
    return True, "ok", rule_counts


def scan_file_hygiene(path, rel_label, allow_maude_banner=False, maude_after_sep=None):
    """Scan a file for leaked host-specific absolute user-home path prefixes (including Maude banners)."""
    hits = []
    in_maude_section = (maude_after_sep is None)
    macos_users_tok = "/Us" + "ers/"
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            for lineno, line in enumerate(f, 1):
                s = line.rstrip("\r\n")
                if maude_after_sep is not None and s == maude_after_sep:
                    in_maude_section = True
                    continue
                is_maude_banner = (
                    allow_maude_banner
                    and in_maude_section
                    and bool(MAUDE_BANNER_LINE_RE.match(s))
                )
                toks_to_check = FORBIDDEN_MAUDE_BANNER_TOKENS if is_maude_banner else FORBIDDEN_HYGIENE_TOKENS
                matched_spans = []
                low = None
                for tok in toks_to_check:
                    case_insensitive = tok.startswith("C:\\") or (is_maude_banner and tok == macos_users_tok)
                    if case_insensitive:
                        if low is None:
                            low = line.lower()
                        if tok.lower() in low:
                            for m in re.finditer(re.escape(tok), line, re.IGNORECASE):
                                matched_spans.append(m.span())
                            hits.append((rel_label, lineno, tok))
                    elif tok in line:
                        start = 0
                        while True:
                            idx = line.find(tok, start)
                            if idx == -1:
                                break
                            matched_spans.append((idx, idx + len(tok)))
                            start = idx + len(tok)
                        hits.append((rel_label, lineno, tok))
                if ":" in line:
                    for m in FORBIDDEN_WINDOWS_HOME_RE.finditer(line):
                        ms, me = m.span()
                        if not any(ms < es and me > ss for ss, es in matched_spans):
                            matched_spans.append((ms, me))
                            hits.append((rel_label, lineno, m.group(0)))
                if "\\/" in line:
                    for m in FORBIDDEN_JSON_UNIX_HOME_RE.finditer(line):
                        ms, me = m.span()
                        if not any(ms < es and me > ss for ss, es in matched_spans):
                            matched_spans.append((ms, me))
                            hits.append((rel_label, lineno, m.group(0)))
    except Exception as exc:
        hits.append((rel_label, 0, f"read_error:{exc}"))
    return hits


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
    ap = argparse.ArgumentParser(description="Hardened integrity audit of the OpenID4VCI 1.1 Tamarin artifact.")
    ap.add_argument("--root", default=DEFAULT_ROOT, help="Repository root directory (default: script directory).")
    args = ap.parse_args()

    root = os.path.abspath(args.root)
    sp_path = os.path.join(root, "oid4vci_multi.spthy")
    spec_path = os.path.join(root, "openid-4-verifiable-credential-issuance-1_1_commit-9115217.md")
    man_path = os.path.join(root, "manifest.txt")
    tc_path = os.path.join(root, "toolchain.txt")
    prof_path = os.path.join(root, "profiles.json")

    failures = []

    for req_lbl, req_p in (
        ("oid4vci_multi.spthy", sp_path),
        ("profiles.json", prof_path),
        ("manifest.txt", man_path),
        ("toolchain.txt", tc_path),
    ):
        if not os.path.exists(req_p):
            failures.append(f"missing required file: {req_lbl}")
    if failures:
        print(f"AUDIT FAILED ({len(failures)} issue(s)): {failures}")
        sys.exit(1)

    with open(sp_path, encoding="utf-8") as f:
        orig_model = f.read()
    try:
        with open(prof_path, encoding="utf-8") as f:
            pdoc = json.load(f)
        if not isinstance(pdoc, dict):
            raise ValueError("profiles.json top-level must be a JSON object")
    except Exception as exc:
        print(f"AUDIT FAILED (1 issue(s)): ['invalid profiles.json: {exc}']")
        sys.exit(1)
    rows, man_headers, man_parse_errors = parse_manifest(man_path)
    if man_parse_errors:
        failures.append(f"manifest parse errors: {len(man_parse_errors)}")

    spec_profiles_dict = pdoc.get("profiles", {})
    if not spec_profiles_dict:
        failures.append("profiles.json contains 0 profiles")

    # Pre-evaluate active compiled rules/restrictions/lemmas per profile from oid4vci_multi.spthy
    compiled_by_prof = {}
    eval_errors = []
    for p, entry in sorted(spec_profiles_dict.items()):
        try:
            compiled_by_prof[p] = evaluate_spthy_for_flags(orig_model, entry["flags"])
        except Exception as exc:
            eval_errors.append((p, str(exc)))
    if eval_errors:
        failures.append(f"#ifdef evaluation errors: {eval_errors[:5]}")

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

    # =========================================================================
    # CHECK 1: Well-formedness logs (0 warnings, 0 Open Chains, compiled parity)
    # =========================================================================
    print("=== 1. PROFILES, WELL-FORMEDNESS & MANIFEST COMPLETENESS ===")
    print(f"Repository root: {root}")
    print(f"Total profiles: {len(profs)} ({len(adv_profs)} adversarial + {len(exec_profs)} EXEC)")
    print(f"Total manifest entries: {len(rows)}")
    if dup_rows:
        print(f"  Duplicate manifest rows: {len(dup_rows)} (sample: {dup_rows[:5]})")
        failures.append(f"duplicate manifest rows: {len(dup_rows)}")

    spec_profs = {p: e["flags"] for p, e in spec_profiles_dict.items()}
    prof_parity = (spec_profs == profs)
    print(f"profiles.json <-> manifest.txt parity: {'MATCH' if prof_parity else 'MISMATCH'} ({len(spec_profs)} profiles)")
    if not prof_parity:
        failures.append("profiles.json does not match manifest.txt profile flags")

    wf_bad = []
    wf_compiled = {}
    all_check_profs = sorted(set(profs) | set(spec_profiles_dict))
    for p in all_check_profs:
        wfp = os.path.join(root, "wellformedness", f"{p}.wellformedness.log")
        if not os.path.exists(wfp):
            wf_bad.append((p, "missing"))
            continue
        with open(wfp, encoding="utf-8") as f:
            t = f.read()
        p_issues = []
        seps = list(re.finditer(r"(?m)^--- STDERR ---\r?$", t))
        if not seps:
            p_issues.append("missing_stderr_section")
            wf_out_part = t
        elif len(seps) > 1:
            p_issues.append(f"multiple_stderr_sections({len(seps)})")
            wf_out_part = t[:seps[0].start()]
        else:
            wf_out_part = t[:seps[0].start()]
            wf_err_part = t[seps[0].end():]
            ok_wf_err, wf_err_reason = check_stderr_clean(wf_err_part, allow_gnu_time=False)
            if not ok_wf_err:
                p_issues.append(f"stderr_issue({wf_err_reason})")
        wf_banner_matches = list(
            re.finditer(
                r"^[ \t]*/\* All wellformedness checks were successful\. \*/[ \t]*\r?$",
                wf_out_part,
                re.M,
            )
        )
        wf_sum_matches = list(
            re.finditer(r"^[ \t]*summary of summaries:[ \t]*\r?$", wf_out_part, re.M)
        )
        if not wf_banner_matches or (
            wf_sum_matches and wf_banner_matches[0].end() >= wf_sum_matches[0].start()
        ):
            p_issues.append("no_success_banner")
        if wf_out_part.count("summary of summaries:") != 1 or len(wf_sum_matches) != 1:
            p_issues.append(f"wf_summary_count({wf_out_part.count('summary of summaries:')})")
        if "WARNING:" in t:
            p_issues.append("has_warning")
        if "[Open Chains]" in t:
            p_issues.append("has_open_chains")
        if "Too many chain constraints" in t:
            p_issues.append("too_many_chain_constraints")
        parsed_wf = parse_wf_lemmas(wf_out_part)
        wf_compiled[p] = parsed_wf
        if p in compiled_by_prof:
            exp_wf = compiled_by_prof[p]["lemmas"]
            if parsed_wf != exp_wf:
                p_issues.append(f"compiled_lemma_mismatch(wf={len(parsed_wf)},src={len(exp_wf)})")
        if p_issues:
            wf_bad.append((p, "+".join(p_issues)))
    print(f"Well-formedness logs: {len(all_check_profs) - len(wf_bad)}/{len(all_check_profs)} clean | bad={wf_bad[:5]}")
    if wf_bad:
        failures.append(f"wellformedness issues: {len(wf_bad)} (sample: {wf_bad[:5]})")

    # =========================================================================
    # CHECK 2: Exact 1-to-1 target-lemma completeness, [reuse], S1, S2, S3
    # =========================================================================
    if "core_properties" in pdoc and pdoc["core_properties"] != CORE_PROPS:
        failures.append("profiles.json core_properties differs from auditor CORE_PROPS")
    if "sanity_lemmas" in pdoc and pdoc["sanity_lemmas"] != SANITY_LEMMAS:
        failures.append("profiles.json sanity_lemmas differs from auditor SANITY_LEMMAS")

    expected_pairs = set()
    for p, entry in spec_profiles_dict.items():
        compiled_names = [l for l, _ in compiled_by_prof.get(p, {}).get("lemmas", [])]
        if entry["kind"] == "exec":
            exec_set = set(entry.get("exec_lemmas", []))
            for l in compiled_names:
                if l in exec_set:
                    expected_pairs.add((p, l))
        else:
            canon_execs = set(entry.get("canonical_exec", []))
            canon_reaches = set(entry.get("canonical_reaches", []))
            reuse_set = set(compiled_by_prof.get(p, {}).get("reuse_lemmas", []))
            for l in compiled_names:
                if (
                    l in reuse_set
                    or l.startswith("helper_")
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

    bad_rows = [
        r for r in rows
        if any(k in r["outcome"] for k in ("MISSING", "TIMEOUT", "FAIL", "incomplete"))
        or not ANCHORED_OUTCOME_RE.match(r["outcome"])
    ]
    print(f"Bad/missing/timeout/malformed rows: {len(bad_rows)}")
    for b in bad_rows[:10]:
        print("  BAD:", b)
    if bad_rows:
        failures.append(f"bad/missing/timeout/malformed manifest rows: {len(bad_rows)}")

    cats = Counter()
    methods = Counter()
    for r in rows:
        methods[r["method"]] += 1
        if r["quant"] == "all-traces":
            if r["outcome"].startswith("verified ("):
                cats["V"] += 1
            elif r["outcome"].startswith("falsified - found trace ("):
                cats["F"] += 1
        elif r["quant"] == "exists-trace":
            if r["outcome"].startswith("verified ("):
                cats["POS"] += 1
            elif r["outcome"].startswith("falsified - no trace found ("):
                cats["NEG"] += 1
    print(f"Outcomes: {dict(cats)} (sum={sum(cats.values())})")
    print(f"Methods : {dict(methods)}")
    if sum(cats.values()) != len(rows):
        failures.append(f"unclassified outcome rows: {len(rows) - sum(cats.values())}")

    print("\n=== 2. CORE PROPERTY, REUSE HELPER, SANITY & EXECUTABILITY COMPLETENESS ===")
    core_v, core_f, core_miss = 0, 0, []
    core_f_methods = Counter()
    reuse_bad = []
    s1_bad, s2_bad, s3_bad = [], [], []
    s3_v, s3_f = 0, 0

    for p in adv_profs:
        fl = profs[p]
        compiled_info = compiled_by_prof.get(p, {})
        compiled_names = {l for l, _ in compiled_info.get("lemmas", [])}
        exp_core = [c for c in CORE_PROPS if c in compiled_names]
        for c in exp_core:
            r = by_prof[p].get(c)
            if not r:
                core_miss.append((p, c))
            elif r["outcome"].startswith("verified ("):
                core_v += 1
            elif r["outcome"].startswith("falsified - found trace ("):
                core_f += 1
                core_f_methods[r["method"]] += 1
            else:
                core_miss.append((p, c))

        # All compiled [reuse] helpers strictly V
        for hl in compiled_info.get("reuse_lemmas", []):
            hr = by_prof[p].get(hl)
            if not (hr and hr["quant"] == "all-traces" and hr["outcome"].startswith("verified (")):
                reuse_bad.append((p, hl, hr["outcome"] if hr else "MISSING"))

        # S1 strictly V when compiled
        if "sanity_code_single_use" in compiled_names:
            r1 = by_prof[p].get("sanity_code_single_use")
            if not (r1 and r1["quant"] == "all-traces" and r1["outcome"].startswith("verified (")):
                s1_bad.append((p, r1["outcome"] if r1 else "MISSING"))

        # S2 strictly V when compiled
        if "sanity_pac_single_use" in compiled_names:
            r2 = by_prof[p].get("sanity_pac_single_use")
            if not (r2 and r2["quant"] == "all-traces" and r2["outcome"].startswith("verified (")):
                s2_bad.append((p, r2["outcome"] if r2 else "MISSING"))

        # S3 == F iff META_DISHONEST in profile flags (and must be compiled in every adversarial profile)
        if "sanity_wallet_uses_serving_as" not in compiled_names:
            s3_bad.append((p, "missing_compiled_S3", "NOT_COMPILED"))
        else:
            r3 = by_prof[p].get("sanity_wallet_uses_serving_as")
            out3 = r3["outcome"] if r3 else "MISSING"
            if "META_DISHONEST" in fl:
                if out3.startswith("falsified - found trace ("):
                    s3_f += 1
                else:
                    s3_bad.append((p, "expected_F", out3))
            else:
                if out3.startswith("verified ("):
                    s3_v += 1
                else:
                    s3_bad.append((p, "expected_V", out3))

    print(f"Adversarial core properties: {core_v + core_f} total -> {core_v} V, {core_f} F, {len(core_miss)} missing")
    print(f"Direct F methods (core props): {dict(core_f_methods)}")
    print(f"Compiled [reuse] helpers non-V: {len(reuse_bad)} | S1 bad: {len(s1_bad)} | S2 bad: {len(s2_bad)}")
    print(f"Adversarial S3: {s3_v + s3_f}/{len(adv_profs)} -> {s3_v} V, {s3_f} F (bad={len(s3_bad)})")
    if core_miss:
        failures.append(f"missing/invalid core properties: {len(core_miss)}")
    if reuse_bad:
        failures.append(f"non-V [reuse] helpers: {reuse_bad[:5]}")
    if s1_bad:
        failures.append(f"S1 not V: {s1_bad[:5]}")
    if s2_bad:
        failures.append(f"S2 not V: {s2_bad[:5]}")
    if s3_bad:
        failures.append(f"S3 META_DISHONEST invariant violated: {s3_bad[:5]}")

    exec_exp = [(p, l) for p, e in sorted(spec_profiles_dict.items()) if e["kind"] == "exec" for l in e.get("exec_lemmas", [])]
    exec_ok = sum(1 for p, l in exec_exp if by_prof[p].get(l, {}).get("outcome", "").startswith("verified ("))
    adv_exec_exp = [(p, l) for p, e in sorted(spec_profiles_dict.items()) if e["kind"] == "adversarial" for l in e.get("canonical_exec", [])]
    adv_exec_ok = sum(1 for p, l in adv_exec_exp if by_prof[p].get(l, {}).get("outcome", "").startswith("verified ("))
    reach_exp = [(p, l) for p, e in sorted(spec_profiles_dict.items()) if e["kind"] == "adversarial" for l in e.get("canonical_reaches", [])]
    reach_ok = sum(1 for p, l in reach_exp if by_prof[p].get(l, {}).get("outcome", "").startswith("verified ("))
    print(
        f"Executability & capability reachability: EXEC={exec_ok}/{len(exec_exp)}, "
        f"adv exec_*={adv_exec_ok}/{len(adv_exec_exp)}, reach_cap_*={reach_ok}/{len(reach_exp)}"
    )
    if exec_ok != len(exec_exp):
        failures.append(f"unverified EXEC lemmas: {exec_ok}/{len(exec_exp)}")
    if adv_exec_ok != len(adv_exec_exp):
        failures.append(f"unverified adversarial canonical exec_*: {adv_exec_ok}/{len(adv_exec_exp)}")
    if reach_ok != len(reach_exp):
        failures.append(f"unverified canonical reach_cap_*: {reach_ok}/{len(reach_exp)}")

    # =========================================================================
    # CHECK 3 & 4: stderr.log cleanliness & meta/manifest/analysis/result parity
    # =========================================================================
    print("\n=== 3. STDERR CLEANLINESS & PROVENANCE PARITY AUDIT ===")
    raw_log_cache = {}
    parsed_log_cache = {}
    stderr_cache = {}
    meta_cache = {}
    spthy_cache = {}
    spthy_lemma_blocks_cache = {}
    time_cache = {}
    res_compiled_cache = {}

    stderr_bad = []
    provenance_bad = []
    res_parity_bad = []
    footer_bad = []

    # First check ALL stderr.log files in batches/* and runs/*
    all_stderr_paths = sorted(
        glob.glob(os.path.join(root, "batches", "*", "stderr.log"))
        + glob.glob(os.path.join(root, "runs", "*", "stderr.log"))
    )
    for sp_err in all_stderr_paths:
        rel_err = os.path.relpath(sp_err, root)
        with open(sp_err, encoding="utf-8", errors="replace") as f:
            txt = f.read()
        stderr_cache[sp_err] = txt
        ok_err, reason = check_stderr_clean(txt)
        if not ok_err:
            stderr_bad.append((rel_err, reason))

    # Check per-unique artifact directory provenance (meta.json, analysis.log, stderr.log, result.spthy)
    rows_by_art = defaultdict(list)
    for r in rows:
        rows_by_art[r["path"]].append(r)

    for art_rel, art_rows in sorted(rows_by_art.items()):
        art_dir = os.path.join(root, art_rel)
        lp = os.path.join(art_dir, "analysis.log")
        ep = os.path.join(art_dir, "stderr.log")
        mp = os.path.join(art_dir, "meta.json")
        rp = os.path.join(art_dir, "result.spthy")

        if not os.path.exists(ep):
            stderr_bad.append((os.path.join(art_rel, "stderr.log"), "missing"))
            stderr_txt = ""
        else:
            if ep not in stderr_cache:
                with open(ep, encoding="utf-8", errors="replace") as f:
                    stderr_cache[ep] = f.read()
            stderr_txt = stderr_cache[ep]

        if not os.path.exists(lp):
            provenance_bad.append((art_rel, "missing_analysis.log"))
            log_txt = ""
            parsed_log_cache[lp] = {}
        else:
            with open(lp, encoding="utf-8") as f:
                log_txt = f.read()
            raw_log_cache[lp] = log_txt
            parsed_sum, sum_dups = parse_analysis_log_summaries(log_txt)
            parsed_log_cache[lp] = parsed_sum
            if sum_dups:
                provenance_bad.append((art_rel, f"duplicate_summary_lemmas({sum_dups[:3]})"))
            sum_cnt = log_txt.count("summary of summaries:")
            if sum_cnt != 1:
                provenance_bad.append((art_rel, f"summary_of_summaries_count={sum_cnt}"))
            for bad_log_tok in (
                "WARNING:",
                "[Open Chains]",
                "Too many chain constraints",
                "Command exited with non-zero status",
                "Command terminated by signal",
            ):
                if bad_log_tok in log_txt:
                    provenance_bad.append((art_rel, f"analysis_log_contains({bad_log_tok})"))

        if not os.path.exists(mp):
            provenance_bad.append((art_rel, "missing_meta.json"))
            meta = None
        else:
            try:
                with open(mp, encoding="utf-8") as f:
                    meta = json.load(f)
                if not isinstance(meta, dict):
                    provenance_bad.append((art_rel, "invalid_meta.json:not_a_dict"))
                    meta = None
            except Exception as exc:
                provenance_bad.append((art_rel, f"invalid_meta.json:{exc}"))
                meta = None
        meta_cache[mp] = meta

        total_timed = log_txt.count("\tCommand being timed:") + stderr_txt.count("\tCommand being timed:")
        tinfo = extract_time_block_info(log_txt, stderr_txt)
        time_cache[art_rel] = tinfo
        if tinfo is None:
            if total_timed == 0:
                provenance_bad.append((art_rel, "missing_gnu_time_block"))
            elif total_timed > 1:
                provenance_bad.append((art_rel, f"multiple_gnu_time_blocks({total_timed})"))
            else:
                provenance_bad.append((art_rel, "spoofed_gnu_time_telemetry_across_streams"))
        else:
            if tinfo["exit_status"] != 0:
                provenance_bad.append((art_rel, f"exit_status={tinfo['exit_status']}"))
            if tinfo["signals"] != 0:
                provenance_bad.append((art_rel, f"signals={tinfo['signals']}"))
            if not tinfo["command"]:
                provenance_bad.append((art_rel, "missing_command_being_timed"))
            if tinfo.get("cmd_parse_error"):
                provenance_bad.append((art_rel, "cmd_unbalanced_quotes"))
            if len(tinfo["dflags"]) != len(set(tinfo["dflags"])):
                provenance_bad.append((art_rel, "duplicate_D_flags_in_cmd"))
            if tinfo["malformed_dflags"]:
                provenance_bad.append((art_rel, f"malformed_D_flags_in_cmd({tinfo['malformed_dflags'][:3]})"))

        rep = art_rows[0]
        if art_rel.startswith("runs/"):
            if len(art_rows) != 1 or art_rel != f"runs/{rep['profile']}__{rep['lemma']}":
                provenance_bad.append((art_rel, f"invalid_run_path_mapping(n={len(art_rows)})"))
            if os.path.exists(lp):
                log_parsed = parsed_log_cache.get(lp, {})
                if set(log_parsed.keys()) != {rep["lemma"]}:
                    provenance_bad.append(
                        (art_rel, f"run_log_keys_mismatch(exp={rep['lemma']},log={sorted(log_parsed.keys())[:3]})")
                    )
        elif art_rel.startswith("batches/"):
            if art_rel != f"batches/{rep['profile']}__main":
                provenance_bad.append((art_rel, f"invalid_batch_path_mapping({rep['profile']})"))
        else:
            provenance_bad.append((art_rel, "invalid_artifact_path_prefix"))

        effective_meth = meta.get("method") if meta is not None else rep["method"]
        an_matches = []
        if os.path.exists(lp):
            an_iter = list(re.finditer(r"^analyzed:\s*(.+?)\s*$", log_txt, re.M))
            an_matches = [m.group(1) for m in an_iter]
            exp_an_set = (
                {"injected.spthy"}
                if effective_meth == "guided_kernel_checked"
                else {"../../oid4vci_multi.spthy", "oid4vci_multi.spthy"}
            )
            sum_m = re.search(r"^[ \t]*summary of summaries:[ \t]*\r?$", log_txt, re.M)
            sum_nl = log_txt.find("\n", sum_m.start()) if sum_m is not None else -1
            close_m = (
                re.search(r"^[ \t]*=====", log_txt[sum_nl + 1:], re.M)
                if sum_nl != -1
                else None
            )
            close_pos = (sum_nl + 1 + close_m.start()) if close_m is not None else -1
            if (
                len(an_matches) != 1
                or an_matches[0] not in exp_an_set
                or sum_m is None
                or sum_nl == -1
                or close_pos == -1
                or not (sum_nl < an_iter[0].start() < close_pos)
            ):
                provenance_bad.append((art_rel, f"invalid_analyzed_line({an_matches[:2]})"))

        if meta is not None:
            if meta.get("status") != "ok":
                provenance_bad.append((art_rel, f"meta_status={meta.get('status')}"))
            raw_meta_flags = meta.get("flags")
            meta_flags_ok = (
                isinstance(raw_meta_flags, list)
                and all(isinstance(fl, str) for fl in raw_meta_flags)
                and len(raw_meta_flags) == len(set(raw_meta_flags))
            )
            if not meta_flags_ok:
                provenance_bad.append((art_rel, "invalid_or_duplicate_meta_flags"))
                meta_flags = []
            else:
                meta_flags = raw_meta_flags
            meta_meth = meta.get("method")
            if art_rel.startswith("batches/"):
                if not isinstance(meta_meth, str) or meta_meth not in ALLOWED_BATCH_METHODS:
                    provenance_bad.append((art_rel, f"invalid_batch_method({meta_meth})"))
            elif art_rel.startswith("runs/"):
                if not isinstance(meta_meth, str) or meta_meth not in ALLOWED_RUN_METHODS:
                    provenance_bad.append((art_rel, f"invalid_run_method({meta_meth})"))

            raw_wall = meta.get("wall_s")
            meta_wall_s = float(raw_wall) if (_is_finite_number(raw_wall) and float(raw_wall) >= 0.0) else None
            raw_rss = meta.get("rss_kb")
            meta_rss_kb = raw_rss if (_is_strict_int(raw_rss) and raw_rss >= 0) else None

            cmd_prove_names = None
            cmd_prove_set = set()
            if tinfo is not None:
                if (
                    tinfo["wall_s"] is None
                    or meta_wall_s is None
                    or not (abs(meta_wall_s - tinfo["wall_s"]) <= 1e-6)
                ):
                    provenance_bad.append((art_rel, f"wall_s_time_meta_mismatch({tinfo['wall_s']}!={raw_wall})"))
                if tinfo["rss_kb"] is None or meta_rss_kb is None or meta_rss_kb != tinfo["rss_kb"]:
                    provenance_bad.append((art_rel, f"rss_kb_time_meta_mismatch({tinfo['rss_kb']}!={raw_rss})"))

                needs_trace_out = any(r["trace"] == "yes" for r in art_rows) or meta.get("trace") == "yes"
                is_run_art = art_rel.startswith("runs/")
                batch_exact_proves = (
                    list(meta["results"].keys())
                    if (not is_run_art and isinstance(meta.get("results"), dict))
                    else None
                )
                cmd_issues, pos_args, cmd_prove_names = validate_tamarin_command(
                    tinfo["command"],
                    method=meta_meth,
                    expected_flags=(meta_flags if meta_flags_ok else None),
                    needs_trace_out=needs_trace_out,
                    is_run=is_run_art,
                    run_lemma=(rep["lemma"] if is_run_art else None),
                    required_proves=([] if meta_meth == "guided_kernel_checked" else [r["lemma"] for r in art_rows]),
                    exact_proves=(None if (is_run_art or meta_meth == "guided_kernel_checked") else batch_exact_proves),
                    cmd_parse_error=tinfo.get("cmd_parse_error", False),
                )
                cmd_prove_set = set(cmd_prove_names)
                for ci in cmd_issues:
                    provenance_bad.append((art_rel, ci))
                if os.path.exists(lp) and len(an_matches) == 1 and len(pos_args) == 1 and an_matches[0] != pos_args[0]:
                    provenance_bad.append((art_rel, f"analyzed_cmd_spthy_mismatch({an_matches[0]}!={pos_args[0]})"))
            if art_rel.startswith("batches/"):
                bresults = meta.get("results", {})
                raw_n_lemmas = meta.get("n_lemmas")
                if (
                    not isinstance(bresults, dict)
                    or not _is_strict_int(raw_n_lemmas)
                    or raw_n_lemmas != len(bresults)
                ):
                    provenance_bad.append((art_rel, "batch_meta_n_lemmas_mismatch"))
                else:
                    log_parsed = parsed_log_cache.get(lp, {})
                    bkey_set = set(bresults.keys())
                    if set(log_parsed.keys()) != bkey_set:
                        provenance_bad.append((art_rel, f"batch_meta_log_keys_mismatch(meta={len(bkey_set)},log={len(log_parsed)})"))
                    if cmd_prove_names is not None:
                        if len(cmd_prove_names) != len(cmd_prove_set):
                            provenance_bad.append((art_rel, "batch_cmd_duplicate_--prove"))
                        if cmd_prove_set != bkey_set:
                            provenance_bad.append((art_rel, f"batch_cmd_--prove_keys_mismatch(meta={len(bkey_set)},cmd={len(cmd_prove_set)})"))
                    for b_lem, bres in sorted(bresults.items()):
                        if not isinstance(bres, dict):
                            provenance_bad.append((art_rel, f"batch_meta_result_not_dict({b_lem})"))
                            continue
                        b_steps = bres.get("steps")
                        btuple = (bres.get("quant"), bres.get("outcome"), b_steps)
                        if not _is_strict_int(b_steps) or log_parsed.get(b_lem) != btuple:
                            provenance_bad.append((art_rel, f"batch_meta_log_mismatch({b_lem})"))
                        if tinfo is not None and b_lem not in cmd_prove_set:
                            provenance_bad.append((art_rel, f"batch_meta_cmd_missing_--prove={b_lem}"))
            for r in art_rows:
                if meta.get("profile") != r["profile"]:
                    provenance_bad.append((art_rel, f"meta_profile_mismatch({meta.get('profile')}!={r['profile']})"))
                if meta_flags != r["flags"]:
                    provenance_bad.append((art_rel, f"meta_flags_mismatch({r['lemma']})"))
                if meta.get("method") != r["method"]:
                    provenance_bad.append((art_rel, f"meta_method_mismatch({meta.get('method')}!={r['method']},{r['lemma']})"))
                if (
                    meta_wall_s is None
                    or not _is_finite_number(r["wall_s"])
                    or not (abs(meta_wall_s - r["wall_s"]) <= 1e-6)
                ):
                    provenance_bad.append((art_rel, f"wall_s_manifest_meta_mismatch({r['wall_s']}!={raw_wall})"))
                if meta_rss_kb is None or not _is_strict_int(r["rss_kb"]) or meta_rss_kb != r["rss_kb"]:
                    provenance_bad.append((art_rel, f"rss_kb_manifest_meta_mismatch({r['rss_kb']}!={raw_rss})"))
                if art_rel.startswith("runs/"):
                    run_steps = meta.get("steps")
                    if (
                        meta.get("lemma") != r["lemma"]
                        or meta.get("quant") != r["quant"]
                        or meta.get("outcome") != r["outcome"]
                        or not _is_strict_int(run_steps)
                        or run_steps != r["steps"]
                        or meta.get("trace") != r["trace"]
                    ):
                        provenance_bad.append((art_rel, f"run_meta_row_mismatch({r['lemma']})"))
                elif art_rel.startswith("batches/"):
                    if r["trace"] != "no":
                        provenance_bad.append((art_rel, f"batch_row_trace_not_no({r['lemma']})"))
                    bresults_map = meta.get("results")
                    bres = bresults_map.get(r["lemma"]) if isinstance(bresults_map, dict) else None
                    b_row_steps = bres.get("steps") if isinstance(bres, dict) else None
                    if (
                        not isinstance(bres, dict)
                        or not _is_strict_int(b_row_steps)
                        or (bres.get("quant"), bres.get("outcome"), b_row_steps) != (r["quant"], r["outcome"], r["steps"])
                    ):
                        provenance_bad.append((art_rel, f"batch_meta_row_mismatch({r['lemma']})"))

        # Check result.spthy compiled parity + footer
        if not os.path.exists(rp):
            res_parity_bad.append((art_rel, "missing_result.spthy"))
            spthy_cache[rp] = ""
        else:
            with open(rp, encoding="utf-8") as f:
                res_txt = f.read()
            spthy_cache[rp] = res_txt
            rc_info = parse_result_spthy_compiled(res_txt)
            res_compiled_cache[rp] = rc_info
            if not rc_info["footer_ok"]:
                footer_bad.append((art_rel, rc_info["missing_footer"]))
            exp_comp = compiled_by_prof.get(rep["profile"])
            if exp_comp is not None:
                if (
                    rc_info["rules"] != exp_comp["rules"]
                    or rc_info["restrictions"] != exp_comp["restrictions"]
                    or rc_info["lemmas"] != exp_comp["lemmas"]
                ):
                    res_parity_bad.append((
                        art_rel,
                        f"rules_ok={rc_info['rules'] == exp_comp['rules']},"
                        f"restr_ok={rc_info['restrictions'] == exp_comp['restrictions']},"
                        f"lemmas_ok={rc_info['lemmas'] == exp_comp['lemmas']}",
                    ))

    print(
        f"stderr.log checked: {len(all_stderr_paths)} files ({len(stderr_bad)} issues) | "
        f"provenance issues: {len(provenance_bad)} | result.spthy compiled parity issues: {len(res_parity_bad)} | "
        f"result.spthy footer issues: {len(footer_bad)}"
    )
    for x in stderr_bad[:10]:
        print("  STDERR ISSUE:", x)
    for x in provenance_bad[:10]:
        print("  PROVENANCE ISSUE:", x)
    for x in res_parity_bad[:10]:
        print("  RESULT PARITY ISSUE:", x)
    for x in footer_bad[:10]:
        print("  RESULT FOOTER ISSUE:", x)
    if stderr_bad:
        failures.append(f"stderr.log cleanliness issues: {len(stderr_bad)} (sample: {stderr_bad[:3]})")
    if provenance_bad:
        failures.append(f"meta/manifest/analysis provenance issues: {len(provenance_bad)} (sample: {provenance_bad[:3]})")
    if res_parity_bad:
        failures.append(f"result.spthy compiled parity issues: {len(res_parity_bad)} (sample: {res_parity_bad[:3]})")
    if footer_bad:
        failures.append(f"result.spthy footer issues: {len(footer_bad)} (sample: {footer_bad[:3]})")

    # =========================================================================
    # CHECK 5: Complete proof-tree soundness & zero axiom/sorry in source model
    # =========================================================================
    print("\n=== 4. COMPLETE PROOF-TREE SOUNDNESS AUDIT ===")
    orig_model_nc = strip_comments(orig_model)
    source_bad_kw = re.findall(r"\b(axiom|sorry)\b", orig_model_nc)
    if source_bad_kw:
        print(f"  SOURCE MODEL FORBIDDEN KEYWORDS: {source_bad_kw[:10]}")
        failures.append(f"oid4vci_multi.spthy contains forbidden keyword(s): {sorted(set(source_bad_kw))}")

    sorry_fails = []
    spurious_solved_fails = []
    trace_marker_fails = []
    fpos_proof_fails = []
    fpos_trace_flag_fails = []
    vneg_trace_flag_fails = []
    unann_fails = []
    log_parity_fails = []
    checked_proofs = 0

    for r in rows:
        art_dir = os.path.join(root, r["path"])
        lp = os.path.join(art_dir, "analysis.log")
        log_entry = parsed_log_cache.get(lp, {}).get(r["lemma"])
        expected_tuple = (r["quant"], r["outcome"], r["steps"])
        if log_entry != expected_tuple:
            log_parity_fails.append((r["profile"], r["lemma"], expected_tuple, log_entry))

        rp = os.path.join(art_dir, "result.spthy")
        if rp not in spthy_lemma_blocks_cache:
            spthy_lemma_blocks_cache[rp] = index_result_lemma_blocks(spthy_cache.get(rp, ""))
        blk = spthy_lemma_blocks_cache[rp].get(r["lemma"])
        if blk is None:
            sorry_fails.append((r["profile"], r["lemma"], "LEMMA_NOT_FOUND"))
            continue
        if "unannotated" in blk:
            unann_fails.append((r["profile"], r["lemma"]))

        needs_complete_tree = (
            (r["quant"] == "all-traces" and r["outcome"].startswith("verified ("))
            or (r["quant"] == "exists-trace" and r["outcome"].startswith("falsified - no trace found ("))
        )
        if needs_complete_tree:
            checked_proofs += 1
            ok_cp, cp_reason = check_complete_proof_block(blk)
            if not ok_cp:
                if cp_reason == "SPURIOUS_SOLVED":
                    spurious_solved_fails.append((r["profile"], r["lemma"]))
                elif cp_reason != "UNANNOTATED":
                    sorry_fails.append((r["profile"], r["lemma"], cp_reason))
            if r["trace"] != "no":
                vneg_trace_flag_fails.append((r["profile"], r["lemma"], r["outcome"], r["trace"]))
        else:
            ok_tp, tp_reason = check_trace_proof_block(blk, r["lemma"])
            if not ok_tp:
                if tp_reason == "MISSING_SOLVED":
                    trace_marker_fails.append((r["profile"], r["lemma"]))
                elif tp_reason != "UNANNOTATED":
                    fpos_proof_fails.append((r["profile"], r["lemma"], tp_reason))
            if r["trace"] != "yes":
                fpos_trace_flag_fails.append((r["profile"], r["lemma"], r["outcome"], r["trace"]))

    print(
        f"Source axiom/sorry count: {len(source_bad_kw)} | "
        f"Checked {checked_proofs} complete proofs (V all-traces + NEG exists-trace): "
        f"{len(sorry_fails)} incomplete/sorry, {len(spurious_solved_fails)} spurious SOLVED, "
        f"{len(vneg_trace_flag_fails)} V/NEG with trace!=no | "
        f"all {len(rows)} entries: {len(log_parity_fails)} analysis.log mismatches, "
        f"{len(unann_fails)} unannotated, {len(trace_marker_fails)} missing SOLVED, "
        f"{len(fpos_proof_fails)} malformed/invalidated F/POS proofs, "
        f"{len(fpos_trace_flag_fails)} F/POS without trace=yes"
    )
    if sorry_fails:
        failures.append(f"sorry/empty/missing-lemma proof issues: {len(sorry_fails)} (sample: {sorry_fails[:3]})")
    if spurious_solved_fails:
        failures.append(f"complete proofs containing SOLVED trace marker: {len(spurious_solved_fails)}")
    if vneg_trace_flag_fails:
        failures.append(f"V/NEG rows with trace!=no: {len(vneg_trace_flag_fails)}")
    if log_parity_fails:
        failures.append(f"manifest <-> analysis.log mismatches: {len(log_parity_fails)}")
    if unann_fails:
        failures.append(f"unannotated proof steps: {len(unann_fails)}")
    if trace_marker_fails:
        failures.append(f"missing SOLVED trace markers on F/POS: {len(trace_marker_fails)}")
    if fpos_proof_fails:
        failures.append(f"malformed/invalidated F/POS proof blocks: {len(fpos_proof_fails)} (sample: {fpos_proof_fails[:3]})")
    if fpos_trace_flag_fails:
        failures.append(f"F/POS rows without trace=yes: {len(fpos_trace_flag_fails)}")

    # =========================================================================
    # CHECK 6: Guided kernel-checked integrity (injected.spthy)
    # =========================================================================
    print("\n=== 5. GUIDED KERNEL-CHECKED INTEGRITY AUDIT ===")
    guided_rows = [r for r in rows if r["method"] == "guided_kernel_checked"]
    guided_bad = []
    for r in guided_rows:
        d = os.path.join(root, r["path"])
        res_path = os.path.join(d, "result.spthy")
        inj_path = os.path.join(d, "injected.spthy")
        log_path = os.path.join(d, "analysis.log")
        if not (os.path.exists(res_path) and os.path.exists(inj_path) and os.path.exists(log_path)):
            guided_bad.append((r["profile"], r["lemma"], "missing_files"))
            continue
        res_sp = spthy_cache.get(res_path, "")
        with open(inj_path, encoding="utf-8") as f:
            inj_sp = f.read()

        if "unannotated" in res_sp:
            guided_bad.append((r["profile"], r["lemma"], "unannotated_in_result"))
        expected_str = "falsified - found trace (" if r["quant"] == "all-traces" else "verified ("
        anchored_entry = parsed_log_cache.get(log_path, {}).get(r["lemma"])
        if not (
            r["outcome"].startswith(expected_str)
            and anchored_entry == (r["quant"], r["outcome"], r["steps"])
        ):
            guided_bad.append((r["profile"], r["lemma"], "expected_outcome_missing_in_log"))
        if r["trace"] != "yes":
            guided_bad.append((r["profile"], r["lemma"], "guided_trace_not_yes"))

        # Check Command being timed against strict token allowlist (batch kernel-check mode, no --prove)
        tinfo = time_cache.get(r["path"])
        if not tinfo or not tinfo["command"]:
            guided_bad.append((r["profile"], r["lemma"], "missing_command_being_timed"))
        else:
            cmd_issues, _, _ = validate_tamarin_command(
                tinfo["command"],
                method="guided_kernel_checked",
                expected_flags=r["flags"],
                needs_trace_out=True,
                is_run=True,
                run_lemma=r["lemma"],
                required_proves=[],
                cmd_parse_error=tinfo.get("cmd_parse_error", False),
            )
            for ci in cmd_issues:
                guided_bad.append((r["profile"], r["lemma"], ci))

        # Depth-1 #ifdef active-branch single-span proof extraction & verbatim model diff
        try:
            restored, removed_blocks, extracted_proofs, inactive_blocks = strip_injected_proof(
                inj_sp, r["flags"], r["lemma"],
            )
        except Exception as exc:
            guided_bad.append((r["profile"], r["lemma"], f"strip_error:{exc}"))
            continue

        if removed_blocks != 1 or inactive_blocks != 0 or restored != orig_model:
            guided_bad.append((
                r["profile"], r["lemma"],
                f"model_diff_mismatch(removed={removed_blocks},inactive={inactive_blocks},exact={restored == orig_model})",
            ))
        else:
            proof_txt = extracted_proofs[0]
            bad_kws = [
                kw for kw in ("sorry", "contradiction", "induction", "INVALIDATED", "UNFINISHABLE")
                if re.search(rf"\b{kw}\b", proof_txt)
            ]
            if bad_kws:
                guided_bad.append((r["profile"], r["lemma"], f"forbidden_proof_kw({','.join(bad_kws)})"))
            if not has_uncommented_solved_trace(proof_txt):
                guided_bad.append((r["profile"], r["lemma"], "missing_SOLVED_in_injected_proof"))
            ok_gi, gi_reason = check_guided_injected_proof(proof_txt)
            if not ok_gi:
                guided_bad.append((r["profile"], r["lemma"], f"malformed_injected_proof({gi_reason})"))

        # Verify all compiled [reuse] helpers in this profile are V with 0 sorry in batches/<profile>__main/result.spthy
        comp = compiled_by_prof.get(r["profile"], {})
        reuse_helpers = comp.get("reuse_lemmas", [])
        if reuse_helpers:
            exp_batch_rel = f"batches/{r['profile']}__main"
            batch_res_p = os.path.join(root, exp_batch_rel, "result.spthy")
            if batch_res_p not in spthy_cache:
                if os.path.exists(batch_res_p):
                    with open(batch_res_p, encoding="utf-8") as f:
                        spthy_cache[batch_res_p] = f.read()
                else:
                    spthy_cache[batch_res_p] = ""
            batch_res_txt = spthy_cache[batch_res_p]
            if not batch_res_txt:
                guided_bad.append((r["profile"], r["lemma"], "missing_batch_result_for_reuse_helpers"))
            else:
                if batch_res_p not in spthy_lemma_blocks_cache:
                    spthy_lemma_blocks_cache[batch_res_p] = index_result_lemma_blocks(batch_res_txt)
                for hl in reuse_helpers:
                    hr = by_prof[r["profile"]].get(hl)
                    hblk = spthy_lemma_blocks_cache[batch_res_p].get(hl)
                    ok_h, _ = check_complete_proof_block(hblk)
                    if not (
                        hr
                        and hr["path"] == exp_batch_rel
                        and hr["quant"] == "all-traces"
                        and hr["outcome"].startswith("verified (")
                        and ok_h
                    ):
                        guided_bad.append((r["profile"], r["lemma"], f"unverified_reuse_helper({hl})"))

    print(f"Guided kernel-checked proofs: {len(guided_rows)} total, {len(guided_bad)} issues")
    for gb in guided_bad[:10]:
        print("  GUIDED ISSUE:", gb)
    if guided_bad:
        failures.append(f"guided kernel-checked issues: {len(guided_bad)} (sample: {guided_bad[:3]})")

    # =========================================================================
    # CHECK 7: Zero orphan directories/files in wellformedness/, batches/, runs/
    # =========================================================================
    print("\n=== 6. ORPHAN DIRECTORY & FILE HYGIENE AUDIT ===")
    orphan_issues = []

    wf_dir = os.path.join(root, "wellformedness")
    exp_wf_files = {f"{p}.wellformedness.log" for p in spec_profiles_dict}
    if os.path.isdir(wf_dir):
        act_wf = set(os.listdir(wf_dir))
        for extra in sorted(act_wf - exp_wf_files):
            orphan_issues.append(f"wellformedness/{extra} (unexpected)")
        for miss in sorted(exp_wf_files - act_wf):
            orphan_issues.append(f"wellformedness/{miss} (missing)")
        for wfn in sorted(act_wf & exp_wf_files):
            if not os.path.isfile(os.path.join(wf_dir, wfn)):
                orphan_issues.append(f"wellformedness/{wfn} (not a regular file)")
    else:
        orphan_issues.append("wellformedness/ directory missing")

    batches_dir = os.path.join(root, "batches")
    exp_batch_dirs = {r["path"][len("batches/"):] for r in rows if r["path"].startswith("batches/")}
    for bd in sorted(exp_batch_dirs):
        if "/" in bd or "\\" in bd or bd in ("", ".", ".."):
            orphan_issues.append(f"batches/{bd} (malformed path)")
    if os.path.isdir(batches_dir):
        act_batches = set(os.listdir(batches_dir))
        for extra in sorted(act_batches - exp_batch_dirs):
            orphan_issues.append(f"batches/{extra} (unexpected)")
        for miss in sorted(exp_batch_dirs - act_batches):
            orphan_issues.append(f"batches/{miss} (missing)")
        exp_batch_files = {"meta.json", "analysis.log", "stderr.log", "result.spthy"}
        for bd in sorted(act_batches & exp_batch_dirs):
            bdp = os.path.join(batches_dir, bd)
            if not os.path.isdir(bdp):
                orphan_issues.append(f"batches/{bd} (not a directory)")
                continue
            act_f = set(os.listdir(bdp))
            for extra in sorted(act_f - exp_batch_files):
                orphan_issues.append(f"batches/{bd}/{extra} (unexpected)")
            for miss in sorted(exp_batch_files - act_f):
                orphan_issues.append(f"batches/{bd}/{miss} (missing)")
            for fn in sorted(act_f & exp_batch_files):
                if not os.path.isfile(os.path.join(bdp, fn)):
                    orphan_issues.append(f"batches/{bd}/{fn} (not a regular file)")
    elif exp_batch_dirs:
        orphan_issues.append("batches/ directory missing")

    runs_dir = os.path.join(root, "runs")
    exp_run_map = {r["path"][len("runs/"):]: r for r in rows if r["path"].startswith("runs/")}
    exp_run_dirs = set(exp_run_map.keys())
    for rd in sorted(exp_run_dirs):
        if "/" in rd or "\\" in rd or rd in ("", ".", ".."):
            orphan_issues.append(f"runs/{rd} (malformed path)")
    if os.path.isdir(runs_dir):
        act_runs = set(os.listdir(runs_dir))
        for extra in sorted(act_runs - exp_run_dirs):
            orphan_issues.append(f"runs/{extra} (unexpected)")
        for miss in sorted(exp_run_dirs - act_runs):
            orphan_issues.append(f"runs/{miss} (missing)")
        for rd in sorted(act_runs & exp_run_dirs):
            rdp = os.path.join(runs_dir, rd)
            if not os.path.isdir(rdp):
                orphan_issues.append(f"runs/{rd} (not a directory)")
                continue
            r_meta = exp_run_map[rd]
            exp_files = {"meta.json", "analysis.log", "stderr.log", "result.spthy"}
            if r_meta["trace"] == "yes":
                exp_files.update({"trace.dot", "trace.json"})
            if r_meta["method"] == "guided_kernel_checked":
                exp_files.add("injected.spthy")
            act_f = set(os.listdir(rdp))
            for extra in sorted(act_f - exp_files):
                orphan_issues.append(f"runs/{rd}/{extra} (unexpected)")
            for miss in sorted(exp_files - act_f):
                orphan_issues.append(f"runs/{rd}/{miss} (missing)")
            for fn in sorted(act_f & exp_files):
                if not os.path.isfile(os.path.join(rdp, fn)):
                    orphan_issues.append(f"runs/{rd}/{fn} (not a regular file)")
    elif exp_run_dirs:
        orphan_issues.append("runs/ directory missing")

    print(f"Orphan/unexpected/missing artifact files or dirs: {len(orphan_issues)}")
    for oi in orphan_issues[:10]:
        print("  ORPHAN ISSUE:", oi)
    if orphan_issues:
        failures.append(f"orphan/missing artifact files or dirs: {len(orphan_issues)} (sample: {orphan_issues[:5]})")

    # =========================================================================
    # CHECK 8: Exported traces (trace.json + trace.dot syntax & node parity + 100% coverage)
    # =========================================================================
    print("\n=== 7. EXPORTED TRACES, DOT PARITY & 100% RULE COVERAGE AUDIT ===")
    all_rules = sorted(set(re.findall(r"^\s*rule\s+([A-Za-z0-9_]+)\s*(?:\[[^\]]*\])?:", orig_model_nc, re.M)))
    all_rule_defs = len(re.findall(r"^\s*rule\s+[A-Za-z0-9_]+\s*(?:\[[^\]]*\])?:", orig_model_nc, re.M))
    all_lemmas = sorted(set(re.findall(r"^\s*lemma\s+([A-Za-z0-9_]+)\b", orig_model_nc, re.M)))
    all_tactics = sorted(set(re.findall(r"^\s*tactic:\s+([A-Za-z0-9_]+)", orig_model_nc, re.M)))
    print(f"Model stats: {len(all_rules)} unique rule names ({all_rule_defs} rule blocks), {len(all_lemmas)} unique lemma names, {len(all_tactics)} tactics")

    all_rules_set = set(all_rules)
    fired_rules = set()
    rule_traces = defaultdict(list)
    trace_json_bad = []
    trace_dot_bad = []
    trace_parity_bad = []
    unknown_trace_rules = []

    trace_rows = [r for r in rows if r["trace"] == "yes"]
    for r in trace_rows:
        art_dir = os.path.join(root, r["path"])
        rname = os.path.basename(r["path"])
        jp = os.path.join(art_dir, "trace.json")
        dp = os.path.join(art_dir, "trace.dot")

        ok_j, _, j_counts = validate_trace_json(jp)
        if not ok_j:
            trace_json_bad.append(rname)
        ok_d, d_reason, d_counts = validate_trace_dot(dp)
        if not ok_d:
            trace_dot_bad.append((rname, d_reason))
        if ok_j and ok_d:
            if j_counts != d_counts:
                trace_parity_bad.append((rname, dict(j_counts - d_counts), dict(d_counts - j_counts)))
            prof_rules_set = set(compiled_by_prof.get(r["profile"], {}).get("rules", []))
            extra_rules = sorted(set(j_counts.keys()) - prof_rules_set)
            if extra_rules:
                unknown_trace_rules.append((rname, extra_rules))
            for rn in sorted(set(j_counts.keys()) & prof_rules_set & all_rules_set):
                fired_rules.add(rn)
                if len(rule_traces[rn]) < 3:
                    rule_traces[rn].append(rname)

    uncovered = sorted(all_rules_set - fired_rules)
    print(
        f"Manifest-referenced exported traces: {len(trace_rows)} | "
        f"invalid JSON: {len(trace_json_bad)} | invalid DOT: {len(trace_dot_bad)} | "
        f"DOT<->JSON rule-node mismatches: {len(trace_parity_bad)} | "
        f"unknown rule nodes: {len(unknown_trace_rules)} | "
        f"Unique rule coverage: {len(fired_rules)}/{len(all_rules)}"
    )
    if trace_json_bad:
        print("  INVALID TRACE JSON:", trace_json_bad[:10])
        failures.append(f"invalid/empty trace.json files: {len(trace_json_bad)}")
    if trace_dot_bad:
        print("  INVALID TRACE DOT:", trace_dot_bad[:10])
        failures.append(f"invalid trace.dot files: {len(trace_dot_bad)}")
    if trace_parity_bad:
        print("  DOT<->JSON PARITY ISSUES:", trace_parity_bad[:10])
        failures.append(f"trace.dot <-> trace.json protocol-rule parity mismatches: {len(trace_parity_bad)}")
    if unknown_trace_rules:
        print("  UNKNOWN TRACE PROTOCOL RULES:", unknown_trace_rules[:10])
        failures.append(f"unknown protocol rule nodes in exported traces: {len(unknown_trace_rules)}")
    if uncovered:
        print(f"  UNCOVERED RULES: {uncovered}")
        failures.append(f"uncovered protocol rules: {len(uncovered)}")

    wait_uncovered = []
    for key_r in WAIT_PATTERN_REPLY_RULES + WALLET_WAIT_RULES:
        if key_r in all_rules_set:
            fired = key_r in fired_rules
            print(f"  Rule {key_r:26s}: fired={fired} examples={rule_traces[key_r][:2]}")
            if not fired:
                wait_uncovered.append(key_r)
    if wait_uncovered:
        failures.append(f"uncovered wait-pattern rules: {wait_uncovered}")

    # =========================================================================
    # CHECK 9: Source #ifdef hygiene
    # =========================================================================
    print("\n=== 8. SOURCE #ifdef HYGIENE AUDIT ===")
    max_depth, n_ifdef_blocks, dead_blocks, ifdef_issues = check_source_ifdef_hygiene(
        orig_model, spec_profiles_dict,
    )
    print(
        f"#ifdef blocks: {n_ifdef_blocks} | max_depth={max_depth} | "
        f"structural issues={len(ifdef_issues)} | dead rule/lemma/restriction blocks={len(dead_blocks)}"
    )
    for ii in ifdef_issues[:10]:
        print("  IFDEF ISSUE:", ii)
    for db in dead_blocks[:10]:
        print("  DEAD #ifdef BLOCK:", db)
    if max_depth > 1 or ifdef_issues:
        failures.append(f"source #ifdef structural issues: max_depth={max_depth}, issues={ifdef_issues[:5]}")
    if dead_blocks:
        failures.append(f"dead #ifdef rule/lemma/restriction blocks: {len(dead_blocks)} (sample: {dead_blocks[:3]})")

    # =========================================================================
    # CHECK 10: Complete 16-witness-to-property cross-consistency invariants
    # =========================================================================
    print("\n=== 9. 16-WITNESS-TO-PROPERTY CROSS-CONSISTENCY AUDIT ===")
    model_witnesses = {l for l in all_lemmas if l.startswith("witness_")}
    unmapped_witnesses = sorted(model_witnesses - set(WITNESS_PROPERTY_IMPLICATIONS.keys()))
    if unmapped_witnesses:
        print(f"  UNMAPPED WITNESS LEMMAS IN MODEL: {unmapped_witnesses}")
        failures.append(f"unmapped witness_* lemmas in model: {unmapped_witnesses}")
    witness_viol = []
    witness_checked = 0
    for p in adv_profs:
        for w_lem, req_props in WITNESS_PROPERTY_IMPLICATIONS.items():
            wr = by_prof[p].get(w_lem)
            if wr and wr["outcome"].startswith("verified ("):
                witness_checked += 1
                for prop in req_props:
                    pr = by_prof[p].get(prop)
                    if not (pr and pr["outcome"].startswith("falsified - found trace (")):
                        witness_viol.append((p, w_lem, prop, pr["outcome"] if pr else "MISSING"))
    print(
        f"Checked {witness_checked} POS witness cells across {len(WITNESS_PROPERTY_IMPLICATIONS)} "
        f"witness-to-property invariants: {len(witness_viol)} violations"
    )
    for wv in witness_viol[:10]:
        print("  WITNESS->PROPERTY VIOLATION:", wv)
    if witness_viol:
        failures.append(f"witness-to-property cross-consistency violations: {witness_viol[:5]}")

    # Adversarial distance-1 ablation pairs (informational summary)
    print("\n=== 10. ADVERSARIAL DISTANCE-1 ABLATION PAIRS ===")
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
                w1_all = {l: ("POS" if r["outcome"].startswith("verified (") else "NEG") for l, r in by_prof[p1].items() if l.startswith("witness_")}
                w2_all = {l: ("POS" if r["outcome"].startswith("verified (") else "NEG") for l, r in by_prof[p2].items() if l.startswith("witness_")}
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

    # =========================================================================
    # CHECK 11: Host-path hygiene + SHA-256 & toolchain provenance
    # =========================================================================
    print("\n=== 11. HOST-PATH HYGIENE, COMPUTE & TOOLCHAIN PROVENANCE ===")
    hygiene_hits = []
    scan_targets = []
    for pyf in sorted(glob.glob(os.path.join(root, "*.py"))):
        scan_targets.append((pyf, os.path.basename(pyf), False, None))
    for top_fn in ("oid4vci_multi.spthy", "profiles.json", "manifest.txt", "toolchain.txt", "README.md"):
        tp = os.path.join(root, top_fn)
        if os.path.exists(tp):
            scan_targets.append((tp, top_fn, False, None))
    for wfp in sorted(glob.glob(os.path.join(root, "wellformedness", "*.wellformedness.log"))):
        scan_targets.append((wfp, os.path.relpath(wfp, root), True, "--- STDERR ---"))
    for pat in (
        ("batches", "*", "meta.json", False),
        ("batches", "*", "analysis.log", False),
        ("batches", "*", "stderr.log", True),
        ("batches", "*", "result.spthy", False),
        ("runs", "*", "meta.json", False),
        ("runs", "*", "analysis.log", False),
        ("runs", "*", "stderr.log", True),
        ("runs", "*", "result.spthy", False),
        ("runs", "*", "injected.spthy", False),
        ("runs", "*", "trace.dot", False),
        ("runs", "*", "trace.json", False),
    ):
        for fp in sorted(glob.glob(os.path.join(root, pat[0], pat[1], pat[2]))):
            scan_targets.append((fp, os.path.relpath(fp, root), pat[3], None))

    for fpath, rel_lbl, allow_maude, sep in scan_targets:
        hygiene_hits.extend(
            scan_file_hygiene(fpath, rel_lbl, allow_maude_banner=allow_maude, maude_after_sep=sep)
        )
    print(f"Host-path hygiene scan: {len(scan_targets)} files checked, {len(hygiene_hits)} hits")
    for hh in hygiene_hits[:10]:
        print("  HYGIENE HIT:", hh)
    if hygiene_hits:
        failures.append(f"host-path hygiene hits: {len(hygiene_hits)} (sample: {hygiene_hits[:5]})")

    # Compute, bundled artifact SHA-256 verification, and toolchain provenance check
    uniq_runs = {}
    for r in rows:
        uniq_runs[r["path"]] = (r["wall_s"], r["rss_kb"])
    tot_cpu_wall = sum(v[0] for v in uniq_runs.values())
    max_rss_kb = max((v[1] for v in uniq_runs.values()), default=0)
    try:
        max_rss_gib = max_rss_kb / 1048576
    except OverflowError:
        max_rss_gib = float("inf")
    print(f"Unique Tamarin invocations: {len(uniq_runs)} | Cumulative invocation time: {tot_cpu_wall/3600:.2f}h | Peak RSS: {max_rss_gib:.2f}GiB")

    with open(tc_path, encoding="utf-8") as f:
        tc_txt = f.read()
    model_sha = sha256_file(sp_path)
    bundled_checks = [("Model SHA-256", model_sha, man_headers.get("Model", ""))]
    if os.path.exists(spec_path):
        spec_sha = sha256_file(spec_path)
        bundled_checks.append(("Spec SHA-256", spec_sha, man_headers.get("Spec", "")))
    else:
        spec_sha = "MISSING"
        failures.append("missing specification markdown file")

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
        print(f"Local tamarin-prover (optional): WARNING - {tam_warn}")
    else:
        print("Local tamarin-prover (optional): not on PATH (not required for proof audit)")
    if local_maude:
        h_maude = sha256_file(local_maude)
        status = "EXACT MATCH with recorded Maude 3.4" if h_maude == recorded_digests["Maude SHA-256"] else "differs from recorded Maude 3.4 build"
        print(f"Local maude (optional)         : {local_maude} [{status}]")
    elif maude_warn:
        print(f"Local maude (optional)         : WARNING - {maude_warn}")
    else:
        print("Local maude (optional)         : not on PATH (not required for proof audit)")

    print("\n=== AUDIT VERDICT ===")
    if failures:
        print(f"AUDIT FAILED ({len(failures)} issue(s)): {failures}")
        sys.exit(1)
    print("AUDIT PASSED (0 integrity failures)")


if __name__ == "__main__":
    main()
