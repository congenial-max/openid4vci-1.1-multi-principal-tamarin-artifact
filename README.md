# OpenID4VCI 1.1 Multi-Principal Tamarin Artifact

Complete reproducible Tamarin Prover (v1.12.0 + Maude 3.4) verification artifact accompanying *"Formal Symbolic Security Analysis of Multi-Principal OpenID4VCI 1.1 Using Tamarin"* (targeting OpenID4VCI 1.1 Editor's Draft commit `9115217`).

It contains the unified parametric Tamarin theory (`oid4vci_multi.spthy`, SHA-256 `b658964c81875ce66584ef45a8a878fafb407de6aba120db1b2e3f208d325f79`), all 64 verification profiles (55 adversarial + 9 `EXEC`; 59 adversarial distance-1 ablation pairs), 1,932 machine-checked `(profile, lemma)` proof results, 238 exported `.dot`/`.json` traces (100% rule coverage across all 87 unique rules), 64 clean well-formedness logs, toolchain checksums, and self-contained audit and campaign runner scripts.

## Scope & Relationship to `Formal-Analysis-Of-OpenID4VCI_1.1`

This repository **supersedes and substantially extends** the earlier baseline repository [`congenial-max/Formal-Analysis-Of-OpenID4VCI_1.1`](https://github.com/congenial-max/Formal-Analysis-Of-OpenID4VCI_1.1). Whereas the earlier baseline focused on core Authorization Code (`locations`) and Pre-Authorized Code flows under honest metadata and private callbacks, this artifact provides the full multi-principal OpenID4VCI 1.1 trunk:

- **Expanded protocol & threat modeling:** Authorization Code (`locations`, `scope`-only, `issuer_state` / `ISSUER_STATE_BIND`), Pre-Authorized Code (`TXCODE_ENDPOINT`, `TXCODE_ISSUER`, `PAC_LOC`, `TENANT_SCOPED`, anonymous PAC), Deferred Credential Issuance (§10), Refresh Tokens (§15.5), `key-attestation+jwt` proofs (Appendix D.1/F.3), dishonest Issuer metadata (`META_DISHONEST`), and front-channel/PAR interception and injection (`FRONT_CHANNEL`, `FRONT_CHANNEL_REQ`).
- **Expanded security specification:** 10 core security properties (`P1` `holder_binding`, `P1'` `holder_binding_cross`, `P2` `proof_subject`, `P3` `auth_issuance`, `P4` `token_for_issuer`, `P5` `proof_for_issuer`, `P6` `wallet_receives_own`, `P7` `issuance_agreement`, `P8` `one_issuance_per_key`, and `issuer_state_origin`), 16 attack witnesses with cross-consistency invariants, and explicit adversarial wait-pattern reply reachability checks.
- **End-to-end reproducibility & verification tooling:** Declarative `profiles.json`, full `manifest.txt`, upstream provenance in `toolchain.txt`, archived `wellformedness/` logs, and automated `audit_v2.py`, `run_campaign.py`, and `falsify_v2.py` scripts.

## Artifact Summary (Verified Live Metrics)

- **Model (`oid4vci_multi.spthy`):** 29 preprocessor flags across 147 depth-1 `#ifdef` blocks (0 dead rule/lemma/restriction blocks), **87 unique rules** (108 rule blocks), **17 restrictions**, **81 unique lemmas** (100 lemma blocks), including **21 unique `[reuse]` helpers** across 33 blocks (**5 unique `[use_induction]` helpers** across 10 blocks: `helper_redirect`, `helper_code_leak`, `helper_rt_leak`, `helper_token_leak`, `helper_cred_origin`), and 9 custom tactics.
- **Well-formedness:** **64/64** clean Tamarin well-formedness logs (`0` warnings, `0` `[Open Chains]`, `0` errors).
- **Verified proof corpus (`manifest.txt`):** **1,932 / 1,932** target `(profile, lemma)` cells (`0` missing, `0` timeouts, `0` OOM/RAM-cap hits, `Exit status: 0` across all 293 archived Tamarin invocations):
  - **`1,460` `V`** (`all-traces` verified: `927` compiled `[reuse]` helpers, `426` core properties, `107` sanity)
  - **`81` `F`** (`all-traces` falsified with exported trace: `72` core properties + `9` `sanity_wallet_uses_serving_as` under `META_DISHONEST`)
  - **`157` `POS`** (`exists-trace` verified with exported trace: `52` attack witnesses, `17` `EXEC`, `55` adversarial `exec_*`, `33` `reach_cap_*`)
  - **`234` `NEG`** (`exists-trace` falsified - no trace found: `234` blocked attack witnesses)
  - **Core properties:** `498/498` directly resolved (`426` `V`, `72` `F`, `0` missing); `19/55` adversarial profiles verify all compiled core properties (including `3/9` `META_DISHONEST` profiles).
- **Proof-tree soundness:** Zero `axiom`/`sorry` in `oid4vci_multi.spthy`, **zero `sorry` across all 1,694 complete proof trees (`V` `all-traces` + `NEG` `exists-trace`) and all 74 `injected.spthy` inputs** (which also contain zero `contradiction` or `induction`), and zero `/* unannotated */` proof steps across all 1,932 entries.
- **Solver-method split (exact across all 1,932 rows / 293 unique Tamarin invocations):**
  - `auto_batch`: **1,694** rows (`55` batch invocations in `batches/`)
  - `auto_single`: **146** rows (`146` individual trace-exported runs in `runs/`)
  - `auto_seqdfs`: **18** rows (`18` `--stop-on-trace=SEQDFS` runs in `runs/`: `8` of the `81` direct-falsify cells - `4` core `F` + `4` `S3` `F` - plus `10` trace-exported `POS` runs)
  - `guided_kernel_checked`: **74** rows (`74` interactive-guided + batch-kernel-checked runs in `runs/` with verbatim `injected.spthy`: `73` of the `81` direct-falsify cells - `68` core `F` + `5` `S3` `F` - plus `1` reachability witness `AC_DEFERRED_REC__reach_cap_defer_read`)
- **Traces & rule coverage:** **238** non-empty `.dot` + `.json` trace pairs (`81` `F` + `157` `POS`), covering **87/87 (100%)** unique protocol rules (including all 4 wait-pattern reply rules and 5 Wallet wait patterns) with `0` DOT<->JSON rule-node mismatches.
- **Compute footprint:** **293** unique Tamarin invocations (`55` batches + `238` individual runs), **13.04h** (`46,946.00s`) cumulative invocation wall time, **29.18 GiB** peak RSS.

## Quick Start

### 1. Audit Archived Proofs (Python 3 stdlib only - no Tamarin required)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B audit_v2.py
```

Enforces all **11 automated integrity checks** (`AUDIT PASSED (0 integrity failures)`), matching `audit_v2.py` sections 1-11:
1. **Profiles, well-formedness & manifest completeness:** `64` profiles (`55` adversarial + `9` `EXEC`), `profiles.json` <-> `manifest.txt` parity, `64/64` clean well-formedness logs (`0` warnings/`[Open Chains]`), `1,932/1,932` target-lemma coverage (`0` missing/unexpected/bad/timeout/malformed).
2. **Core property, `[reuse]` helper, sanity & executability completeness:** `498/498` core properties (`426` `V`, `72` `F`, `0` missing; `68` `guided_kernel_checked` + `4` `auto_seqdfs`), all compiled `[reuse]` helpers (`927`), `S1`, and `S2` strictly `V`, `55/55` `S3` (`46` `V`, `9` `F`), `17/17` `EXEC`, `55/55` adversarial `exec_*`, `33/33` `reach_cap_*`.
3. **`stderr.log` cleanliness & provenance parity:** `293/293` clean `stderr.log` files (`0` issues), `meta.json` <-> `manifest.txt` <-> `analysis.log` <-> `result.spthy` provenance, flag, compiled-theory, and footer parity (`Exit status: 0` across all `293` invocations).
4. **Complete proof-tree soundness:** `0` `axiom`/`sorry` in `oid4vci_multi.spthy`, `0` `sorry`/incomplete proofs and `0` spurious `SOLVED` across all `1,694` complete proof trees (`V` `all-traces` + `NEG` `exists-trace`), `0` `/* unannotated */` steps across all `1,932` entries, and valid `SOLVED // trace found` + `trace=yes` on all `238` `F`/`POS` rows.
5. **Guided kernel-checked integrity:** All `74/74` `injected.spthy` files (`0` issues: exact single active `#ifdef` proof-block round-trip identity with `oid4vci_multi.spthy`, `0` `sorry`/`contradiction`/`induction`, independent batch kernel check without `--prove`).
6. **Orphan directory & file hygiene:** `0` orphan/unexpected/missing files or directories across `wellformedness/`, `batches/`, and `runs/`.
7. **Exported traces, DOT parity & 100% rule coverage:** `238/238` valid `.json` + `.dot` pairs, `0` DOT<->JSON rule-node mismatches, `0` unknown rule nodes, and `87/87` (`100%`) unique rule coverage (explicitly verifying all `4` wait-pattern reply rules and `5` Wallet wait rules).
8. **Source `#ifdef` hygiene:** `147` `#ifdef` blocks, `max_depth=1`, `0` structural issues, `0` dead rule/lemma/restriction blocks.
9. **16-witness-to-property cross-consistency:** `52` `POS` witness cells across `16` witness-to-property invariants (`0` violations).
10. **Adversarial distance-1 ablation pairs:** `59` adversarial distance-1 pairs, `34` common-witness `POS<->NEG` flips (`43` incl. mode-toggle).
11. **Host-path hygiene, compute & toolchain provenance:** `1,794` files scanned with `0` forbidden host-path tokens, compute rollup (`293` unique invocations, `13.04h`, `29.18 GiB`), `2/2` bundled SHA-256 checks (`oid4vci_multi.spthy` and archived OpenID4VCI 1.1 spec against `toolchain.txt` & `manifest.txt`), and `3/3` valid recorded upstream toolchain SHA-256 digests.

### 2. Reproduce Proofs (Tamarin 1.12.0 + Maude 3.4)

Third-party solver binaries are not bundled. Obtain the official Linux release (`tamarin-prover-1.12.0-linux64-ubuntu.tar.gz`) from [Tamarin Releases](https://github.com/tamarin-prover/tamarin-prover/releases) alongside Maude 3.4, and verify SHA-256 digests against [`toolchain.txt`](toolchain.txt):

```bash
# Expected upstream SHA-256 digests (see toolchain.txt)
# Tarball: 201be06f469e47cff554df6ca93db8366fc2c69d70c61fcbd1370a1074b469c6
# Binary : 9d3fcbaa65aeea244cff5b8074338d129427161cc8b02e5aee72d30ee072acc9
sha256sum tamarin-prover-1.12.0-linux64-ubuntu.tar.gz
```

Place `tamarin-prover` and `maude` on `PATH` (or pass `--tamarin` / `--maude`, or set `TAMARIN_BIN` / `MAUDE_BIN`):

```bash
# Re-verify well-formedness for a single profile
PYTHONDONTWRITEBYTECODE=1 python3 -B run_campaign.py --phase wf --profile AC_REC --force

# Re-run a single profile's Phase 1 proof batch
PYTHONDONTWRITEBYTECODE=1 python3 -B run_campaign.py --phase phase1_std --profile AC_ATT_PROOF --force

# Rebuild manifest.txt from cached batches/ and runs/ (no Tamarin needed)
PYTHONDONTWRITEBYTECODE=1 python3 -B run_campaign.py --phase manifest

# Full campaign reproduction from scratch (~13.04h cumulative solver time, 29.18 GiB peak RSS)
PYTHONDONTWRITEBYTECODE=1 python3 -B run_campaign.py --phase all --force
```

## Repository Layout

- `oid4vci_multi.spthy` - Parametric multi-principal OpenID4VCI 1.1 Tamarin theory (29 flags, 87 unique rules / 108 blocks, 17 restrictions, 81 unique lemmas / 100 blocks; SHA-256 `b658964c81875ce66584ef45a8a878fafb407de6aba120db1b2e3f208d325f79`).
- `openid-4-verifiable-credential-issuance-1_1_commit-9115217.md` - Exact OpenID4VCI 1.1 Editor's Draft snapshot (`9115217`; SHA-256 `a15a5ca03ae753c0b9b82767f940d31e4b399ae44820390426b203ec0200449e`).
- `profiles.json` - Declarative definition of all 64 profiles, flags, target lemmas, and Stage-2 routing.
- `manifest.txt` - Complete index of all 1,932 machine-checked proof results and outcomes.
- `toolchain.txt` - Prover/Maude versions, upstream release provenance, and SHA-256 checksums.
- `wellformedness/` - 64 clean Tamarin well-formedness logs (0 warnings, 0 `[Open Chains]`, 0 errors).
- `batches/` - 55 batched proof outputs (`result.spthy`, `analysis.log`, `stderr.log`, `meta.json`).
- `runs/` - 238 individual trace-exported runs (`result.spthy`, `trace.dot`, `trace.json`, `analysis.log`, `stderr.log`, `meta.json`, plus verbatim `injected.spthy` for the 74 kernel-checked guided proofs).
- `audit_v2.py`, `run_campaign.py`, `falsify_v2.py` - Standalone 11-check verification auditor, campaign runner, and Stage-2b/2c guided search + batch kernel checker.

## License

Model, scripts, and verification artifacts are licensed under the [MIT License](LICENSE). The archived specification file `openid-4-verifiable-credential-issuance-1_1_commit-9115217.md` remains subject to its upstream OpenID Foundation draft terms.
