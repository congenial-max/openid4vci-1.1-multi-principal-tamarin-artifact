# OpenID4VCI 1.1 Multi-Principal Tamarin Artifact

Complete reproducible Tamarin Prover (v1.12.0) verification artifact accompanying *"Formal Symbolic Security Analysis of Multi-Principal OpenID4VCI 1.1 Using Tamarin"* (targeting OpenID4VCI 1.1 Editor's Draft commit `9115217`).

It contains the unified parametric Tamarin theory (`oid4vci_multi.spthy`), all 64 verification profiles (55 adversarial + 9 `EXEC`), 1,929 machine-checked proof outputs, 238 exported traces (100% rule coverage across all 87 unique rules), well-formedness logs, toolchain checksums, and self-contained audit and campaign runner scripts.

## Scope & Difference from `Formal-Analysis-Of-OpenID4VCI_1.1`

This repository **supersedes and substantially extends** the earlier baseline repository [`congenial-max/Formal-Analysis-Of-OpenID4VCI_1.1`](https://github.com/congenial-max/Formal-Analysis-Of-OpenID4VCI_1.1):

| Aspect | [`Formal-Analysis-Of-OpenID4VCI_1.1`](https://github.com/congenial-max/Formal-Analysis-Of-OpenID4VCI_1.1) (earlier baseline) | This repository (full publication artifact) |
| --- | --- | --- |
| **Profiles** | 21 (18 adversarial + 3 `EXEC`) | **64** (55 adversarial + 9 `EXEC`, 59 distance-1 pairs) |
| **Preprocessor flags** | 13 | **29** (+16 new) |
| **Model size** | 46 unique rules / 30 lemmas | **87 unique rules** (111 blocks) / **80 lemmas** |
| **Core properties** | 6 (`P1`, `P1'`, `P2`–`P5`) | **10** (+ `wallet_receives_own`, `issuance_agreement`, `one_issuance_per_key`, `issuer_state_origin`; 498/498 directly `V`/`F`) |
| **Protocol & threat coverage** | Core AC (`locations`) + PAC under honest metadata & private callbacks | Full multi-principal trunk: AC (`locations`, `scope`-only, `issuer_state`), PAC (`TXCODE_ENDPOINT`/`TXCODE_ISSUER`/`PAC_LOC`/`TENANT_SCOPED`), **Deferred (§10)**, **Refresh (§15.5)**, **`key-attestation+jwt` (App. D.1/F.3)**, **dishonest metadata (`META_DISHONEST`)**, **front-channel/PAR** |
| **Runs & traces** | 321 runs (16 incomplete) / 11 non-empty traces (12 files) | **1,929 runs** (0 timeouts/warnings/`sorry`) / **238 `.dot`+`.json` traces** (87/87 rules covered) |
| **Reproducibility tooling** | Raw run directories only | `profiles.json`, `manifest.txt`, `toolchain.txt`, `wellformedness/`, `audit_v2.py`, `run_campaign.py`, `falsify_v2.py` |

## Quick Start

### 1. Audit Archived Proofs (Python 3 stdlib only — no Tamarin required)

```bash
python3 audit_v2.py
```

Checks all 64 well-formedness logs, exact 1,929/1,929 manifest-to-`analysis.log` parity and lemma completeness (`498/498` core properties, `55/55` S3, `17/17` EXEC, `55/55` `exec_*`, `33/33` `reach_cap_*`), zero `sorry` / `unannotated` proof trees, verbatim model integrity of all 70 kernel-checked guided proofs, 87/87 non-empty JSON trace rule coverage, and SHA-256 digests.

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
python3 run_campaign.py --phase wf --profile AC_REC --force

# Re-run a single profile's Phase 1 proof batch
python3 run_campaign.py --phase phase1_std --profile AC_ATT_PROOF --force

# Rebuild manifest.txt from cached batches/ and runs/ (no Tamarin needed)
python3 run_campaign.py --phase manifest

# Full campaign reproduction from scratch (~13.9h cumulative solver time)
python3 run_campaign.py --phase all --force
```

## Repository Layout

- `oid4vci_multi.spthy` — Parametric multi-principal OpenID4VCI 1.1 Tamarin theory (29 flags, 87 rules, 80 lemmas).
- `openid-4-verifiable-credential-issuance-1_1_commit-9115217.md` — Exact OpenID4VCI 1.1 Editor's Draft snapshot (`9115217`).
- `profiles.json` — Declarative definition of all 64 profiles, flags, target lemmas, and Stage-2 routing.
- `manifest.txt` — Complete index of all 1,929 machine-checked proof runs and outcomes.
- `toolchain.txt` — Prover/Maude versions, upstream release provenance, and SHA-256 checksums.
- `wellformedness/` — 64 clean Tamarin well-formedness logs (0 warnings/errors).
- `batches/` — 55 batched proof outputs (`result.spthy`, logs, `meta.json`).
- `runs/` — 238 individual trace-exported runs (`result.spthy`, `trace.dot`, `trace.json`, plus `injected.spthy` for the 70 kernel-checked guided proofs).
- `audit_v2.py`, `run_campaign.py`, `falsify_v2.py` — Standalone verification auditor, campaign runner, and Stage-2b guided search + batch kernel checker.

## License

Model, scripts, and verification artifacts are licensed under the [MIT License](LICENSE). The archived specification file `openid-4-verifiable-credential-issuance-1_1_commit-9115217.md` remains subject to its upstream OpenID Foundation draft terms.
