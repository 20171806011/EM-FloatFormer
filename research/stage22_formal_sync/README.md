# Stage 22 Cloud-CI Lean 4.36.0 Theorem Map, SSOT V3 & Static Axiom Auditor

Strictly additive pure-Python static tooling under `research/stage22_formal_sync/`. It **never** runs `lean`, `lake`, or `elan` locally, never calls network/GPU APIs, never modifies `scripts/ci/*`, and never modifies frozen `research/stage22_evidence/FORMAL_THEOREM_MAP.json` or any `.lean` file.

## Files

- `audit_lean_axioms_and_bv_decide.py`: Additive `--static-only` Python auditor scanning all Lean source files and JSON proof certificates across the repository; fails closed (`rc = 2`) on any `sorry`, `admit`, `axiom` (outside explicitly flagged HW whitelists), `bv_decide`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`, `implemented_by`, `unsafe`, `extern`, `opaque`, or any theorem axiom outside `{Classical.choice, Quot.sound, propext}`.
- `sync_formal_theorem_map_v3.py`: Dynamic SSOT generator replacing hardcoded `{177, 185, 193, 201}` across portfolio verifiers, anchoring hardware assumptions strictly post-namespace (`L2977`/`L3107`), and emitting D10/D12-scrubbed Paper A summaries for P04.
- `FORMAL_THEOREM_MAP_V3.json`: Dynamic SSOT snapshot recording **`193` approved E1 baseline** (`177` frozen 11-file baseline + `16` `Stage22_CFO_Unwrap.lean`, Run `50444329180`, Job `155647741376`, `stage22_cfo_unwrap_cert.json`) **plus `8` supplemental Cloud-CI-verified P04 declarations** (`Stage22_Stats_BnB_Proofs.lean`, Run `50456494325`: `4` evaluation-certification bridge theorems `P04-1..4` in Paper A Sec. 3.4 + `4` optimizer/gate micro-lemmas `P04-5..8` in Appendix B) = **`201` total verified public declarations** (`198` theorems, `1` lemma `T1b`, `2` demoted propositions; `456` private helper lemmas; `6` explicit hardware assumptions strictly excluded).
- `sync_formal_theorem_map_v2.py` & `FORMAL_THEOREM_MAP_V2.json`: Preserved intact for backward compatibility (`193` approved E1 baseline).
- `stage22_cfo_unwrap_cert.json`: Archived Cloud-CI kernel axiom certificate for `Stage22_CFO_Unwrap.lean` (`16` public declarations, 3-axiom whitelist).
- `tests/test_formal_sync.py` & `tests/test_audit_lean_and_v3_map.py`: Unit tests covering static `bv_decide`/`Lean.ofReduceBool`/`sorry`/axiom rejection, `193 + 8 = 201` SSOT split verification, fail-closed CI receipt gating, post-namespace HW assumption anchors, and D10/D12 summary scrub checks.
- `SHA256SUMS`: POSIX-sorted pure-LF SHA-256 manifest covering all files in `research/stage22_formal_sync/` (excluding `SHA256SUMS`).

## Provenance & Separated Counting Policy (Zero Count-Padding)

| Tier / Module | Files | Public Decls | Editorial Role Split | Private Helpers | Cloud-CI Run |
| :--- | ---: | ---: | :--- | ---: | :--- |
| Frozen 11-file baseline (`FORMAL_THEOREM_MAP.json`) | 11 | 177 | 176 thm, 0 lem, 1 prop (`22B-5`) | 345 | Archived baseline runs |
| `Stage22_CFO_Unwrap.lean` | 1 | +16 | 14 thm, 1 lem (`T1b`), 1 prop (`PROP1`) | +109 | Run `50444329180` / Job `155647741376` (`cert_verified=true`) |
| **Approved E1 Baseline Subtotal** | **12** | **193** | **190 thm, 1 lem, 2 prop** (`54` Paper A + `139` Companion) | **454** | — |
| `Stage22_Stats_BnB_Proofs.lean` (`P04-1..8`) | 1 | +8 | 8 thm (`4` Sec. 3.4 eval cert + `4` App. B micro-lemmas) | +2 | Run `50456494325` |
| **Total `VERIFIED_IN_CLOUD_CI` (V3 SSOT)** | **13** | **201** | **198 thm, 1 lem, 2 prop** (`62` Paper A + `139` Companion) | **456** | — |
| Explicit Hardware Assumptions (excl. `CRT >= 30 dB`) | — | (6) | **Excluded** from Lean total | — | Non-Lean modeling assumptions |

## Usage

```bash
# 1. Static-only Lean & JSON certificate audit (zero local Lean execution)
python -B research/stage22_formal_sync/audit_lean_axioms_and_bv_decide.py --static-only

# 2. Regenerate FORMAL_THEOREM_MAP_V3.json (193 approved E1 baseline + 8 P04 = 201)
python -B research/stage22_formal_sync/sync_formal_theorem_map_v3.py --use-canonical-verified-receipts

# 3. Run unit tests
python -B -m unittest -v research/stage22_formal_sync/tests/test_formal_sync.py research/stage22_formal_sync/tests/test_audit_lean_and_v3_map.py
```
