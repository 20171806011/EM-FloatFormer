# `research/stage22_e1_hydrator`

Post-Q5 Checkpoint E1 Six-Package Assembler and Synthetic One-Shot Blind Scorer Dry-Run Harness for Stage 22 Round 2 (Dot2API #58 + #59 rulings).

## Modules

- `__init__.py` — Locked E1 constants, schema tags, pure-LF atomic writers, strict finite/unique-key JSON loader, and SHA-256 helpers.
- `one_shot_blind_dryrun.py` — Isolated synthetic mock dry-run proving:
  1. Valid first shot succeeds once under permanent atomic `O_CREAT | O_EXCL` lock (`shot_count == 1`).
  2. Second-shot replay against the consumed lock fails closed with `HOLD_E1` (`SECOND_SHOT_FORBIDDEN`, `rescore_executed=False`).
  3. Tampering with a single byte of the mock sealed bundle fails closed with `HOLD_E1` (`SEAL_TAMPER_DETECTED`).
  4. Missing any required synthetic item fails closed with `HOLD_E1` (`MISSING_ITEM_HOLD`, full denominator preserved).
  5. Post-lock gate mutation fails closed with `HOLD_E1` (`GATE_MUTATION_FORBIDDEN`).
  Never accesses real `stage22_blind64` and never mints `stage22_blind128_v2`.
- `hydrate_e1_sixpack.py` — CLI assembler validating all six packages (`E1-1..E1-6`) fail-closed:
  - `E1-1`: `R2_GATE_TICKET_V2.json`, live 8 poison pills (`0` downstream tickets), and live non-mock `q0_receipt.json` integrity (sign-probe-only flagged honestly as diagnostic only).
  - `E1-2`: `SPLIT_REGISTRY_V2.json` via `verify_split_registry_v2` (`0` overlaps, `stage22_blind64 == SEALED_UNTOUCHED`, `stage22_atomic_confirm32 == SPENT`, `stage22_blind128_v2` unminted, `stage19_eng8` regression-only).
  - `E1-3`: Live non-mock `q1` loaded-host 6-criterion cert (`host_model_verified=True`), `q2` diagnostic anchor (not Q3 init), `q3` 3-seed raw `root x seed x view` records + `q12_b_condition_audit` + independent `T12` + `POWER=0/64+` + `NULL=0/64+`, and `q4` 3-layer dual `T_ORACLE` + `champion_lineage_ticket` (zero cross-codec fallback, `alpha63` banned).
  - `E1-4`: Live non-mock `q5` `pub128` (`ctrl_n>=128`, `k_any_false_admission_or_leak_events==0`, exact CP 1s95 UB), frozen-host `1B-T-HOL` (`host_evaluated=True`, `is_mock_host=False`, no bool-to-p fabrication), certified BnB `exact_unconditional` (`certified_global_supremum=True`, `+0.20 / -0.05`), Row-0 `RuleHost`, and repo `glrt_calibration_table.json`.
  - `E1-5`: Cloud Lean Run `50444329180` cert (`177 + 16 = 193`, role split `190/1/2`, excluding `6` hardware assumptions, LF-normalized cert SHA-256 parity), verifier v3.1 status, and honest `PB-v2` real-RF tag (`CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY`).
  - `E1-6`: Synthetic one-shot blind scorer dry-run receipt (`ran_on_real_blind64=False`, `blind64_status=SEALED_UNTOUCHED`, `blind128_v2_minted=False`).

## CLI Usage

```bash
# Run isolated synthetic mock dry-run
python -B research/stage22_e1_hydrator/one_shot_blind_dryrun.py --out-dir <dryrun_dir>

# Assemble and audit Checkpoint E1 six-pack dossier
python -B research/stage22_e1_hydrator/hydrate_e1_sixpack.py \
  --waveb-dir <waveb_dir> \
  --out-dir <out_dir> \
  [--allow-hold]
```

Without `--allow-hold`, exit code is `0` iff verdict is `READY_FOR_E1_SIGNOFF`, else `2` (emitting `HOLD_E1` with the exact missing-evidence table). With `--allow-hold`, the CLI exits `0` while still strictly recording `HOLD_E1` whenever any requirement is missing or defective.

## Invariants

- Unconditionally outputs `blind64_status = "SEALED_UNTOUCHED"` and `blind128_v2_minted = false`.
- All written files are UTF-8 without BOM, pure LF, finite JSON, with zero host paths, usernames, or emails.
- Never invokes local Lean (`lean`, `lake`, `elan`), GPU, or network services.
