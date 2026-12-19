# Stage 22 Round-2 Disjoint Split Registry, Poison-Pill Suite & `compact63` Negative-Control Archive (`research/stage22_r2_audit`)

Self-contained zero-GPU audit package produced by `W10_Split_Registry_PoisonPill` (`EMFF-S22-R2-AUDIT-V1`). Does **not** modify frozen `research/stage22_evidence/`, `research/stage22_r2/`, `blind64`, or private escrow keys.

## Contents

- [`__init__.py`](__init__.py): Locked package constants, V2 domain prefixes, and harmonized Round-2 gate/GLRT thresholds (`H1`/`H3`/`H4`).
- [`build_split_registry_v2.py`](build_split_registry_v2.py) / [`SPLIT_REGISTRY_V2.json`](SPLIT_REGISTRY_V2.json): Hash-locks frozen `research/stage22_evidence/SPLIT_REGISTRY.json` (`35` legacy splits preserved verbatim; `stage22_blind64 = SEALED_UNTOUCHED`, `stage22_atomic_confirm32 = SPENT`) and registers 4 cryptographically disjoint Round-2 splits/reservations:
  - `stage22_1bt_pub128`: `n=128` primary + `ctrl_n=128` control root manifests on shared `base_split = "s22_1bt_pub128_v1"` (`0/128 -> 2.31%` 1s-95% CP UB).
  - `stage22_r2_atomic_confirm128`: `32`/class x `4` classes (`SIGN`, `AXIS_IM_PURE`, `PHASE_IM_PURE`, `JUMP_LOC`) = `128` roots across `8` balanced parity/loc strata (`16` roots/stratum, `k_mod2` and `option_rot` balanced).
  - `a_s2_val64`: `64` blind WSD branch-selection roots (`4` flows x `16`) disjoint from `dev_gate64` and `blind64`.
  - `stage22_blind128_v2`: Policy reservation ONLY (`MINT_ONLY_IF_V2_SUPERSEDES_V1`, `minted = false`, `root_ids = []`), strictly disjoint from V1 `blind64`.
- [`verify_splits_v2.py`](verify_splits_v2.py): Fail-closed verifier re-deriving every deterministic root ID and `manifest_sha256`, verifying stratum balances, legacy SHA-256 lock, `blind128_v2` unminted policy, and zero pairwise root-ID overlap across all splits.
- [`poison_pill_suite.py`](poison_pill_suite.py): Standalone **8-Fixture Fail-Closed Poison-Pill Gate Suite** (`P0-1`):
  1. `(strict=9/16, free=25/32)` -> `STOP_ADDRESS`
  2. `(strict=0/64, controls=OK)` -> `FAIL_GATE`
  3. `POWER_68 = 1` (with `twin_eq=True`) -> `FAIL_CONTROLS`
  4. Live `c63 A-S1` (`1/40`, `drop=-0.025`, `delta=-0.0015625`) -> `FORMAT_INIT_ONLY` + `VACUOUS_SIGNAL_BLIND`
  5. Swapped `root_id` between clean and degraded cells -> `AssertionError`
  6. Timed-out query -> scored as `0`, kept in denominator
  7. `legal_wrong_A` counterfactual suffix skip -> `FAIL_CAUSAL_CHAIN`
  8. Witness H / `1.15*pi` CFO burst -> `REJECTED_ADMISSION` under 4-part SNR-normalized GLRT gate (valid `0/5 dB` bursts `ADMITTED`)
- [`c63_negative_control_archive.py`](c63_negative_control_archive.py) / [`c63_negative_control_receipts/`](c63_negative_control_receipts/): Privacy-sanitized, history-stripped, finite JSON archive of live Colab L4 `c63_a_s1` (`1/40`, `drop=-0.025`, `1.393x` wall time, false-green `"PASS"` diagnosed) and `c63_a_d0r` (`B1=0/16`, `B_ABST=0/16`, `B2-jump=0/16`, `B2-comp=1/16`, `FREE=9/32`, `ERR_A=23/32`, `B|gold_A=32/32` proving the `CLEAN`-only `3:1` memorization loophole).
- [`tests/test_stage22_r2_audit.py`](tests/test_stage22_r2_audit.py): Pure-stdlib CPU unittest suite covering split verification, 8/8 poison pills, `c63` sanitized archive fidelity, privacy/non-finite rejection, and manifest hygiene.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted, pure-LF SHA-256 manifest covering every file in this package (excluding `SHA256SUMS` itself).

## Quick Verification

```bash
python -B research/stage22_r2_audit/build_split_registry_v2.py --check
python -B research/stage22_r2_audit/verify_splits_v2.py
python -B research/stage22_r2_audit/poison_pill_suite.py
python -B research/stage22_r2_audit/c63_negative_control_archive.py --check
python -B -m unittest -v research.stage22_r2_audit.tests.test_stage22_r2_audit
```
