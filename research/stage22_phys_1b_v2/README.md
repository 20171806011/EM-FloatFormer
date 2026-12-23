# Stage 22B v2 (`stage22_phys_1b_v2`): Hardened 1B-T Physical Frontend, GLRT Gate & `1B-T-HOL` Suite

Additive successor package to frozen `research/stage22_phys_1b/` implementing Round-3 Rulings **H1, D2-D4, D6, and D9** without modifying any historical directory.

## Package Layout

| File | Purpose |
|---|---|
| [`__init__.py`](__init__.py) | Locked v2 constants, Ruling H1 GLRT thresholds, E1 statistical parameters, and frontend rosters |
| [`frontend_1bt_v2.py`](frontend_1bt_v2.py) | 4-part SNR-normalized GLRT `MF` admission gate (Ruling H1), `Q4` deprecation guard, frozen `EM2 alpha=0.65` with raw-`G0` vs post-`EM2 G2` holonomy defect logging, all co-primary frontends (`T_ORACLE`, `T_EM2`, `T_EDGE`, `T_SINGER`, `T_RAW_F`, `T_B0_PHYS`, diagnostic `T_B0_PHYS_CAL`), Row 0 `solve_sealed_table_rule_host`, and decoupled pre-render `canonical_table_sha256` vs codec `rendered_prompt_sha256` |
| [`panels_1bt_hol.py`](panels_1bt_hol.py) | Shared-root `stage22_1bt_pub128` (`base_split = "s22_1bt_pub128_v1"` with paired `noise_unit` and `Fin 4` delta domain), `C3` triangle-cut and `POWER_OOD_PERTURB ([50, 9999])` transformers, plus the 4-subpanel `1B-T-HOL` double-dissociation suite (A: sparse fade, B: non-closed loop anomaly, C: un-sliced `q127` `3blk-QPSK CURVED(+)/(-)` + mean-iso-radial aux `FLAT(0) k=(4,5,29)`, D: `1.15*pi` / Witness H / Witness C admission rejection) |
| [`eval_1bt_frozen_host_v2.py`](eval_1bt_frozen_host_v2.py) | Fail-closed frozen-host evaluator (`ctrl_n = 128` / stress `N = 256`, `verify_parent_immutable = True`, `n_four_distinct_q == 1`, `C3` triangle-cut audit, `POWER_OOD_PERTURB`, `pr_semantic_state_differ_root`, Holm `K = 2` `1s@0.025`, `delta_min = +0.20`, `delta_NI = -0.05 pub128 / -0.08 blind64`, paired root-clustered bootstrap `10,000`, `--resume --jsonl-stream`, keyed 128-bit SplitMix/SipHash inner-loop cache digest + full CPU SHA-256 on seals/twins/frozen weights, batched `repeat_interleave.contiguous()` decode hook, and CPU `--mock` mode) |
| [`tests/test_stage22_phys_1b_v2.py`](tests/test_stage22_phys_1b_v2.py) | Single-threaded CPU `unittest` verification and hygiene suite |
| [`SHA256SUMS`](SHA256SUMS) | Pure-LF POSIX-sorted SHA-256 manifest of all package files |

## Key Fixes Over Frozen `research/stage22_phys_1b`

1. **Ruling H1 4-Part SNR-Normalized GLRT `MF` Gate:**
   - `|nu_hat| <= 0.05`
   - `|mf_b| >= 0.10` (plus `low_contrast_lt_0p15` warning telemetry)
   - `pilot_flatness_tmpl = min_t |p_tmpl[t]|^2 / mean_t |p_tmpl[t]|^2 >= 0.80` (rejects sparse/periodic pilots like Witness H)
   - `glrt_sec_peak <= max(0.25, 3.0 * sqrt((2*sigma2_hat + sigma2_hat^2) * ln(16*W) / W))` (accepts valid `0/5 dB` bursts where expected raw `R^2` is `0.250/0.577` while rejecting Witness C co-channel interferers)
   - Plus pre-residual same-branch alias peak check to reject Witness H even without a template.
2. **`Q4` Deprecation:** Raises `DeprecatedDerotatorError` unless `allow_deprecated_q4_diagnostic=True` is explicitly set.
3. **Frozen `EM2 alpha = 0.65` + Raw-`G0` Defect Readout:** Computes `detect_loop_defect` on raw `G0` and logs BOTH `raw_g0_max_defect` (`1.4142`) and `post_em2_g2_max_defect` (`0.3513`, honestly reporting `post_em2_g2_passes_0p5: false` under theoretical eigenvalue `lambda_EM2 = 0.157528`).
4. **Decoupled Cryptographic Seals:** `canonical_table_sha256` (pre-render canonical table) is strictly separated from codec `rendered_prompt_sha256` and `token_ids_sha256`.
5. **Fail-Closed Evaluator:** Enforces shared `base_split = "s22_1bt_pub128_v1"`, `root_id_core` and `aliases` equality, `ctrl_n = 128`, `strict_hits == 0`, checked `verify_parent_intact` return value, `POWER_OOD_PERTURB`, `C3` triangle-cut audit, `verify_parent_immutable = True`, frozen-weight SHA-256 start/end checks, and Row 0 `solve_sealed_table_rule_host` ceiling reporting.

## Verification

```bash
python -B -m unittest -v research.stage22_phys_1b_v2.tests.test_stage22_phys_1b_v2
python -B research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py --mock --n-roots 2 --ctrl-n 2 --panels B2_COMP,B2_NONDEG64 --frontends T_EM2,T_EDGE,T_B0_PHYS,T_B0_PHYS_CAL
```
