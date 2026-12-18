# Stage 22C (`stage22_bcont_1c`) — Pure Continuous `RND` Conditioning, 960-Param `3a-residual-orthogonal`, Symmetric Geometry & Early-Layer Probes

> **Spec ID**: `EMFF-S22C-BCONT-1C-V1`  
> **Domain Prefix**: `EMFF_STAGE22_BCONT_1C_V1` (strictly disjoint from Stage 20 `EMFF_STAGE20_RCG_RND_V1`)  
> **Host**: Frozen `Qwen/Qwen3.5-4B` (`851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`, BF16, `TF32=False`, explicit SDPA, `enable_thinking=False`, `embed_c = 0.6592190364684776`, 8-layer full-attention prefix-latched LoRA `3,145,728` params)  
> **Status**: `CPU_AND_MOCK_E2E_VERIFIED / L4_BF16_READY`

## Regime Distinction & Arm Matrix (`3b` Permanently Omitted)

| Arm | Regime | Frontend Variant | Trainable Frontend Params | Pool | Schedule | Pair Exposures |
| --- | --- | --- | ---: | --- | --- | ---: |
| `C1` | **`B-Cont-Fixed`** | `rnd_raw` | `0` | `train_256` (`1,024` pairs) | `2` epochs (`256` steps) | `2,048` |
| `C2` | **`B-Cont-Fixed`** | `rnd_bal_strong` | `0` | `train_256` (`1,024` pairs) | `2` epochs (`256` steps) | `2,048` |
| `C3` | **`B-Cont-Fixed`** | `rnd_bal_strong` | `0` | `train_256` (`1,024` pairs) | `4` epochs (`512` steps) | `4,096` |
| `C4` | **`B-Cont-Fixed`** | `rnd_bal_strong` | `0` | `train_512` (`2,048` pairs) | `2` epochs (`512` steps) | `4,096` |
| `C5` | **`B-Cont-Adapt`** | `rnd_bal_3a_orth` | **`960`** (`W [40, 24]`, no bias, `W_init=0`) | `train_256` (`1,024` pairs) | `2` epochs (`256` steps) | `2,048` |

- `C1`, `C2`, and `C5` consume the exact same `train_256` roots, identical step-by-step pair order (`ordered_pair_ids_sha256`), identical LoRA initialization (`init_seed = 22100`), and identical `CE + 0.25 margin-softplus` + `max_grad_norm = 1.0`.
- `C3` and `C4` match at exact `4,096` pair exposures (`256/class x 4 epochs` vs `512/class x 2 epochs`).
- `3b` (Layers 0–2 LoRA) is permanently omitted and fail-closed rejected.

## Package Modules

- [`__init__.py`](__init__.py) — Locked constants (`S22C_SPEC_ID`, `S22C_DOMAIN_PREFIX`, `S22C_BAL_STRONG_DIAG`, `S22C_PHASE_MASK_24`, `S22C_3A_ORTH_PARAM_COUNT = 960`, `S22C_ARM_SPECS`, forbidden `3b` guard).
- [`frontend_s22c.py`](frontend_s22c.py) — Explicit CPU orthogonality audit (`Q_24^T Q_24 = I_24`, `U^T U = I_40`, `Q_24^T U = 0 <= 1e-5` on thin-QR `Q_64` `seed=19201`), `rnd_raw`, `rnd_bal_strong` (`D = diag(anchor=1.0 [0:2], struct=0.65 [2:17], power=1.0 [17:20], phase=2.0 [20:24])`), and `rnd_bal_3a_orth` (`x'_i = x_i^{RND,bal} + m_i U W P_phi D z_i` with `P_phi` masking strictly `cols 20:24` so `POWER_68 == NULL_68 == TEXT_STRUCT == 0.0` and pure-text `m_i == 0` bypass is `0.0`).
- [`geometry_audit_1c.py`](geometry_audit_1c.py) — Full CPU BF16 (`H=2560`, `c=0.6592190364684776`) symmetric geometry audit across `SameAddress_DifferentPhase` (`B1`, `B_ABST`, `B2-jump`, `B2-comp`) and `DifferentAddress_SamePhase` (`shared_endpoint` and `disjoint_endpoints`), verifying `cos(z_+, z_-) = 1 - 2 f_h`, post-RMSNorm vector stats, blind-anchor recovery (`<= 0.05`), and `3a-residual-orthogonal` post-perturbation `Q_24` readback & zero-control invariants.
- [`data_s22c.py`](data_s22c.py) — Disjoint public SHA-256 PCG64 splits (`train_256` ⊂ `train_512`, `atomic_fit_fixed`, `atomic_dev32`, `atomic_confirm32`, `probe_train`, `probe_test`, `geom_audit`, plus Stage 20B historical `diag_atomic_val` regression compatibility), matched arm queues, and deterministic anti-shortcut/equivariance builders (`matched_signal_shuffle`, `alias_equivariance`, `option_remap_equivariance`).
- [`early_layer_probe_1c.py`](early_layer_probe_1c.py) — Purely offline linear probe battery over `(Z, X, h0, h1, h2, h3)` (CPU FP64 ridge, train-only centering/RMS scaling) predicting `atomic_physical_state`, `slot`, `directed_edge`, `phase_class`, and `counterfactual_flip`.
- [`stage22c_runner.py`](stage22c_runner.py) — Self-contained CLI (`preflight`, `smoke`, `run_c1`, `run_c2`, `run_c3`, `run_c4`, `run_c5`, `run_early_probes`) with `--mock` CPU E2E and L4 BF16 execution, flushed per-step JSONL telemetry (`grad_norm_preclip`, `grad_norm_postclip`, `optimizer_update_norm`, `per_task_ce`, `per_task_margin`), periodic `atomic_fit_fixed` vs `atomic_dev32` trajectory, verified atomic checkpoints, and full anti-shortcut/equivariance evaluation.
- [`results/stage22c_geometry_audit.json`](results/stage22c_geometry_audit.json) — Real CPU BF16 (`H=2560`) geometry audit artifact.
- [`tests/test_stage22_bcont_1c.py`](tests/test_stage22_bcont_1c.py) — Comprehensive unit & `--mock` E2E test suite (`8/8` tests).

## Real CPU BF16 Geometry Audit Highlights (`H = 2560`, `c = 0.6592190364684776`)

From [`results/stage22c_geometry_audit.json`](results/stage22c_geometry_audit.json) (`passed = true`):

- **Subspace orthogonality (`Q_64`, `seed=19201`)**: `max|Q_24^T Q_24 - I_24| = 2.38e-7`, `max|U^T U - I_40| = 3.58e-7`, `max|Q_24^T U| = 3.35e-8` (all `<= 1e-5`).
- **Exact cosine identity (`|cos(z_+, z_-) - (1 - 2 f_h)|`)**: max abs error `1.81e-7` (`SameAddress_DifferentPhase`, `272` pairs) and `2.43e-7` (`DifferentAddress_SamePhase`, `840` pairs).
- **`SameAddress_DifferentPhase` (`B1`, `B_ABST`, `B2-jump`, `B2-comp`)**:
  - `rnd_raw`: mean BF16 L2 `0.498`, min `0.459`, mean `f_h = 0.146`, mean cos `+0.708` (`B1` cos `+0.505`).
  - `rnd_bal_strong`: mean BF16 L2 `0.843` (**`1.692x` gain**), min `0.776` (post-RMSNorm min `59.37`), mean `f_h = 0.418` (**`2.864x` gain**), mean cos `+0.164` (`B1` cos **`-0.419`**, `B_ABST` cos **`-0.185`**).
- **`DifferentAddress_SamePhase` (structural shrinkage check)**:
  - `rnd_raw`: mean BF16 L2 `0.533` (`shared_endpoint = 0.510`, `disjoint = 0.625`), min `0.498` (post-RMSNorm min `38.13`).
  - `rnd_bal_strong`: mean BF16 L2 `0.292` (`shared_endpoint = 0.280`, `disjoint = 0.343`, **`0.548x` shrinkage**), min `0.262` (post-RMSNorm min `20.05` — cleanly separated).
- **Blind-anchor BF16 recovery & negative controls**: `rnd_raw` max err `0.000473 <= 0.05`, `rnd_bal_strong` max err `0.000725 <= 0.05` (`96/96` dual-oracle O2 re-decode), `POWER_68 == NULL_68 == TEXT_STRUCT == 0.0`.
- **`3a-residual-orthogonal` (`960` FP32 params)**: `W=0` diff `0.0` (BF16 bytes identical to `rnd_bal_strong`); under `sigma=0.05`/`0.25` perturbations, FP32 `Q_24` readback err `<= 8.94e-8`, BF16 `Q_24` readback err `<= 0.000207`, blind-anchor recovery `<= 0.00178 <= 0.05` (`24/24` O2 re-decode), `POWER_68 == NULL_68 == TEXT_STRUCT == 0.0`, pure-text bypass `0.0`.

## Verification & Usage Commands

```bash
# Re-run CPU BF16 geometry audit (H=2560)
python -B -m research.stage22_bcont_1c.geometry_audit_1c

# Run full CPU unit & --mock E2E test suite
python -B -m unittest -v research.stage22_bcont_1c.tests.test_stage22_bcont_1c

# Verify repository manifests and hygiene
python -B scripts/ci/verify_manifests_and_hygiene.py

# Example L4 BF16 runner commands
python -B -m research.stage22_bcont_1c.stage22c_runner preflight --out-dir /tmp/s22c_out
python -B -m research.stage22_bcont_1c.stage22c_runner smoke --out-dir /tmp/s22c_out --device cuda --dtype bfloat16
python -B -m research.stage22_bcont_1c.stage22c_runner run_c1 --out-dir /tmp/s22c_out --device cuda --dtype bfloat16
python -B -m research.stage22_bcont_1c.stage22c_runner run_c2 --out-dir /tmp/s22c_out --device cuda --dtype bfloat16
python -B -m research.stage22_bcont_1c.stage22c_runner run_c3 --out-dir /tmp/s22c_out --device cuda --dtype bfloat16
python -B -m research.stage22_bcont_1c.stage22c_runner run_c4 --out-dir /tmp/s22c_out --device cuda --dtype bfloat16
python -B -m research.stage22_bcont_1c.stage22c_runner run_c5 --out-dir /tmp/s22c_out --device cuda --dtype bfloat16
python -B -m research.stage22_bcont_1c.stage22c_runner run_early_probes --out-dir /tmp/s22c_out --device cuda --dtype bfloat16 --frontend rnd_bal_strong
```
