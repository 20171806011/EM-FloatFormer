# Stage 7: Feedback-Driven Weight Calibration — Lean 4 Formalization, Phase I CPU & Phase II GPU (4B/9B/27B)

This directory contains the complete mathematical theory, machine-checked **Lean 4.36.0 + Mathlib4** formalization (`12,027` lines, `26` root theorems, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only), pre-registered pure-CPU (`$0` GPU) Phase I empirical suite, and complete zero-host-backprop Phase II GPU frozen-tap results across **`Qwen3.5-4B (BF16)`**, **`Qwen3.5-9B (Mixed-NF4)`**, and **`Qwen3.8-27B (Mixed-NF4)`** in `EM-FloatFormer`.

Building directly on Stage 3–6 findings (`research/matched_cache`, `research/stage4_math_and_design/STAGE6_MATH_CONJECTURES_AND_PROOFS.md`), Stage 7 establishes the exact mathematical laws governing how low-bit cache summaries guide active feedback probes to calibrate unknown receiver/channel weights—and defines a zero-host-backprop frozen-tap protocol for evaluating open-source LLMs (4B / 9B / 27B Mixed-NF4) under scarce GPU budgets.

## Summary Status

| Component | Scope | Verdict | Key Metric / Evidence |
| :--- | :--- | :--- | :--- |
| **Lean 4.36.0 Kernel Proof** | 4 modules (`12,027` lines, 26 root theorems) | **VERIFIED** | `0` warnings, `0` `sorry`/`admit`/`native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, `101.85s` cold audit |
| **Phase I — E1a / E1b / E1c / E2** | Pre-registered CPU suite (`N=32,768` / `6,561` kernels / `65,536` batches / `1,048,576` blocks) | **33 / 33 PASS** | `0 FAIL`, `0 INCONCLUSIVE` (`19.61s` CPU) |
| **Phase I — E3 (Locked `N=65,536`)** | Frozen Stage 3 6-encoder $C_4$ bridge × 4 conditions (`C1`, `C2`, `C5_0dB`, `C5_6dB`) | **159 PASS / 0 FAIL / 53 INCONCLUSIVE** | `max\|BER-pred\|=0.00406`, `max\|MSE-pred\|=0.00102`; all 5 physical/learned encoders pass `+0.005` BER gate (`+4.5` to `+12.4 pp`); `hand_b8` passes full primary checklist incl. zero-SER TOST in all 4 conditions |
| **Phase I — E3 (4× Power Audit)** | Disjoint fresh seeds, `N_cal_est=N_test=262,144`, identical formulas & tolerances | **212 / 212 PASS** | `0 FAIL`, `0 INCONCLUSIVE` (`16.96s` CPU); confirms the 53 locked `INCONCLUSIVE` cells were conservative Bonferroni/Bernstein CI-radius power deficits, not model bias |
| **Phase II — Step 1 (`Qwen3.5-4B BF16`)** | Zero-host-backprop frozen taps on L4 (`6.6 min`), `L8_last_prose` linear probe | **STEP 1 & 2 GATES PASS** | Real Stage 6 menu Guided **`0.2246 / 89.26%`** vs strongest blind `0.5445 / 66.41%` (**`+0.3199 nat`**, **`+22.85 pp`**); 16-bit beats 4-bit zero-pad by `+0.1008 nat` |
| **Phase II — Step 2 (`Qwen3.5-9B Mixed-NF4`)** | Zero-host-backprop frozen taps on L4 (`9.5 min`), W4 NF4 audit PASS | **STEP 1 & 2 GATES PASS** | Real Stage 6 menu Guided **`0.3058 / 86.13%`** vs strongest blind `0.5576 / 65.82%` (**`+0.2518 nat`**, **`+20.31 pp`**); 16-bit beats 4-bit zero-pad by `+0.0578 nat` |
| **Phase II — Step 3 (`Qwen3.8-27B Mixed-NF4`)** | Bit-exact 2-bank frozen taps on L4 (`28.7 min`, `1.36` CU), W4 NF4 audit PASS (`192` MLP NF4, `0` forbidden), bit-exact `0.0` err | **STEP 1 & 2 GATES PASS** | Real Stage 6 menu Guided **`0.2117 / 89.26%`** vs strongest blind `0.5394 / 67.77%` (**`+0.3278 nat`**, **`+21.48 pp`**); 16-bit beats 4-bit zero-pad by **`+0.1292 nat`**; `L16` `79.5%` vs `L64` `13.3%` |

## Directory Structure

```text
research/stage7_feedback_weighting/
├── README.md                          # Overview and reproducibility commands
├── THEORY.md                          # Theorems 1-4 (with S1/S2/S3 & E2) + Lean 4 theorem map
├── PROTOCOL.md                        # Locked Phase I (CPU) & Phase II (GPU) pre-registration contract
├── REPORT.md                          # Full Lean 4 audit + Phase I empirical report & diagnostics
├── MANIFEST.sha256                    # SHA-256 checksums for all Stage 7 deliverables
├── lean4/
│   ├── verify_stage7.ps1              # Portable Lean 4.36.0 audit runner
│   └── Stage7/
│       ├── TriangularGaussian.lean    # 3,578 lines — Borel triangular pushforward & adaptive risk split (4 theorems)
│       ├── RankTraceBatch.lean        # 4,953 lines — Equal-diagonalization, water-filling, S1/S2 bounds (8 theorems)
│       ├── BinaryCache.lean           #   723 lines — All-randomized 1-bit Bessel envelope & phase transition (6 theorems)
│       └── QuarterTurnLeak.lean       # 2,773 lines — C4 Gray-bit bridge, Blackwell garbling & E2 mirror witness (8 theorems)
└── phase1_cpu/
    ├── stats_contract.py              # Exact Clopper-Pearson, Empirical Bernstein, TOST, certified F(s)
    ├── test_phase1_invariants.py      # Algebraic & statistical self-tests
    ├── run_e1_e2.py                   # Locked pre-registered E1a / E1b / E1c / E2 runner
    ├── run_e3_stage3.py               # Locked pre-registered E3 frozen Stage 3 6-encoder runner
    ├── run_e3_power_audit.py          # Disjoint-seed 4x-N sensitivity power audit for E3
    └── results/
        ├── phase1_e1_e2.json          # Formal pre-registered E1a/E1b/E1c/E2 results (33/33 PASS)
        ├── phase1_e3_stage3.json      # Formal pre-registered E3 results (159 PASS / 0 FAIL / 53 INCONCLUSIVE)
        └── phase1_e3_power_audit.json # Disjoint-seed 4x-N power audit results (212/212 PASS)
└── phase2_gpu/
    ├── run_phase2_taps.py             # Zero-host-backprop frozen-tap extractor & CPU 3-tier/Stage-6 evaluator (4B/9B/27B)
    ├── run_27b_2bank_l4.py            # Bit-exact 2-bank layer-streamed 27B Mixed-NF4 runner (max_abs_err=0.0 on 22 GiB L4)
    ├── stage7_bridge_worker.py        # Google Drive bidirectional bridge worker (optional fallback)
    ├── stage7_colab.ipynb             # Colab GPU notebook
    └── results/
        ├── stage7_phase2_4b_bf16_results.json       # Step 1: Qwen3.5-4B BF16 (PASS)
        ├── stage7_phase2_9b_mixed_nf4_results.json  # Step 2: Qwen3.5-9B Mixed-NF4 (PASS)
        └── stage7_phase2_27b_mixed_nf4_results.json # Step 3: Qwen3.8-27B Mixed-NF4 (PASS)
```

## Reproducibility

### 1. Lean 4.36.0 + Mathlib4 Verification

Requires `leanprover/lean4:v4.36.0` with a pre-built Mathlib4 cache (`verify.ps1` / `lake env lean`):

```powershell
powershell -ExecutionPolicy Bypass -File research\stage7_feedback_weighting\lean4\verify_stage7.ps1 -LabRoot C:\lean4\math_lab
```

### 2. Phase I Pure-CPU Verification (`$0` GPU)

Requires Python 3.10+ with `numpy` and `scipy`:

```bash
python research/stage7_feedback_weighting/phase1_cpu/test_phase1_invariants.py
python research/stage7_feedback_weighting/phase1_cpu/run_e1_e2.py --out research/stage7_feedback_weighting/phase1_cpu/results/phase1_e1_e2.json
python research/stage7_feedback_weighting/phase1_cpu/run_e3_stage3.py --out research/stage7_feedback_weighting/phase1_cpu/results/phase1_e3_stage3.json
python research/stage7_feedback_weighting/phase1_cpu/run_e3_power_audit.py
```
