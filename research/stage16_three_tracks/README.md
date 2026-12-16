# Stage 16 Three-Track Execution Package

Stage 16 implements the joint three-track research and engineering program following the Stage 15 rectification (`research/stage15_track_ca/`):

1. **Track 1 (`track1_frozen_hosts/`)**: 3-column frozen host evaluation (`Qwen/Qwen2.5-0.5B-Instruct`, `Qwen/Qwen2.5-3B-Instruct`, `Qwen/Qwen3.5-4B`) over shared 307D physical coordinates and fixed-seed nested orthogonal lifts, preceded by independent Gate 0a/0b/0c text/numeric controls and segregated Gate 0d external readout bridges.
2. **Track 2 (`track2_stage3b_bridge/`)**: Stage 3B strict `raw-only` 68-token frontend (`64 x 128`-sample raw blocks + `4` constant data-free metadata tokens), self-consistent 3-burst phase ring panel (`{0, +/-pi/2, pi}` plus segregated `pi`-abstention control), and equal-parameter `307D` rank-32 residual bridge (`19,648` FP32 parameters, invariant across host widths `H in {896, 2048, 2560}`) with paired `StaticSoftTokens307` arm and true causal swap audits.
3. **Track 3 (`track3_lv5_isolated/`)**: LV5 4-process OS-isolated architecture (`proc_tx_truth`, `proc_phase1_seal`, `proc_phase2_decision`, `proc_audit_scorer`) with per-root ACK chains, 6 fail-closed fault-injection audits, SDR driver interfaces (`SimulatedCoaxSDRDriver`, `PlutoSDRDriver`, `USRPSDRDriver`), and calibrated high-power formal bench (`q in {0.02, 0.10, 0.25}` at `p_old = 0.10`, `N = 4,000` independent mother roots per regime).
4. **Model Ops & Colab BF16 Orchestration (`ops_models/`)**: Pinned HuggingFace manifests and exact SHA-256 digests, fail-closed HuggingFace/ModelScope verified fetcher (zero symlinks), CPU vs. Colab BF16 feasibility planner, and zero-leak Colab BF16 launcher (`EXIT_BF16_UNAVAILABLE = 75`, zero T4 FP16 fallback).

---

## Package Structure

- **Package root**: [`__init__.py`](__init__.py), [`SHA256SUMS`](SHA256SUMS)
- **Track 1 (`track1_frozen_hosts/`)**:
  - [`track1_frozen_hosts/__init__.py`](track1_frozen_hosts/__init__.py)
  - [`track1_frozen_hosts/host_adapter.py`](track1_frozen_hosts/host_adapter.py) — explicit `Qwen3_5ForConditionalGeneration` loader for Column C (`enable_thinking=False`, zero `<think>` token leakage check, explicit 2D `position_ids`, context-aware choice-token BPE guard, full-tensor byte-by-byte SHA-256 weight-freeze proof)
  - [`track1_frozen_hosts/nested_lift.py`](track1_frozen_hosts/nested_lift.py) — shared `307D` nested Householder QR lift (`seed=16101/16201/16301`), `beta_H` scale calibration (`native_embed_rms` + `native_embed_mean_l2_norm` diagnostic), analytical left-inverse witness
  - [`track1_frozen_hosts/text_gates.py`](track1_frozen_hosts/text_gates.py) — disjoint `SEED_TRACK1_TEXT_CALIB = 1661000`, `SEED_TRACK1_ICL_CALIB = 1662000`, `SEED_TRACK1_BLIND_MAIN = 1663000`, Gate 0a/0b/0c/0d evaluators
  - [`track1_frozen_hosts/paired_stats.py`](track1_frozen_hosts/paired_stats.py) — dynamic exact binomial thresholds (`compute_binomial_thresholds`), paired `2x2` McNemar test, Holm-Bonferroni adjustment, and admission logic
  - [`track1_frozen_hosts/track1_runner.py`](track1_frozen_hosts/track1_runner.py) — end-to-end 3-column frozen host evaluation CLI
- **Track 2 (`track2_stage3b_bridge/`)**:
  - [`track2_stage3b_bridge/__init__.py`](track2_stage3b_bridge/__init__.py)
  - [`track2_stage3b_bridge/raw_only_frontend.py`](track2_stage3b_bridge/raw_only_frontend.py) — strict `68`-token `raw-only` frontend with zero STFT cross-page leakage
  - [`track2_stage3b_bridge/phase_ring_panel.py`](track2_stage3b_bridge/phase_ring_panel.py) — self-consistent 3-burst phase ring generator (`384` fit / `128` calib / `64` unseen-spacing blind)
  - [`track2_stage3b_bridge/residual_bridge_307.py`](track2_stage3b_bridge/residual_bridge_307.py) — `SharedRank32ResidualBridge307` (`19,648` params), `StaticSoftTokens307` (`2,456` params), pure-text bitwise bypass verification
  - [`track2_stage3b_bridge/stage3b_trainer_eval.py`](track2_stage3b_bridge/stage3b_trainer_eval.py) — Stage 3B trainer, controls (`power_only`, frozen host, zero/random local bridge, isolated oracle), and true causal swaps
- **Track 3 (`track3_lv5_isolated/`)**:
  - [`track3_lv5_isolated/__init__.py`](track3_lv5_isolated/__init__.py)
  - [`track3_lv5_isolated/ipc_contracts.py`](track3_lv5_isolated/ipc_contracts.py) — per-arm path guards and CRC32 + SHA-256 ACK chain records
  - [`track3_lv5_isolated/proc_tx_truth.py`](track3_lv5_isolated/proc_tx_truth.py), [`track3_lv5_isolated/proc_phase1_seal.py`](track3_lv5_isolated/proc_phase1_seal.py), [`track3_lv5_isolated/proc_phase2_decision.py`](track3_lv5_isolated/proc_phase2_decision.py), [`track3_lv5_isolated/proc_audit_scorer.py`](track3_lv5_isolated/proc_audit_scorer.py) — 4 independent OS subprocess entrypoints
  - [`track3_lv5_isolated/orchestrator.py`](track3_lv5_isolated/orchestrator.py) — real `subprocess.run` 4-process coordinator
  - [`track3_lv5_isolated/fault_injection_audit.py`](track3_lv5_isolated/fault_injection_audit.py) — 6 adversarial fault-injection checks
  - [`track3_lv5_isolated/sdr_driver.py`](track3_lv5_isolated/sdr_driver.py) — `SDRHardwareDriver` protocol, `SimulatedCoaxSDRDriver`, and `PlutoSDRDriver` / `USRPSDRDriver` probe stubs (`NO_HARDWARE_SDR_ATTACHED` when absent)
  - [`track3_lv5_isolated/hw_bench_protocol.py`](track3_lv5_isolated/hw_bench_protocol.py) — Stage 1 calibration (`n_calib = 400`) + Stage 2 formal bench (`N = 4,000` per regime)
- **Model Ops & Colab (`ops_models/`)**:
  - [`ops_models/__init__.py`](ops_models/__init__.py)
  - [`ops_models/model_manifest.py`](ops_models/model_manifest.py) — pinned HF manifests (`A`: `Qwen/Qwen2.5-0.5B-Instruct`, `B`: `Qwen/Qwen2.5-3B-Instruct`, `C`: `Qwen/Qwen3.5-4B`)
  - [`ops_models/verified_fetcher.py`](ops_models/verified_fetcher.py) — HF primary + ModelScope mirror verified fetcher (zero symlinks)
  - [`ops_models/feasibility_plan.py`](ops_models/feasibility_plan.py) — CPU vs. Colab BF16 GPU hardware feasibility report
  - [`ops_models/colab_three_tracks_launcher.py`](ops_models/colab_three_tracks_launcher.py) — Colab BF16 GPU launcher (`--dry-run`, `--stage-bundle-only`, `--mode track1|track2|all`)
  - [`ops_models/stage16_three_tracks_colab.ipynb`](ops_models/stage16_three_tracks_colab.ipynb) — self-contained Colab BF16 GPU execution notebook (`A100/L4/H100/G4`, zero T4 FP16 fallback)
- **Tests (`tests/`)**:
  - [`tests/test_track1_frozen_hosts.py`](tests/test_track1_frozen_hosts.py)
  - [`tests/test_track2_stage3b.py`](tests/test_track2_stage3b.py)
  - [`tests/test_track3_lv5_isolated.py`](tests/test_track3_lv5_isolated.py)
  - [`tests/test_ops_models.py`](tests/test_ops_models.py)
  - [`tests/test_acceptance_contract.py`](tests/test_acceptance_contract.py)

---

## Verified Live & Offline Results

### 1. Track 1 Column A (`Qwen/Qwen2.5-0.5B-Instruct`, Local CPU FP32)
Recorded in [`results/track1_colA_0p5b_cpu.json`](results/track1_colA_0p5b_cpu.json) (`n = 32` new blind roots `SEED_TRACK1_BLIND_MAIN = 1663000`, `128` isolated per-query prefills per arm, `908.81s` wall time, `weights_byte_unchanged = True`):
- **Gate 0a (Direct Physical Relation)**: `32/32` strict roots (`128/128` queries).
- **Gate 0b (Text Numeric `Im(<A, B>)`)**: `0/32` strict roots (`96/128` queries; fails `k_pass = 30`), so `text_and_interface_admitted = False`.
- **Gate 0c (Uninformative Bias Control)**: `0/32` strict roots (`65/128`, `127/128` predicted `A`).
- **Gate 0d (External Readout Bridge, `is_native_iq_score = False`)**: `0d_numeric = 0/32`, `0d_semantic = 32/32`.
- **Gate 1 / Gate 2 Signal & Analytical Witnesses**: `raw_witness_ok = 32/32`, `proj_witness_ok = 32/32`, `power_clean = True`.
- **Gate 3 Frozen Blind (`full` I/Q vs `power_only`)**: `primary_strict = 0/32` (`64/128` queries, constant `pred_B = 128`) and `power_only = 0/32` (`64/128` queries, `pred_B = 128`); `paired_verdict.verdict = "FROZEN_ZERO_SHOT_NO_PHASE_READOUT"`.

### 2. Track 1 Live Three-Column BF16 GPU Results (`NVIDIA A100-SXM4-40GB`, `A=0.5B`, `B=3B`, `C=Qwen3.5-4B`)
Recorded in [`results/colab_bf16/track1_3col_bf16.json`](results/colab_bf16/track1_3col_bf16.json) and [`results/colab_bf16/gpu_env.json`](results/colab_bf16/gpu_env.json) (`NVIDIA A100-SXM4-40GB`, `39.49 GB` VRAM, `torch 2.14.1+cu130`, CUDA `13.0`, TF32 disabled, `n = 32` new blind roots `SEED_TRACK1_BLIND_MAIN = 1663000`, `723.67s` total wall time, all three hosts `weights_byte_unchanged = True`, `0` `<think>` token leaks):

| Column | Host (`H`, `L`) | Gate 0a (Text Direct) | Gate 0b (Text Numeric `Im`) | Gate 0d Numeric (`is_native=False`) | Raw / Proj Witness & `power_only` Exact Bytes | Last-Layer L2 Diff (`full` vs `power_only`) | Admitted (`0a&0b&I/F`) | Zero-Shot Blind `full` (`power_only`) | Separate 2-Shot ICL `full` (`power_only`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **A** | `Qwen2.5-0.5B-Instruct` (`896`, `24`) | `32/32` (`+6.57`) | `0/32` (`94/128`) | `0/32` (`95/128`) | `32/32` / `32/32` / `64/64` | `L23 = 10.82` (`0.0`) | `False` (`0b` fail) | `0/32` (`0/32`) | `0/32` (`0/32`) |
| **B** | `Qwen2.5-3B-Instruct` (`2048`, `36`) | `27/32` (forced `32/32`, `5` invalid) | **`32/32`** (`+38.81`) | **`32/32`** (`+39.22`) | `32/32` / `32/32` / `64/64` | `L35 = 4.21` (`0.0`) | `False` (`0a < 30`) | `0/32` (`0/32`) | `0/32` (`0/32`) |
| **C** | `Qwen3.5-4B` (`2560`, `32`, `enable_thinking=False`) | **`32/32`** (`+7.93`) | **`32/32`** (`+5.50`) | **`32/32`** (`+6.43`) | `32/32` / `32/32` / `64/64` | `L31 = 11.57` (`0.0`) | **`True`** | `0/32` (`0/32`) | `2/32` (forced `0/32`, `65/128`; `power_only 0/32`) |

- **Beta-Sensitivity Diagnostic (`native_embed_mean_l2_norm`)**: All three columns remain `0/32` (`full` and `power_only`) while retaining `32/32` analytical inverse witnesses (`beta_H = 0.453 / 1.089 / 0.656`).
- **Paired Statistical Verdict**: `paired_verdict.verdict = "TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY"` (`net_win = 0` across `A vs B`, `A vs C`, `B vs C`; Holm-adjusted McNemar `p = 1.0`). Scaling `0.5B -> 3B / Qwen3.5-4B` cleanly solves the text-numeric `Im` bottleneck (`0/32 -> 32/32`) and achieves full text/interface admission on `Qwen3.5-4B`, while confirming that unaligned frozen hosts still cannot read out relative I/Q phase zero-shot (`0/32`) despite phase information surviving to the final layer (`L23/L35/L31` L2 diffs `4.21–11.57`).

### 3. Track 3 LV5 4-Process Isolated Bench (`N = 4,000` per Regime)
Recorded in [`results/track3_lv5_isolated_bench.json`](results/track3_lv5_isolated_bench.json) (`scope = "controlled_baseband_sim_4proc_os_isolated"`, `is_hardware_rf = False`, `PlutoSDRDriver` & `USRPSDRDriver` = `NO_HARDWARE_SDR_ATTACHED`):
- **6-Mode Fault-Injection Audit**: `all_6_fault_modes_passed = True` (`missing_or_late_seal_ack`, `bit_budget_overrun`, `frame_crc_or_drop`, `duplicate_root_retrigger`, `old_tape_smuggle`, `unauthorized_path_access`).
- **Stage 1 Calibration Pilot (`n_calib = 400`, `p_old = 0.10`)**: `max_design_effect = 1.0`, locked `N = 4,000` effective independent mother roots per regime.
- **Stage 2 Formal Bench (`N = 4,000` per regime, `all_formal_checks_passed = True`)**:
  - `q = 0.02`: `J(2b+1 fresh) = 0.8030` vs. `J(3b/R0) = 0.7370`, `delta = +0.0660 +/- 0.0091` (`p_holm = 7.29e-45`, `2b+1 > 3b` significant); `J(2b/R0) = 0.39875`.
  - `q = 0.10`: `J(2b+1 fresh) = 0.73325` vs. `J(3b/R0) = 0.73525`, `delta = -0.0020 +/- 0.0118` (`95% CI [-0.0138, +0.0098]`, TOST `max_p = 0.00141 < 0.05` within `[-0.02, +0.02]`, `equivalent_declared = True`); `J(2b/R0) = 0.41075`.
  - `q = 0.25`: `J(2b+1 fresh) = 0.5995` vs. `J(3b/R0) = 0.72125`, `delta = -0.12175 +/- 0.0147` (`p_holm = 2.53e-57`, `3b > 2b+1` significant); `J(2b/R0) = 0.4050`.
  - `r0_2b_respects_0p50_ceiling_all = True` and `soft_archive_mrc_quarantined = True`.

### 4. Track 2 Stage 3B Status (`2026-12-16` Autograd Forensics & Re-Run Gate)
- Pre-ingestion forensic audit of the first A100 Track 2 run caught two silent autograd disconnects (`iq_embs[b_idx]` sliced inside `with torch.no_grad():` in `stage3b_trainer_eval.py::_build_batch_inputs`, and `torch.where(x == 0.0, ...)` zeroing gradients on zero-initialized `StaticSoftTokens307` in `raw_only_frontend.py::canon_zero_f32`), which caused zero parameter updates during that run. Those un-updated Track 2 JSONs were rejected and NOT ingested.
- Both bugs are fixed with fail-closed step-1 gradient and post-training L2 parameter-delta assertions, IEEE-754 unit-derivative `canon_zero_f32` (`x + 0.0`), and twin-paired `paired_twin` training/calibration (`384 x 2 = 768` fit queries, `4` epochs = `768` optimizer steps, `128 x 2` paired calibration queries). Live gradient flow (`grad1 = 2.024` for `bridge`, `0.255` for `soft_tokens`) was verified on local `Qwen2.5-0.5B-Instruct` prior to launching the clean A100 BF16 Track 2 re-run.
- Historical offline dry-run plan remains archived in [`results/colab_dry_run_plan.json`](results/colab_dry_run_plan.json).

---

## Reproduction & Verification Commands

Run from repository root with `PYTHONDONTWRITEBYTECODE=1` (`python -B`):

```powershell
# 1. Stage 16 full offline unit & acceptance contract suites
python -B -m unittest discover -s research/stage16_three_tracks/tests -p "test_*.py" -v

# 2. Track 1 Column A local CPU FP32 run (0.5B cached)
python -B -m research.stage16_three_tracks.track1_frozen_hosts.track1_runner --columns A --n-roots 32 --snr-db 10.0 --device cpu --dtype float32 --local-files-only --out research/stage16_three_tracks/results/track1_colA_0p5b_cpu.json

# 3. Track 3 LV5 4-process isolated formal bench (N=4,000 per regime)
python -B -m research.stage16_three_tracks.track3_lv5_isolated.hw_bench_protocol --n-calib 400 --n-formal 4000 --out research/stage16_three_tracks/results/track3_lv5_isolated_bench.json

# 4. Colab BF16 launcher offline dry-run & live BF16 GPU execution (Columns A/B/C + Track 2)
python -B -m research.stage16_three_tracks.ops_models.colab_three_tracks_launcher --mode all --columns A B C --dry-run
python -B -m research.stage16_three_tracks.ops_models.colab_three_tracks_launcher --mode all --columns A B C

# 5. Repository immutability, hygiene, and Stage 10 audit
python -B scripts/ci/verify_manifests_and_hygiene.py
python -B scripts/ci/stage10_audit.py audit --require-replay
```
