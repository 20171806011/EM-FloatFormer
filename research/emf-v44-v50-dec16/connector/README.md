# EM-FloatFormer V44–V50 connector source and aggregates

This directory contains the actual numerical connector, analytic receiver and comparator code from the indicated rounds. Private execution wrappers have been replaced with explicit inputs. It includes independently reported negative results; it is **not** a finished native waveform model.

| File | What it provides |
|---|---|
| `emf_connector/features40.py`, `v39_soft.py` | Original 83-component physical feature packing and fixed V39 reader primitives. |
| `emf_connector/analytic.py` | Actual CPU FP32 time-preserving affine/tanh projection; V44 pseudoinverse and frozen V39 late-reference decision; V45 diagnostic readout fields. |
| `emf_connector/routes.py` | Original V46 full-history F/N/C layouts and dense positions; V47 exact alphabet and dual-output prompts; V48 single-token P/Q branch invariant and conditional gate. The full native host runtime is separate; these functions do not substitute a matching answer or look up an address for it. |
| `emf_connector/comparator49.py`, `comparator50.py` | Actual width-32, 59,569-parameter comparators. V50 inherits the V49 reference alignment, shared row scorer and exact-zero absence score, restricting only each history pooling support using a pre-reference observed physical event page. |
| `emf_connector/training.py`, `scoring.py` | Actual compact projection, strict scorer, complete-root sampler and CE + 0.5 max-hinge objective; optional path-neutral CPU fitting adapter using the locked optimizer and fixed terminal endpoint. Original private data loaders, custody and run controllers are not bundled. |
| `aggregate.json` | Selected aggregate results and denominators; no task identifiers or case decisions. |

## Run the portable smoke

With Python 3.10+, NumPy and CPU PyTorch installed, run `python -B smoke.py` from this directory. The smoke creates a fresh artificial feature fixture in memory and does not train, load a private model, or use historical examples. Safetensors is needed only to open a caller-supplied frozen projection. For an authorized CPU fit, call `training.configure_cpu()` before importing PyTorch-dependent components, use the registered train-only roster, detached projected observations, and supply `read_root` yourself. The fitter is an interface for lawful new data, not a runnable historical replay entry point.

## Model boundary and scientific limits

- The historical receiver consumed exactly two measured event pages of 12 old rows each and one late page of 12 rows. Each physical page contains up to three clock hypotheses. The original 83-to-896 connector averages the nonlinear per-hypothesis projected rows by their estimated posterior. The analytic inverse works exactly in ideal single-hypothesis cases subject to numeric error and recovers an effective observation in other cases. A successful witness is evidence at its own tested boundary; it is not a claim that arbitrary mixtures or all waveforms are invertible.
- V44 main/cross panels reused some cases and the same mother roots. V45 BF16 rounding preserved membership decisions but could move answers between adjacent spatial bins. V46 routing audits compare input tensors or fixed parents, not hypothetical equality of contextual K/V after moving the history. V47's oracle was privileged clean symbols, not continuous native waveform evidence. V48 did not invoke its address phase.
- V50 obtains the two legal pool masks from observed timestamps, per-block identity and visibility before looking at the reference. It neither changes the original row order nor receives acquisition truth or a target slot. Slot-local scores at the projected boundary are not proof that raw acquisition or V39 global noise estimation has no cross-slot coupling.
- V49 and V50 updated only the new comparators. The original learned connector remained frozen; the original Qwen was not loaded for these fits. Neither version passed the complete-root development gate. They used the same training panel but separate independent development panels, so this is not a per-case paired development comparison. There was no held or further-stage result. One V49 trained-root inspection is descriptive only and does not establish causality.
- Historical reproduction additionally requires the owner's frozen connector and, for native host rounds, the original tokenizer and 345-step host, lawful waveform acquisition/panel data, and the stage-specific comparator states. None of those weights, records, projections, labels, output tapes or run credentials are included here. The fixture validates the public implementation wiring, not the historical measurements.

源码与分母公开；没有权重、原始案例、投影向量、逐案标签或逐案答案，也不把开发集失败写成波形信息消失。

