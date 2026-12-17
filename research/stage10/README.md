# EM-FloatFormer Stage 10: Observation-to-Operator v2 (`research/stage10/`)

Branch: `research/stage10-obs-to-operator-v2` (branched from `origin/research/stage9-cloud-integrated` at `9a5e05c5da2464c98fa47371024408b27bb398bc`).

## Executive Three-Way Verdict Index

Independent blind adjudication is published in [verdict/README.md](verdict/README.md) and [verdict/STAGE10_VERDICT.json](verdict/STAGE10_VERDICT.json) (all SHA-256 digests sealed in [verdict/verdict_manifest.json](verdict/verdict_manifest.json)).

| Track / Falsifiable Proposition | Verdict | Core Verified Evidence | Primary Artifacts |
|---|---|---|---|
| **Formalization (`Lean 4.36.0` + `mathlib4 @ fc4f59e5`)** | **`PASS`** (`-DwarningAsError=true`, 3-axiom whitelist) | 7/7 public theorems (all 5 main theorems + 2 named corollaries) proved with 0 warnings/errors; transitive `#print axioms` strictly in `{propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 `Lean.ofReduceBool`). | [Stage10TheoremSuite.lean](formal/Stage10TheoremSuite.lean) · [LEAN_LOCAL_PRECHECK.txt](formal/LEAN_LOCAL_PRECHECK.txt) |
| **Verdict 1 · Safe Physical Update (Intel 5300 Wi-Fi CSI)** | **`CONDITIONALLY PROVEN`** ($K \ge 2$ Complex L2) / Honest Endpoint Divergence | $K=1$ is strictly `UNIDENTIFIABLE` ($Q \equiv 0$; `0/26` negative transfers under strict `safe_no_external_BE_flat`). For $K \in \{2,3,4\}$, `u5_safe_flat` (locked $\delta=0.25$) achieves **`0/26` complex L2 negative transfers** across all $K \ge 2$ and $\delta \in \{0.10, 0.25, 0.50, 0.75\}$ (`1.1050 -> 0.9958` vs `flat_from_late`; `0.9950 -> 0.8744` vs `anchor_interp_from_late`), `0` Theorem 3 & 4 violations. On magnitude-only frozen 85K GPT sorting, complex fallback protects L2 without beating `old_weights` (`28/676` vs `168/676`). | [csi/README.md](csi/README.md) · [csi_results.json](csi/csi_results.json) · [csi_emit_manifest.json](csi/csi_emit_manifest.json) |
| **Verdict 2 · Real SDR Forward Gain (435 MHz OFDM / Pluto 850 MHz / CTTC X310)** | **`MIXED`** (Strict Causal Protection & Controlled Gains; Honest Natural Negative/Inconclusive Exits) | **OFDM 435 MHz**: lowest full-stream NLL (`0.2965` vs `0.3834` frozen / `0.5855` new-pilot), `11/11` burst abstention (`TTI 655–665`), relocked `TTI 671`, honest negative post-relock gain vs `new_pilot_only` (`-0.0730 nat/bit`); collinear $\pi$-jump caught `50/50` by gain innovation while $Q=0$ (`0/50`). **Pluto 850 MHz**: strict causal lock fixes lookahead (`560/560` strictly causal, `100.0%` acc vs `40.71%` prior). **CTTC X310**: `9/9` causal sync recovery, `0/9` negative transfer (`90.96%` vs `63.43%` frozen), natural arm vs `new_pilot_only` honestly **`INCONCLUSIVE`** (`+1.95 pp`, $G=9$), controlled `cfo_ramp_neg` **`+4.12 pp`** (with explicit DFT ICI caveat). | [sdr/README.md](sdr/README.md) · [sdr_results.json](sdr/sdr_results.json) · [sdr_emit_manifest.json](sdr/sdr_emit_manifest.json) |
| **Verdict 3 · Frozen `Qwen/Qwen3.5-4B` Single-Layer Dynamic Gate Operator** | **`GATE0_PASS` · `KERNEL_PASS` · `GATE1_STOP`** (Refuted) | Pure-text invariance is bit-exact (`128/128`, `KL == 0.000000 nat`, `max_abs_logit_diff == 0.0`). Live $W q_t$ kernel matches reference (`512/512`, `max_rel_err = 3.30e-8`). On sealed blind Gate 1 (`N=256`), **`S3 = 24/256 (9.38%, LCB 4.84%)`** fails all 3 formal tests and ties **`A5_swapped = 25/256 (9.77%, diff -0.39 pp, McNemar p = 0.7095)`**, while honest rule baseline **`A3 = 256/256 (100.00%)`**. Gate 2 (`N=512`), gray-retest Batch 2, and Gate 3 (`9B/27B`) remain **strictly sealed and unopened**. | [qwen_gate1_adjudication.json](verdict/qwen_gate1_adjudication.json) · [gate1_emit_manifest.json](qwen/gate1_emit_manifest.json) · [param_whitelist.json](qwen/param_whitelist.json) · [PROTOCOL_SPEC.md](qwen/blind_inputs/PROTOCOL_SPEC.md) |

## Track Index & Ownership Map

| Directory | Owner Role | Key Files | Scope |
|---|---|---|---|
| [common/](common/contracts.py) | `formal-integrator` | [contracts.py](common/contracts.py), [test_contracts.py](common/test_contracts.py) | Frozen 34-byte physical packet codec, `U3` quotient, canonical SHA-256, emit manifest schema, Stage 9A guard, zero-leak hygiene scanner |
| [formal/](formal/Stage10TheoremSuite.lean) | `formal-integrator` | [Stage10TheoremSuite.lean](formal/Stage10TheoremSuite.lean), [LEAN_LOCAL_PRECHECK.txt](formal/LEAN_LOCAL_PRECHECK.txt) | Lean 4.36.0 (`mathlib4 @ fc4f59e5`) 5-theorem suite + 2 named corollaries & axiom audit |
| [csi/](csi/README.md) | `csi-worker` | [predictor.py](csi/predictor.py), [eval_dual.py](csi/eval_dual.py), [verify.py](csi/verify.py), [csi_results.json](csi/csi_results.json) | Step 1A: Intel 5300 Wi-Fi CSI multi-anchor ($K=1..4$) safe-fallback shrinkage & dual scoring |
| [sdr/](sdr/README.md) | `sdr-worker` | [visible_views.py](sdr/visible_views.py), [u5_operators.py](sdr/u5_operators.py), [blind_score.py](sdr/blind_score.py), [verify.py](sdr/verify.py) | Step 1B: Strict causal `visible_view` + emit/truth isolation on 435 MHz OFDM, Pluto 850 MHz, CTTC X310 |
| [qwen/](qwen/blind_inputs/PROTOCOL_SPEC.md) | `qwen-worker` | [model_bridge.py](qwen/model_bridge.py), [baselines.py](qwen/baselines.py), [run_phase2a_colab.py](qwen/run_phase2a_colab.py), [gate1_emit_manifest.json](qwen/gate1_emit_manifest.json) | Step 2: `EM-FloatFormer 2.0` on frozen `Qwen/Qwen3.5-4B` (BF16, Layer 14, 43,136 params), Gate 0 & blind Gate 1 emit artifacts |
| [verdict/](verdict/README.md) | `blind-auditor` | [STAGE10_VERDICT.json](verdict/STAGE10_VERDICT.json), [qwen_gate1_adjudication.json](verdict/qwen_gate1_adjudication.json), [verdict_manifest.json](verdict/verdict_manifest.json) | Independent SHA-256 emit sign-off, numerical kernel checks, exact statistical adjudication, three-way final verdict |

## Frozen Dependencies & Immutability Contract

All upstream commit pins, Lean toolchain version (`leanprover/lean4:v4.36.0`), pinned Mathlib4 revision (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and packet specifications are locked in [LOCKFILE.json](LOCKFILE.json).

- **`research/stage9a/` is strictly immutable.** Its Git tree OID must remain identically `3ea7965fe6fc6add59525401cccd5c1f39ff05e5` (`9a5e05c:research/stage9a`) with zero modifying commits in `9a5e05c..HEAD`.
- **`research/observation_to_operator/`** is imported via path-allowlist checkout from `330c452f9d0c7e4f237b981796f853c7df2bf5af` as the historical baseline reference.
- **Zero-leak hygiene (`HYGIENE_HITS = 0`)**: no drive paths, private directories, personal identifiers, credentials, non-finite JSON values, or broken relative links.

## Shared 34-Byte Packet & Contract Primitives (`research/stage10/common/`)

[contracts.py](common/contracts.py) provides zero-dependency (stdlib + NumPy) canonical primitives shared across all Stage 10 tracks:

- **34-byte physical record packet codec** (`pack_record_packet`, `unpack_record_packet`, `erase_record_packet`, `apply_diagonal_operator`):
  - Bytes `0..15`: 8 complex old-window `U3` quotient coordinates (`16 x int8`, interleaved `[re0, im0, ..., re7, im7]`).
  - Bytes `16..31`: 8 complex safe/new-window `U3` quotient coordinates (`16 x int8`, interleaved `[re0, im0, ..., re7, im7]`).
  - Byte `32` (`flags_0`): public bitfield (`valid_old`, `valid_new`, `cone_pass`, `residual_pass`, `update_accepted`, `fallback_used`, `low_anchor_flag`, `reserved`).
  - Byte `33` (`flags_1`): low 4 bits = quantized `alpha_safe` level in `0..15` (`level / 15.0`); high 4 bits = 4-bit public mode code.
  - Frozen dev-calibrated quantization scale `QUANT_SCALE = 32.0`, clipped symmetrically to `[-127, 127]` (`[-3.96875, +3.96875]`), exact dyadic float decode `int8 / 32.0`.
- **`U3` quotient helper**: `compute_u3_quotient(h, anchor_idx=0, eps_anchor=1e-3)`.
- **Canonical hashing & emit manifests**: `canonical_sha256`, `file_sha256`, `json_sha256`, `build_emit_manifest`, `validate_emit_manifest`.
- **Integrity & hygiene guards**: `verify_stage9a_frozen`, `check_hygiene`.

## Deterministic Reproduction & Verification Commands

Run from the repository root (`PYTHONDONTWRITEBYTECODE=1`):

```bash
# 1. Common contract unit tests
python -B -m unittest -v research/stage10/common/test_contracts.py

# 2. Step 1A (Intel 5300 CSI) live dual-endpoint recomputation & parity check
python -B research/stage10/csi/verify.py --check

# 3. Step 1B (Real SDR) causal invariant audit & live blind_score replay
python -B research/stage10/sdr/verify.py --check

# 4. Full Stage 10 immutability, hygiene, replay, emit & verdict manifest audit
python -B scripts/ci/stage10_audit.py audit --require-replay

# 5. Full repository Stage 9A / Stage 8 / Stage 9B manifest & hygiene check
python -B scripts/ci/verify_manifests_and_hygiene.py

# 6. Lean 4.36.0 five-theorem suite verification (with pinned mathlib4 @ fc4f59e5)
python -B scripts/ci/stage10_audit.py lean --mathlib-dir mathlib
```
