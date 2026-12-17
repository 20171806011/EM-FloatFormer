# Stage 17: Route A (Prefix-Latched Gated Attention LoRA) vs. Route B (Prompt-Blind U(1)-Invariant Physical Operator)

Stage 17 implements the joint experimental contract reviewed with Cloud Dot2API (Astra 6.3 `persistent`) following the Stage 16 negative closure (`67c244c7`, CI Run `49888726321`) on frozen-host token-local bridges.

## Architecture & Scientific Priorities
- **Primary Route B (`route_b_operator.py`)**: Strictly **prompt-blind** $U(1)$-invariant cross-burst physical coherence operator (`B0`: energy detector `>= 0.50` over 4-block windows with `>= 2` empty guard blocks, zero query/truth visibility), extracting a single canonical quantized state (`4` slot rows + `6` upper-triangular pair rows across half-windows `h in {0, 1}`, quantized as `round(127 * g)`). Shared identically by:
  - **Transparent Rule-Program Oracle** (read-only information sufficiency baseline),
  - **`B-Struct`** (`SYMBOLIC_OPERATOR_INTERFACE`, 100% frozen `Qwen/Qwen3.5-4B`, zero training), and
  - **`B-Cont`** (`10`-token continuous orthogonal lift `Q_op` of the exact same quantized rows -> tested both frozen zero-shot and with a strictly row-local `4,912`-param rank-8 residual bridge `SharedRowLocalBridge307`).
- **Bounded Mechanistic Diagnostic Route A (`route_a_targets.py`)**: Explicit per-layer whitelist `PrefixLatchedLoRALinear` (`Qwen3.5-4B` full-attention layers `{3, 7, 11, 15, 19, 23, 27, 31}` `q_proj, k_proj, v_proj, o_proj`, `r = alpha = 16`, `lr = 2e-4`, exact interleaved `q_proj` output-gate channel isolation, `0` non-whitelist trainable parameters) tested first on `A1` (`tied_pilot` + `distributed_agg` anti-shortcut strata); `A2` is strictly gated on `A1 PASS` (`>= 60/64`) and all hard controls passing.
- **Process & Cache Isolation (`sealed_reader.py`)**: Every physical page is prefilled **once** into an immutable parent cache record (KV + GatedDeltaNet `conv_states` + `recurrent_states` + `prefix_latched` bit); each late query forks an isolated deep-copied child handle (`child_id != parent_id`) via `research/stage14_open_signal/gated_lora.py::clone_session_cache` and verifies parent cache bytes remain bit-identical. Pure-text clean sessions bypass adapters bit-exactly (`max_abs_diff = 0.0`).
- **Two Negative Controls (`synthetic_panels.py`)**: Both legacy `NULL_68` (zeroed raw tokens) and **TRUE `POWER_68`** (strictly computed from canonical pointwise $|I+jQ|^2$, non-zero on active blocks yet byte-identical across exact C4 equal-power twins, mandatory `0/64` strict ceiling).
- **Locked 24-Slot Bonferroni Gate (`audit_score.py`)**: Official host `Qwen/Qwen3.5-4B` (`enable_thinking=False`, `0` `<think>` leaks); 8 absolute endpoints (`n = 64` fresh domain-separated mother roots each, $p_0 = 0.80$, $\alpha = 0.05/24 = 0.0020833$: `>= 60 PASS`, `<= 40 FAIL`, `41..59 UNRESOLVED`) + 8 paired two-sided exact McNemar contrasts (`p <= 0.0020833` and advantage `>= 8` roots).

## Module Map
- [`root_split.py`](root_split.py) — SHA-256 domain-separated seed derivation, disjoint 3-slot & 4-slot spacing layouts, mother-root manifests
- [`synthetic_panels.py`](synthetic_panels.py) — `A1`, `A2_B1`, `B_ABST`, `B2` panels, TRUE `POWER_68` / `NULL_68`, algebraic impossibility & star-uniqueness verifiers
- [`route_b_operator.py`](route_b_operator.py) — Prompt-blind `B0` detector, quantized operator state, rule-program oracles, `B-Struct`, `B-Cont` + `SharedRowLocalBridge307`
- [`route_a_targets.py`](route_a_targets.py) — Explicit per-layer whitelist `PrefixLatchedLoRALinear` with interleaved `Qwen3_5` `q_proj` gate isolation
- [`sealed_reader.py`](sealed_reader.py) — Shared parent-prefill + read-only child cache fork isolation, fork-vs-uncached parity, pure-text bitwise bypass
- [`audit_score.py`](audit_score.py) — 24-slot Bonferroni binomial thresholds, exact McNemar paired tests, failure localization taxonomy
- [`stage17_runner.py`](stage17_runner.py) — Unified CLI (`--mode cpu_precheck|bf16_smoke|route_b|route_a`)
- [`tests/test_stage17_route_ab.py`](tests/test_stage17_route_ab.py) — Offline CPU unit & contract test suite

## Verified CPU Precheck (`0 CU`)
Recorded in [`results/stage17_cpu_precheck.json`](results/stage17_cpu_precheck.json) (`all_cpu_prechecks_passed = true`):
- `A1` (`n = 64`): full 512-sample oracle `64/64` (`tied_pilot 32/32`, `distributed_agg 32/32`), single-sample rank-2 shortcut broken on `distributed_agg` (`16/32 = 50.0%`).
- `B0` prompt-blind detector + quantized state rule-program oracles: **`64/64`** on `B1`, **`64/64`** on `B_ABST`, **`64/64`** on `B2` (5-page $\pi$-jump star + 2-edge mod-4 composition), with `64/64` byte-identical `POWER_68` states on all three panels.
- Algebraic verifiers: whole-vertex rotation leaves triangle holonomy invariant (`max_diff = 1.02e-19`); single-slot conjugation breaks $U(1)$ gauge invariance (`diff = 1.4142`); half-window $\pi$-jump star uniquely identifies all 5 classes (`CLEAN`, `S0..S3`).
- Negative controls & Mock 4B smoke: `POWER_68` & `NULL_68` `64/64` byte-identical, fork-vs-uncached parity `max_diff = 6.7e-7`, pure-text bitwise bypass `max_abs_diff = 0.0`, Route A step-1 `lora_B` & step-2 `lora_A` non-zero gradients verified.
