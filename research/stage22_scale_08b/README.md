# Stage 22 P2-1 Controlled Scale & Depth-vs-Scale Ablation Harness (`research/stage22_scale_08b`)

Conditional capacity escalation and depth-vs-scale falsification harness (`EMFF-S22-P2-1-SCALE-LADDER-V1`) implementing `MASTER_BLUEPRINT.md` P2-1 and `A1_Track1A.md` D5 / Rank 3. Directly reuses `research/stage22_host_1a_v2/` and `research/stage22_l4_engine/` with zero edits to frozen historical directories.

## Conditional Trigger

Runs **only** when `P0_act` + the winning signed-decimal codec scores **`< 60/64`** on `A-S2` `B2_comp_strict_roots` (or misses a secondary `A-S2` gate `CF64 >= 58`, `B2_NONDEG64 >= 58`, `T12 >= 14` with zero negative-control hits). When `P0_act` clears `>= 60/64` and all controls/gates pass, the runner exits cleanly with `SKIP_TRIGGER_SATISFIED` (`0.0 CU`).

## Exact Parameter-Matched Escalation Ladder

| Rung | Arm ID | Model | Adapter Spec | Active Params | Nominal Params | Notes |
| :-: | :--- | :--- | :--- | ---: | ---: | :--- |
| 0 | `p0_act` | `Qwen3.5-4B` | 8 FA `{3,7,11,15,19,23,27,31}` `r=16`, `compact_q_only=True` | `2,621,440` | `2,621,440` | Reference baseline (`-524,288` dead `q_gate` rows vs legacy P0) |
| 1 (`3a`) | `rung1_qgate_unmasked` | `Qwen3.5-4B` | 8 FA `r=16`, `isolate_q_gate=False` | `3,145,728` | `3,145,728` | `+0` nominal vs masked P0; promote iff `ERR_A <= -2/32` or `ND64 >= +4 pp` |
| 2 (`3b`) | `e3a_gdn_ab_r4` | `Qwen3.5-4B` | `P0_act` + 8 GDN `{4,5,6,8,9,10,12,13}` `in_proj_{a,b}` `r=4` (`alpha=8.0, lr_gdn=5e-5, clip=0.5`) | `2,787,328` | `2,787,328` | Keeps `L0..L2` zero-autograd (`L14` excluded per `A1_Track1A.md:122`) |
| 2 (`3b`) | `e3b_fa_early_r18` | `Qwen3.5-4B` | `FA_act` `{3,7,11,15}: r=18`, `{19,23,27,31}: r=16` | `2,785,280` | `2,785,280` | **`0.0735%`** match vs `E3a` (`2,048` diff, `< 0.1%`); GDN causal iff `E3a-E3b >= +4 pp` |
| 3 (`3c`) | `p2_act` | `Qwen3.5-4B` | `FA_act` `{32,48,48,32,16,8,8,8}` (`4,096,000`) + 6L FP32-SwiGLU `{3,7,11,15: r=8; 19,23: r=4}` (`1,413,120`) | `5,509,120` | `5,509,120` | `63.05 MiB` AdamW `12B`, `scaling = 4.0 / sqrt(r)` |
| 3 (`3c`) | `fa8_act_r30` | `Qwen3.5-4B` | 8 FA `r=30`, `compact_q_only=True` | `4,915,200` | `4,915,200` | Active-matched FA-only control; promote `P2_act` iff `ND64 >= 58/64` and `>= +4 pp` |
| 4 (`3d`) | `qwen08b_b1a` | `Qwen3.5-0.8B` | 6 FA `{3,7,11,15,19,23}` `r=16` (`1,081,344`) + 24L FP32-SwiGLU `r=16` (`5,308,416`) | `6,389,760` | `6,389,760` | `~1.7 GB` BF16; `>= 14/16` vs shallow 4B `< 14/16` proves depth/MLP > `5x` scale |
| 4 (`3d`) | `qwen08b_fa_only` | `Qwen3.5-0.8B` | 6 FA `r=16` (family-equivalent alias for blueprint `"8FA"`) | `1,081,344` | `1,081,344` | `0.8B` has 6 FA layers (18 GDN, 3:1 ratio); active-only variant `884,736` also registered |

Additional verified optional/reference specs: `p2_qgate_early` (`6,164,480`), `p2_qgate_all` (`6,328,320`), `fa8_qgate_r30` (`5,898,240`), `qwen08b_b1a_act` (`6,193,152`), `qwen08b_fa_only_act` (`884,736`), and `b1a_4b_ref` == `fa8_qgate_r108_ref` (`21,233,664`, exact `0`-param tie).

### Reconciliation Notes
- **Rung 2 `E3a` GDN layer count:** `MASTER_BLUEPRINT.md` P2-1 shorthand wrote `{4-6,8-10,12-14}`; `A1_Track1A.md:122` confirms the exact 8-layer set `(4, 5, 6, 8, 9, 10, 12, 13)` (`8 * 20,736 = +165,888 -> 2,787,328`).
- **Rung 4 `0.8B` FA layer count:** `Qwen3.5-0.8B` has `24` layers (`18` GDN + `6` FA `{3,7,11,15,19,23}`). The blueprint's `"8FA"` label refers to the family FA-only LoRA baseline (`6FA` on `0.8B`, tagged `family_baseline_alias="8FA"`).

## Hard Policy Guardrails
- **L4 `B1c-DoRA` OOM ban:** Hard-blocked on L4 (`22.034 GiB`) because FP32 column-norm autograd saves add `~13.1 GiB` (`~9.06 GiB` 32 MLPs + `~4.04 GiB` 24 GDNs).
- **`Qwen3.5-9B` L4 ban:** `A100-80GB` only (run `0.8B` first).
- **Locked `rsLoRA` scaling & Ruling H6:** Enforces `4.0 / sqrt(r)` (blocks silent `16.0 / sqrt(r)` 4x jump) and mutual exclusion between `compact_q_only` and `isolate_q_gate` via `stage22_l4_engine`.
- **Codec & batch bans:** Blocks `space_alpha_bijective_63`, `alpha63`, `compact63`, `piped_signed_decimal_186`, left-padding on GDN, and `.expand()` KV cache forks.
- **FP32-fused SwiGLU:** Mandatory on every MLP adapter (`PrefixLatchedFP32SwiGLUMLP` wrapping `FP32FusedSwiGLULoRA`), preventing BF16 `+-3.91e-3` half-ULP deadzone annihilation of `dg * du`.
- **Zero-mutation guarantees:** Byte-exact `clean_bypass == 0.0`, prefix tokens unchanged under `prefix_latched`, `conv1d`/`A_log`/`dt_bias`/`q_norm`/`k_norm`/`embed_tokens`/`lm_head` frozen (`frozen_weights_sha256`), and `L0..L2` zero-autograd on `E3a` / `P2_act`.

## Files

| File | Purpose |
| :--- | :--- |
| `__init__.py` | Spec IDs, trigger thresholds, exact verified integer parameter constants. |
| `scale_ladder_config.py` | Immutable `ModelFamilySpec` / `RungArmConfig`, exact param breakdown & assertions, L4 `B1c-DoRA` / `9B` / codec guards, Stage-23 2-token pause trigger. |
| `scale_ladder_runner.py` | `GDNGateLoRALinear`, `PrefixLatchedFP32SwiGLUMLP`, `inject_scale_ladder_lora`, conditional trigger gate, per-rung evaluators, full-dim `meta` param check, CPU `--mock` surrogate runner & CLI. |
| `tests/test_scale_08b.py` | Fast single-thread CPU unit & mock E2E suite (`torch.set_num_threads(1)`). |
| `SHA256SUMS` | POSIX-sorted pure-LF SHA-256 manifest covering every file except `SHA256SUMS`. |

## Quick Verification

```bash
python -B -m unittest -v research.stage22_scale_08b.tests.test_scale_08b
python -B -m research.stage22_scale_08b.scale_ladder_runner describe
python -B -m research.stage22_scale_08b.scale_ladder_runner run --out-dir /tmp/s22_p2_1_skip --mock --p0-b2-comp-strict 60
python -B -m research.stage22_scale_08b.scale_ladder_runner run --out-dir /tmp/s22_p2_1_trig --mock --p0-b2-comp-strict 54
```
