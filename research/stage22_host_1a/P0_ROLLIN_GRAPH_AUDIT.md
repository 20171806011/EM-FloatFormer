# Stage 22A P0 Forensic Code Audit: Stage 20 Roll-In Autograd Graph & `D0` Pool Composition

**Audited Baseline Files (Read-Only)**:
- `research/stage20_rcg_rnd/losses_rollin_s20.py`
- `research/stage20_rcg_rnd/lora_cache_s20.py`
- `research/stage20_rcg_rnd/stage20_runner.py`
- `research/stage20_rcg_rnd/results/colab_bf16/arm_A/d0_receipt.json`

**Automated Verification**: Covered by `TestStage22Host1A.test_01_p0_rollin_autograd_graph_and_wrong_prefix_audit` in `research/stage22_host_1a/tests/test_stage22_host_1a.py`.

---

## Executive Verdict

| Audit Question | Verdict | Summary |
|---|---|---|
| **(a1) Does Stage 20 detached self roll-in sever gradients through the signal prefix via `torch.no_grad()` cache?** | **NO — Signal-prefix gradients are INTACT.** | `generate_detached_self_rollin_prefix` runs under `@torch.no_grad()` only to emit discrete token IDs `list[int]`. The training backward pass calls `forward_s20_view_logits(..., use_cache=False)` over the full uncached sequence `[p_ids, sig_ids, s_ids, rollin_prefix]` under `prefix_latched` gating. Both `token_only` (signal-span-only LoRA) and `prefix_latched` produce strictly positive finite gradients on all LoRA parameters. |
| **(a2) What happens when self-generated `r_0, r_2` (`a, b`) are wrong while supervising gold `s, r, L`?** | **SEVERE — Poisoned downstream arithmetic/option supervision.** | On 10-token `SUM` (`a\|b\|s\|r\|L<EOS>`), downstream fields `(s, r, L)` carry `10/24 = 41.67%` of total loss (`55.56%` of non-delimiter content weight). At initialization / pre-convergence, `(r_0, r_2)` is wrong on `15/16 = 93.75%` of queries (`30/32` empirically on `d0_fit` `MockHost`), contradicting `(r_0+r_2)%4 = s*` on `78.1%` (`25/32`) and contradicting `r*` / `L*` on `68.8%` (`22/32`). On a pretrained arithmetic-capable LLM (`p_arith = 0.95`), wrong prefixes inflate expected `(s, r, L)` CE by **~60x** (`1.285` vs `0.021` nats), actively driving gradients that unlearn pretrained modular addition and option mapping. |
| **(b) Exact Stage 20 `D0` (`S2`) pool composition & telemetry audit** | **VERIFIED — 6 pools (`AT, B1, AB, B2-jump, B2-comp, SEL`), 16 pairs/step, zero S1 warmup.** | `cmd_run_arm_d0` invoked `build_s2_step_batches` from fresh `init=20200` (zero `S1` atomic warmup) with `16` pairs/step across `6` pools (`4 AT + 3 B1 + 3 AB + 2 B2-jump + 2 B2-comp + 2 SEL`), giving `B2-comp` only `12.5%` batch share and discarding `B2-jump` vs `B2-comp` and per-field SUM diagnostics in `d0_receipt.json`. |

---

## Part (a): Autograd Graph Trace & Wrong-Prefix Supervision Analysis

### 1. Line-by-Line Autograd Trace (`losses_rollin_s20.py` & `lora_cache_s20.py`)

1. **Prefix Roll-In (`losses_rollin_s20.py:587-671`, `generate_detached_self_rollin_prefix`)**:
   - Decorated with `@torch.no_grad()`.
   - Builds `ctx_emb` (`[1, n_ctx, H]`) via `_build_ctx_embeds_and_sig_span` (`losses_rollin_s20.py:559-584`) and runs incremental `use_cache=(k_prefix > 1)` decoding to choose `K - 1` syntactic token IDs `prefix_ids: list[int]`.
   - Returns **only integer token IDs** (the KV cache `past` is discarded on function return and NEVER passed into the training forward pass).

2. **Training Gradient Forward (`losses_rollin_s20.py:674-721`, `forward_s20_view_logits`)**:
   - Reconstructs `ctx_emb` (`[p_emb, sig_emb, s_emb]`) and `r_emb` (`embed_layer(rollin_prefix)`) under `torch.no_grad()` (both `embed_tokens` and frozen `RND` frontend have `requires_grad=False`), then concatenates `seq_emb = torch.cat([ctx_emb, r_emb], dim=1)` of full length `T + (K - 1)`.
   - Sets `sig_mask[0, sig_start : sig_start + n_sig] = True` and builds `g_state` via `build_causal_gate_mask("prefix_latched", ...)` (`lora_cache_s20.py:176-178`).
   - Because `causal_step = sig_mask.cumsum(dim=1) > 0`, `g_mask` is `False` on `[0 : sig_start)` (system/prefix text) and `True` on **every token from the first signal token through the last output position** `[sig_start : T + K - 1)`.
   - Runs `bundle.model(inputs_embeds=seq_emb, ..., use_cache=False, logits_to_keep=k_len)` inside `modality_gate_context(g_state)`.
   - Inside `S20PrefixLatchedLoRALinear.forward` (`lora_cache_s20.py:288-308`), `delta = F.linear(F.linear(x_fp32, lora_A), lora_B) * scaling` is added via `torch.where(g_bool, base_out + delta, base_out)` across ALL active positions including the signal span `[sig_start : sig_start + n_sig)`.
   - Consequently, the backward pass from `weighted_view_ce(logits_kv, view)` (`losses_rollin_s20.py:724-730`) flows directly through full causal attention from the last `K` output positions into both the late-query/output LoRA projections AND the signal-prefix K/V LoRA projections.

3. **Empirical `MockHost` Autograd Verification**:
   - On `S20MockCausalLM` (`hidden_size=128, num_layers=2, init=20200, lora_B=0.02`, Stage 20 `d0_fit` `B2` root 0 `comp1` `SUM` view):
     - **`gate_mode="token_only"`** (LoRA active **STRICTLY** on `[sig_start : sig_start + n_sig)`, zero LoRA on suffix or output tokens):
       - `||grad_LoRA||_2 = 0.4207 > 0` (proves non-zero gradient reaches LoRA exclusively through the signal prefix K/V attention path!).
     - **`gate_mode="prefix_latched"`** (Stage 20 production training gate):
       - `||grad_LoRA||_2 = 0.9886 > 0` (every LoRA `lora_A` and `lora_B` tensor receives finite non-zero gradients).
   - **Conclusion**: Stage 20A's `B2 = 0/16` failure was **NOT** caused by a severed KV-cache autograd graph.

### 2. Quantitative Analysis of Wrong Self Roll-In Prefix `(r_0, r_2)` Supervising Gold `(s, r, L)`

In `losses_rollin_s20.py:75`, the `K = 10` `SUM` frame `a|b|s|r|L<EOS>` uses fixed weights:
```
W_10_SUM_FRAME = (4, 1, 4, 1, 3, 1, 3, 1, 4, 2) / 24
                  a  |  b  |  s  |  r  |  L EOS
```
- Positions `(a, b)` carry `8/24 = 33.33%` of total loss.
- Delimiters & EOS (`|, |, |, |, EOS`) carry `6/24 = 25.00%`.
- Downstream compositional fields `(s, r, L)` carry **`10/24 = 41.67%`** of total loss (`55.56%` of content weight).

When Stage 20 feeds detached self-generated tokens `[r_0, |, r_2, |, r_4, |, r_6, |, r_8]` into `forward_s20_view_logits` while unconditionally supervising **gold** `(a*, |, b*, |, s*, |, r*, |, L*, EOS)`:

1. **Empirical Contradiction Rate on Stage 20 `d0_fit` (`16` `B2` roots = `32` `SUM` queries, `MockHost` init)**:
   - Wrong `(r_0, r_2)` prefix: **`30/32` (`93.75%`)** (exact theoretical chance `1 - 1/16 = 93.75%`).
   - Direct `s`-arithmetic contradiction `(r_0 + r_2) mod 4 != s*`: **`25/32` (`78.13%`)** (theoretical `75.0%`).
   - Direct `r`-arithmetic contradiction `(r_4 + d) mod 4 != r*`: **`22/32` (`68.75%`)** (theoretical `75.0%`).
   - Direct `L`-option-map contradiction `opt_map(r_6) != L*`: **`22/32` (`68.75%`)** (theoretical `75.0%`).
   - Raw untrained `MockHost` downstream `(s, r, L)` gradient relative L2 perturbation between gold TF and forced-wrong `(r_0, r_2)`: `1.03%` (small only because an untrained random `MockHost` has near-uniform logits with no arithmetic prior).

2. **Amplification on an Arithmetic-Capable Pretrained Host (`Qwen/Qwen3.5-4B`)**:
   - A pretrained 4B LLM already assigns high conditional probability `p_arith ~ 0.95` to prefix-consistent modular arithmetic (`s = (r_0 + r_2) mod 4`, `r = (r_4 + d) mod 4`) and option lookup (`L = opt_map(r_6)`).
   - **Under 100% Teacher Forcing (Stage 22A)**:
     - Gold `(a*, b*, s*, r*)` is in the prefix, so the pretrained model already predicts `(s*, r*, L*)` with `p ~ 0.95` -> per-position CE `-log(0.95) = 0.0513` nats -> total weighted `(s, r, L)` CE = `(10/24) * 0.0513 = 0.0214` nats.
     - Pretrained arithmetic and option lookup are **preserved**, and almost all gradient norm focuses cleanly on extracting `(a*, b*)` from the signal table!
   - **Under Stage 20 Detached Self Roll-In**:
     - On the ~75% of queries where the wrong prefix contradicts `(s*, r*, L*)`, the pretrained model puts `p ~ 0.05/3` on the gold target -> per-position CE `-log(0.05/3) = 4.0943` nats (**79.8x larger**!).
     - Expected weighted `(s, r, L)` CE = `(10/24) * (0.75 * 4.0943 + 0.25 * 0.0513) = 1.2848` nats (**~60.1x larger than TF!**), overwhelming the `(a, b)` addressing loss (`(8/24) * log(4) = 0.4621` nats) by **2.78-to-1** and applying direct anti-arithmetic gradients (`p - e_{y*}` with `p = 0.95` on the true modular sum!) that overwrite the host's pretrained arithmetic circuit.
   - This directly explains the Stage 20A L4 BF16 `d0_receipt.json` asymmetry:
     - `AB` (`K = 2`: `y_0, EOS` — zero downstream semantic tokens, `EOS` is prefix-independent): reached **`16/16`** at step 256!
     - `B1` (`K = 2`: zero downstream contradiction, harder 2-leaf addressing without S1 warmup): reached **`7/16`** at step 256.
     - `B2` (`K = 10` `SUM` + `JUMP`): collapsed to **`0/16`** at both step 128 and step 256.

3. **Wall-Clock Overhead Penalty**:
   - Stage 20's detached self roll-in + single-view `m_ref` parity recompute executed **3 model passes per view** (`roll-in decode` + `m_ref no_grad recompute` + `grad recompute`) across `16 pairs = 32 views/step`, costing `5,736.5s` (`22.4s/step`) for 256 `D0` steps on L4 BF16.
   - Stage 22A's 100% Teacher Forcing (`self_roll_in=False`, `margin_loss=False`, `8 pairs = 16 views/step`) requires **1 forward+backward per view** (~4–5x faster per step) with zero poisoned downstream supervision.

---

## Part (b): Exact Stage 20 `D0` Pool Composition & Reporting Blind Spot

Verified directly from `research/stage20_rcg_rnd/stage20_runner.py:2046-2060` (`cmd_run_arm_d0`) and `research/stage20_rcg_rnd/losses_rollin_s20.py:288-552` (`build_s20_composite_pair_pools`, `build_s2_step_batches`):

| Pool # | Pool Name (`S2` / `D0`) | Source Split | Roots in `D0` | Pairs / Root | Total Pool Pairs | Pairs / Step | Batch Share |
|---:|---|---|---:|---:|---:|---:|---:|
| 1 | `AT` (`AT_SIGN`, `AT_AXIS`, `AT_PHASE`, `AT_JUMP`) | `d0_atom` | 16 (4/class) | 1 | 16 | 4 (1/class) | 25.00% |
| 2 | `B1` | `d0_fit` | 16 | 6 | 96 | 3 | 18.75% |
| 3 | `AB` | `d0_fit` | 16 | 6 | 96 | 3 | 18.75% |
| 4 | `B2-jump` (`jump`) | `d0_fit` | 16 | 4 | 64 | 2 | 12.50% |
| 5 | `B2-comp` (`comp`) | `d0_fit` | 16 | 4 | 64 | 2 | 12.50% |
| 6 | `SEL` | `d0_sel` | 4 | 16 | 64 | 2 | 12.50% |
| **Total** | **6 pools** | — | — | — | **400 pairs** | **16 pairs/step** | **100.00%** |

Additional structural findings in `cmd_run_arm_d0`:
1. **No `S1` Warmup**: `cmd_run_arm_d0` initialized LoRA fresh (`init=20200`) instead of starting from an `S1` atomic-addressing checkpoint.
2. **Discarded Telemetry**: `evaluate_s20_main_panels` computed `B2.jump_strict_roots`, `B2.comp_strict_roots`, and `B2.sum_diagnostics`, but `stage20_runner.py:2104-2106` discarded all three and wrote only `{"B1": k1, "AB": kab, "B2": k2}` into `d0_receipt.json` with an unstructured `STOP_D0` status.
3. **Asymmetric `margin-softplus` on `B2-comp`**: In `losses_rollin_s20.py:376-378`, `T1` (`a` flips) entered margin set `D`, while `T2` (`b` flips, `a` unchanged) had `is_first_id_diff=False` and received zero margin loss.

---

## Stage 22A Design Remediations Implemented

1. **100% Teacher Forcing Locked**: `teacher_forcing=True`, `self_roll_in=False`, `scheduled_sampling=False`, `margin_loss=False` — pure unmasked full-vocab FP32 weighted CE on gold prefix `y_{<t}` (inductively exact-match equivalent to free-run argmax).
2. **Mandatory `A-S1` Warmup First (`160` steps)**: 5 tasks (`SIGN, AXIS, JUMP, PHASE, SEL`) x `128` roots with full 4-slot (`S0..S3`) support before `A-D0R` and `A-S2`.
3. **Clean `A-D0R` (`256` steps from `A-S1`) + Structured Stop Taxonomy**: Logs `B2-jump` and `B2-comp` separately plus conditional gold-prefix field diagnostics (`A_exact`, `B_exact_given_gold_A`, `S_exact_given_gold_AB`, `R_exact_given_gold_prefix`, `L_exact_given_gold_prefix`, `FORMAT_exact`, `FREE_10ID_exact`) and classifies any failure into `STOP_ADDRESS | STOP_ARITHMETIC | STOP_OPTION_MAP | STOP_FORMAT | STOP_IMPLEMENTATION`.
4. **Isolated `A-S2` (`256` steps from `A-S1`, NEVER from `A-D0R`)**: 4 balanced flows (`B1`, `B_ABST`, `B2-jump`, `B2-comp`), `2` pairs/flow/step (`25%` each), with all 32 `(k1, k2, d)` combos balanced `8x` each in `B2-comp`.
