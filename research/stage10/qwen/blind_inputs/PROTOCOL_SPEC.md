# EM-FloatFormer Stage 10 — Public Physical Query & Output Protocol Specification

This document specifies the **complete public physical semantics, natural-language query conventions, structured output grammar, and emit submission schema** for the Stage 10 Step 2 benchmark (`research/stage10/qwen/blind_inputs/`).

Both neural models (`S0`, `S2`, `S3`, and ablations) and the honest rule-based baseline (`A3`) consume **only** the 34-byte physical record packet (`packet_hex`), the raw natural-language `prompt`, and this public specification. No hidden ASTs, unquantized channels, or private labels are provided.

---

## 1. Physical Record Packet (34 Bytes)

Every physical record is encoded by `research/stage10/common/contracts.py` (`pack_record_packet` / `unpack_record_packet`) as an exact 34-byte payload (`packet_hex`: 68 lowercase hex characters):

- **Bytes `0..15`** (`16 x int8`): Old-window `U3` gauge-invariant quotient coordinates $q_{\mathrm{old}} \in \mathbb{C}^8$, interleaved as `[re0, im0, re1, im1, ..., re7, im7]`, decoded as `int8 / 32.0`.
- **Bytes `16..31`** (`16 x int8`): Safe/new-window `U3` gauge-invariant quotient coordinates $q_{\mathrm{safe}} \in \mathbb{C}^8$, interleaved as `[re0, im0, ..., re7, im7]`, decoded as `int8 / 32.0`.
- **Byte `32`** (`flags_0`, `uint8` bitfield):
  - `0x01`: `valid_old`
  - `0x02`: `valid_new`
  - `0x04`: `cone_pass` (U5 safety cone)
  - `0x08`: `residual_pass` (U5 multi-pilot orthogonal residual check)
  - `0x10`: `update_accepted` (trusted channel update active; `W_safe` incorporates the new window shape)
  - `0x20`: `fallback_used` (update rejected; `W_safe` falls back to `W_old`)
  - `0x40`: `low_anchor_flag` (anchor magnitude below `eps_anchor = 1e-3`)
  - `0x80`: `reserved` (must be `0`)
- **Byte `33`** (`flags_1`, `uint8`):
  - Low 4 bits (`0x0F`): `alpha_level` in `0..15` (`alpha_safe = alpha_level / 15.0`).
  - High 4 bits (`(flags_1 >> 4) & 0x0F`): public mode code (`1 = fallback_only`, `2 = shape_update`, etc.).

The packet defines two diagonal linear operators in the canonical 8-mode basis $\{e_0, \dots, e_7\}$:
$$
W_{\mathrm{old}} = \operatorname{diag}(q_{\mathrm{old}}), \qquad W_{\mathrm{safe}} = \operatorname{diag}(q_{\mathrm{safe}}),
$$
and a boolean trusted-update status `trusted = bool(flags_0 & 0x10)` (`update_accepted`).

---

## 2. Continuous Waveform Notation & Physical Quantities

Waveforms (probes) are named `P`, `A`, `B`, or `C` in natural-language prompts and written as continuous fixed-decimal complex linear combinations of basis vectors `e0`..`e7`:
- Real term: `0.83e1` or `-0.54e5` (optional `*`, e.g., `0.83*e1`).
- Imaginary term: `0.62ie6` or `-0.45ie2` meaning $+0.62i\,e_6$ or $-0.45i\,e_2$.
- Example: `A=0.83e1-0.54e5`, `B=0.71e2+0.62ie6`.

For any nonzero waveform $v \in \mathbb{C}^8$ and window operator $W \in \{W_{\mathrm{old}}, W_{\mathrm{safe}}\}$:
- **Normalized response amplitude**:
  $$
  \operatorname{amp}(W, v) = \frac{\|W v\|_2}{\|v\|_2} = \frac{\sqrt{\sum_{j=0}^{7} |W_j v_j|^2}}{\sqrt{\sum_{j=0}^{7} |v_j|^2}}.
  $$
- **Normalized output power**:
  $$
  \operatorname{pow}(W, v) = \frac{\|W v\|_2^2}{\|v\|_2^2} = \operatorname{amp}(W, v)^2.
  $$

### Tie-Breaking & Pre-Registered Margin Rule
- Threshold comparison: `amp(W, v) >= T` evaluates to `HI` (`YES`); strictly `< T` evaluates to `LO` (`NO`).
- Pairwise power comparison (`A` vs `B`): on exact equality, ties break upward to `A`.
- All benchmark instances are filtered prior to model execution so that every step decision agrees between the 34-byte quantized packet and the underlying unquantized channel with strict amplitude margin `>= 0.12` and pairwise power gap `>= 0.15` (zero quantization collisions or ties).

---

## 3. Public State-Dependent Waveform & Control Operations

Multi-step tasks compose the following public physical steps in strict sequential order:

| Step Type | Public Meaning | Emitted Step Token |
|---|---|---|
| Amplitude threshold check | Test `amp(window, v) >= T` | `HI` (if `>= T`) or `LO` (if `< T`) |
| Pairwise power selection (stronger / higher power) | Pick `argmax` of `pow(window, A)` vs `pow(window, B)` | `A` or `B` |
| Pairwise power selection (weaker / lower power) | Pick `argmin` of `pow(window, A)` vs `pow(window, B)` | `A` or `B` |
| Trusted-update gate | Check `update_accepted` bit (`0x10`) | `SAFE` (accepted) or `OLD` (fallback) |
| Coherent sum (`MIX`) | `v_next = v + C` (or `A + B`) | `MIX` |
| Coherent difference (`DIFF`) | `v_next = v - C` (or `A - B`) | `DIFF` |
| Quadrature mix (`QMIX`) | `v_next = v + i * C` (or `A + i * B`) | `QMIX` |
| Preserve unchanged (`KEEP`) | `v_next = v` | `KEEP` |
| Switch to alternate/runner-up (`SWAP`) | `v_next = loser` (the unselected waveform from Step 1) | `SWAP` |

Final decision rules (`ANS:YES` / `ANS:NO` or `ANS:A` / `ANS:B`):
- **Direct**: `HI -> YES`, `LO -> NO` (or winning waveform `A`/`B` for atomic comparison).
- **Conditional reversal**: When instructed to invert/flip/reverse if `B` won Step 1 (`S1=B`), output `YES` iff `HI` for `S1=A`, and `YES` iff `LO` for `S1=B`.
- **Conflict retention**: When checking two thresholds (`S3` and `S4`), if `S3 == S4`, answer `YES` iff `HI`; if `S3 != S4` (conflict), follow `S3` when update is trusted (`update_accepted == True`) and retain `S4` on fallback (`update_accepted == False`).
- **Agreement / disagreement**: `S3 == S4` (`agreement` / `match`) or `S3 != S4` (`conflict` / `disagreement`), optionally conditioned on `S1` as explicitly stated in the prompt.

---

## 4. Exact Structured Output Grammar & Context Budget

- **Context budget**: `max_ctx = 128` tokens (8 fixed carrier slots + prompt `<= 96` tokens + `<= 24` generated tokens; greedy decoding).
- **Canonical output format** (single line, space-separated uppercase `KEY:VAL` fields, no trailing prose):
  - **Atomic (1-step)**:
    - Amplitude threshold (P1): `S1:HI ANS:YES` or `S1:LO ANS:NO`
    - Power comparison (P2): `S1:A ANS:A` or `S1:B ANS:B`
    - Trusted-update gated check (P3): `S1:SAFE ANS:YES` / `S1:SAFE ANS:NO` / `S1:OLD ANS:YES` / `S1:OLD ANS:NO`
  - **2-step composite**: `S1:<val> S2:<val> ANS:<YES|NO>`
  - **3-step composite**: `S1:<val> S2:<val> S3:<val> ANS:<YES|NO>`
  - **4-step composite**: `S1:<val> S2:<val> S3:<val> S4:<val> ANS:<YES|NO>`
- **Public equivalence normalization (scorer policy)**:
  - The adjudicator strips leading/trailing whitespace, takes the first non-empty line, collapses repeated spaces, allows optional semicolons or pipes between fields (`S1:A; S2:MIX; ANS:YES` normalizes identically to `S1:A S2:MIX ANS:YES`), and normalizes ASCII case to uppercase.
  - **Zero step completion**: If any required step field (`S1..Sk`) or `ANS` is missing, malformed, or wrong, full-trajectory exact match is `0`. The scorer never computes missing steps on behalf of the model.

---

## 5. Blind Input Files & Paired Control Fields

Files in `research/stage10/qwen/blind_inputs/`:

| File | Rows | Role | Targets Included? |
|---|---:|---|---|
| `train_atomic.jsonl` | 2,048 | Stage 1 atomic training (max 2,048 cap) | Yes |
| `dev_atomic.jsonl` | 256 | Stage 1 atomic dev + paired controls | Yes |
| `train_composite.jsonl` | 2,048 | Stage 2 composite training (max 2,048 cap) | Yes |
| `dev_composite.jsonl` | 256 | Stage 2 composite dev + paired controls | Yes |
| `dev_causal_multi_query.jsonl` | 64 | Dev causal multi-query & intervention check | Yes |
| `gate0_pure_text_128.jsonl` | 128 | Gate 0 pure-text exact invariance (zero RF slots) | Label-free |
| `gate1_blind_256.jsonl` | 256 | Gate 1 blind atomic evaluation + paired controls | Label-free |
| `gate1_final_recheck_256.jsonl` | 256 | Gate 1 final-checkpoint atomic recheck | Label-free |
| `gate2_blind_512_batch1.jsonl` | 512 | Gate 2 blind unseen composite batch 1 + paired controls | Label-free |
| `gate2_causal_multi_query_128.jsonl` | 128 | Gate 2 causal multi-query & targeted step-intervention suite | Label-free |

Each paired-control blind evaluation row provides:
- `packet_hex`: primary 34-byte physical record packet (`S3`, `S2`, `A3`).
- `packet_erased_hex`: `A5_erased` (all 34 bytes zeroed).
- `packet_erased_keep_flags_hex`: `A5_erased_keep_flags` (bytes `0..31` zeroed, bytes `32..33` preserved).
- `packet_swapped_hex`: `A5_swapped` (stratified by SNR stratum and `update_accepted` without label cherry-picking).

On `gate2_causal_multi_query_128.jsonl`, rows with `causal_block == "step_intervention"` additionally provide label-free `donor_packet_hex` and `target_step` (`1` or `2`) specifying the cross-record gate-offset swap step.

---

## 6. Emit Submission Format for Blind Adjudication

Workers submit frozen predictions + emit manifests validated by `contracts.build_emit_manifest`:
1. **Prediction JSONL per arm** (e.g., `S3`, `S0`, `A5_erased`, `A5_erased_keep_flags`, `A5_swapped`, `A3`, `S2`, `S3_no_dynread`, `S3_static_prefix`, `S3_fixed_qt`, `S3_alpha_only`, `S3_beta_only`, `S3_both_off`, `S3_additive_bridge`):
   - One JSON object per row: `{"example_id": "...", "raw_output": "S1:... ANS:..."}`.
   - For `step_intervention` rows, submit both baseline `raw_output` and `intervened_raw_output`.
2. **Gate 0 Report JSON**:
   - Exact elementwise equality booleans (`prefill_logits_bitwise_equal`, `decode_logits_bitwise_equal`, `tokens_exact_equal`), `max_abs_logit_diff`, `max_kl_nat`, `mean_kl_nat`, plus matched-vs-neutral carrier conditional KL (`mean`, `p50`, `p95`, `max`).
3. **Internal Numerical Kernel Audit JSONL** (`kernel_audit.jsonl`):
   - Sampled forward-pass records with `{"example_id": "...", "step": 1, "dtype": "bfloat16"|"float32", "packet_hex": "...", "q_t_real_16": [...], "u_t_reported_real_32": [...], "gate_input_34_reported": [...]}`.
   - The Blind Auditor independently recomputes `contracts.apply_diagonal_operator(pkt, q_t)` and verifies exact numerical agreement.
