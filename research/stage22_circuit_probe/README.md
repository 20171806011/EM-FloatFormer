# Stage 22 Track 1A Circuit Probing Suite (`research/stage22_circuit_probe`)

Publication-grade mechanistic interpretability and causal circuit probing suite for **`Qwen3.5-4B`** (hybrid 32-layer topology: 24 GatedDeltaNet recurrent layers + 8 Full-Attention layers `{3, 7, 11, 15, 19, 23, 27, 31}`, `partial_rotary_factor=0.25`, `mamba_ssm_dtype="float32"`) on Track 1A 2-hop addressing (`a`, `b`, `s = (a+b) mod 4`, `r = (s+delta) mod 4`, `L = option_map[r]`).

## Scope & Guardrails

- Strictly read-only / non-invasive against frozen checkpoints, historical stages, and `blind64` (never accessed here).
- Pure LF (`\n`), UTF-8 without BOM, finite JSON only (`allow_nan=False`), zero host paths/usernames/emails, zero bytecode cache dirs, POSIX-sorted `SHA256SUMS`.
- Single-thread deterministic CPU verification (`torch.set_num_threads(1)`), using PyTorch FP64 `torch.linalg.svdvals` / `torch.linalg.svd` (zero `np.linalg.svd` OpenMP clash on Windows).
- Optional read-only adapter `roots_from_s22a_v2_items` interoperates with `research/stage22_host_1a_v2` `S22AV2SumEvalItem` 4-view cohorts (`CLEAN`, `T1`, `T2`, `T12` -> canonicalized `T1&T2`).

## Probes Implemented (`two_hop_circuit_probe.py`)

| Component | Entry Point(s) | Key Metrics & Guarantees |
|---|---|---|
| **(a) Gradient Energy & `L7/L31` Profiler** | `profile_model_gradient_energy`, `profile_receipt_gradient_energy` | Separates GDN (24 layers) vs Full-Attention (8 layers), reports `energy_share_ratio_of_sums` & `energy_share_mean_of_ratios`, early `L3..L15` concentration, `L7/L31` mean-norm / temporal-RMS / param-RMS / energy ratios, `exceeds_10x_rms`. Preserves sparsity on 8-FA-layer receipts (`gdn` fields = `None`, never fabricated!). |
| **(b) Attention-Head Retrieval Attribution** | `compute_attention_head_attribution`, `compute_head_ablation_sensitivity` | Full-Attention-only per-`(layer, head)` mass on `hop1_evidence_span`, `hop2_evidence_span`, `pos_a` relay, `distractor_span`, and `prefix_sink_span`; selectivity, entropy (nats), Gini concentration, Attn-Grad (`attn * |dL/d_attn|` and signed `attn * dL/d_attn`), role classification (`hop1_retriever`, `hop2_retriever`, `relay_a_to_b`, `sink_or_format`, `diffuse`), and optional head zero-ablation logit drop. |
| **(c) Causal Activation Patching** | `run_causal_activation_patching`, `classify_circuit_probe_verdict` | PyTorch `register_forward_hook` interchange intervention patching `pos_a`, `pos_b`, or `pos_a_and_pos_b` residual streams from counterfactual `T1`, `T2`, and `T1&T2` views into `CLEAN`. Separates targeted `flip_to_donor_rate` from `flip_away_from_clean_rate` and `non_target_corrupt_rate`, tracks **factored partial-composition targets** on `T1&T2` (`s = (a_donor + b_clean) mod 4`), checks `a -> b -> s -> r -> L` chain consistency, normalized indirect effect (logit-diff recovery), exact SciPy-free Clopper-Pearson 95% CIs, and exact McNemar counts. Fail-closed verdicts distinguish `PASS_CAUSAL_FACTORED_TWO_HOP` from `CIRCUIT_UNGROUNDED_OR_PRIOR_BOUND`, `CIRCUIT_SHORTCUT_BROKEN_CHAIN`, and `CIRCUIT_ENTANGLED_OR_NON_SPECIFIC`. |
| **(d) GDN Recurrent State Rank & Spectrum** | `analyze_matrix_spectrum`, `probe_gdn_recurrent_states` | Exact FP64 SVD over GDN recurrent states `S_t`: Roy-Vetterli Shannon eRank, normalized eRank, stable rank, participation ratio, energy ranks `(90, 95, 99)`, numerical rank, top-1 energy fraction, log-log spectral decay slope, finite-safe capped condition number, temporal norm/rank trajectories (`after_hop1 -> pos_a`, `after_hop2 -> pos_b`), cross-view perturbation rank (`Delta S_T1`, `Delta S_T2`, `Delta S_T1&T2`), and Frobenius / principal-angle subspace alignment between `T1` and `T2`. |
| **(e) Mock Surrogate & CLI** | `HybridQwen35MockModel`, `run_full_mock_probe`, `main` | Compact 32-layer hybrid CPU surrogate (24 `MockGDNLayer` FP32 delta-rule recurrences + 8 `MockFullAttentionLayer` GQA partial-RoPE layers) with three regimes: `grounded` (positive control), `memorizer` (prior/backup negative control), and `shortcut_suffix` (broken causal-chain negative control). |

## Quick Usage

```bash
# Run unit & hygiene test suite (fast single-thread CPU)
python -B -m unittest -v research.stage22_circuit_probe.tests.test_circuit_probe

# End-to-end deterministic --mock CLI (grounded / memorizer / shortcut_suffix)
python -B -m research.stage22_circuit_probe.two_hop_circuit_probe --mock --circuit-mode grounded
python -B -m research.stage22_circuit_probe.two_hop_circuit_probe --mock --circuit-mode memorizer
python -B -m research.stage22_circuit_probe.two_hop_circuit_probe --mock --circuit-mode shortcut_suffix

# Read-only gradient energy audit of any Stage 22 training receipt JSON
python -B -m research.stage22_circuit_probe.two_hop_circuit_probe --receipt-json <path/to/receipt.json> --step-window 193 256
```

## Notes for Real `Qwen3.5-4B` Checkpoints

1. For live `transformers` checkpoints, pass `model.model.layers` (or equivalent 32-layer module sequence) directly into `profile_model_gradient_energy` and `run_causal_activation_patching` with a custom `encode_fn` and `extract_logits_fn` mapping prompt token IDs to `[B, 4]` variable logits over `{a, b, s, r, L}`.
2. `a_d0r_receipt.json`-style logs record only the 8 Full-Attention LoRA layers `{3, 7, 11, 15, 19, 23, 27, 31}`; `profile_receipt_gradient_energy` intentionally reports the 24 GDN layers under `missing_layers` and sets GDN summary shares to `None` until live GDN-layer gradients are recorded.
3. Interpreting `L7/L31 > 10x`: compare across codecs (`base352`, `dense155`, `arrow_colon_209`) and against pure-attention `Qwen2.5-3B` (`S5`) before attributing early-layer concentration specifically to GDN recurrence vs general 2-hop induction depth.

## Files

- [`__init__.py`](__init__.py): Locked Qwen3.5-4B hybrid topology and counterfactual constants.
- [`two_hop_circuit_probe.py`](two_hop_circuit_probe.py): Full probing suite, surrogate model, exact discrete statistics, and CLI.
- [`tests/__init__.py`](tests/__init__.py): Test package marker.
- [`tests/test_circuit_probe.py`](tests/test_circuit_probe.py): Fast CPU unit, negative-control, mathematical identity, and hygiene tests.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest covering every file in this package (excluding `SHA256SUMS`).
