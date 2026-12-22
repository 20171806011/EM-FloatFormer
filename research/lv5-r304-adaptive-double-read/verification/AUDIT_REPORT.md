# R304 Gate 1 Audit & Cloud CI Report (FAIL)

- **Timestamp (UTC)**: 2026-12-22T05:46:00Z
- **Authoring Root**: `C:\Users\李则徐\.gemini\antigravity\scratch\r304_formalization_and_papers`
- **Worktree Root**: `C:\Users\李则徐\.gemini\antigravity\scratch\EM-FloatFormer-r304-formalization`

## Static Pre-Flight, LaTeX & Cross-Deliverable Audit Summary

### [PASS] Lean Static Pre-Flight
- Checked 6 .lean files for UTF-8 no-BOM, forbidden tokens, and minimal imports.
- All 47 §4.5 Lean symbols verified verbatim in their modules.
- R304S79/AxiomAudit.lean covers all 26 §4.5 theorems.
- Byte-for-byte mirror parity confirmed across 10 files in lean4/.
- CI workflow present and valid: .github/workflows/r304-lean-and-audit.yml

### [PASS] LaTeX Build & Parity
- paper1_cap_core: 2-pass pdflatex OK (PDF 636968 bytes, sha256=1f6a5c84dc77d3cf..., overfull>10pt=0)
- Parity OK: paper1_cap_core/main.tex (110373 bytes, sha256=2de3cf1b2370...)
- Parity OK: paper1_cap_core/main.pdf (636968 bytes, sha256=3f4f2c786a63...)
- paper2_analytical: 2-pass pdflatex OK (PDF 587148 bytes, sha256=69059750e28edd7b..., overfull>10pt=0)
- Parity OK: paper2_analytical/main.tex (85334 bytes, sha256=420c26adbd0b...)
- Parity OK: paper2_analytical/main.pdf (587148 bytes, sha256=5a8cc5afda5b...)

### [PASS] Cross-Deliverable Consistency
- All 4 `R304S79.*` citations in Paper 1 exist verbatim in `.lean` sources.
- All 13 archive constants & SHA-256 digests verified against archive and Papers 1 & 2.

## Cloud CI Run Details

- **CI Exit Code**: `1`

## Static Pre-Flight, LaTeX & Cross-Deliverable Audit Summary

### [FAIL] Cloud CI Axiom Audit Log
- Forbidden axiom `sorryAx` detected in CI log!
- CI log missing `#print axioms` output for: R304S79.Structure.no_incoming_scc_factorization, R304S79.Structure.extremal_is_scc, R304S79.Structure.pa_forward_determines_backward, R304S79.Structure.reducible_eq_one_decomposition, R304S79.Structure.rewrite_expectation_le_zero, R304S79.Structure.extremal_no_unary_const, R304S79.Structure.sum_GA_nonneg, R304S79.Structure.sum_GB_nonneg, R304S79.Entropy.gibbs_variational_identity, R304S79.Entropy.adaptive_order_entropy_le_logloss, R304S79.Entropy.reporting_channel_loss_identity, R304S79.Entropy.y_root_union_bound, R304S79.Entropy.x_root_extra_hint_prob, R304S79.Entropy.thinning_layer_regularity, R304S79.Bounds.unilateral_edge_charge_bound, R304S79.Bounds.reciprocal_pair_sum_zero, R304S79.Bounds.delayed_host_sum_zero, R304S79.Bounds.two_site_cond_expectation, R304S79.Bounds.bilinear_grid_nonneg, R304S79.Bounds.tail_pos_step, R304S79.Bounds.tail_neg_step, R304S79.MainTheorem.extremal_scc_impossible, R304S79.MainTheorem.omega_le_one, R304S79.MainTheorem.scc_eq_one_is_PA, R304S79.MainTheorem.omega_eq_one_iff_PA, R304S79.MainTheorem.one_shot_converse_and_kl_decomposition
