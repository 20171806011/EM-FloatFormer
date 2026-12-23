# R304 Gate 1 Audit & Cloud CI Report (PASS)

- **Timestamp (UTC)**: 2026-12-22T06:21:39Z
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
- paper1_cap_core: 2-pass pdflatex OK (PDF 636968 bytes, sha256=e581f9c1251ae065..., overfull>10pt=0)
- Parity OK: paper1_cap_core/main.tex (110373 bytes, sha256=2de3cf1b2370...)
- Parity OK: paper1_cap_core/main.pdf (636968 bytes, sha256=3f4f2c786a63...)
- paper2_analytical: 2-pass pdflatex OK (PDF 587148 bytes, sha256=6e9008941ad80466..., overfull>10pt=0)
- Parity OK: paper2_analytical/main.tex (85334 bytes, sha256=420c26adbd0b...)
- Parity OK: paper2_analytical/main.pdf (587148 bytes, sha256=5a8cc5afda5b...)

### [PASS] Cross-Deliverable Consistency
- All 4 `R304S79.*` citations in Paper 1 exist verbatim in `.lean` sources.
- All 13 archive constants & SHA-256 digests verified against archive and Papers 1 & 2.

## Cloud CI Run Details

- **Workflow**: `.github/workflows/r304-lean-and-audit.yml`
- **Branch**: `research/r304-formalization-and-papers`
- **Commit SHA**: `c3c6b5d8d0b62b78143ff7c34a4baa371b5e3bd6`
- **Run ID**: `50989024963`
- **Run URL**: https://github.com/20171806011/EM-FloatFormer/actions/runs/50989024963
- **Status / Conclusion**: `completed` / `success`
- **CI Exit Code**: `0`

## Static Pre-Flight, LaTeX & Cross-Deliverable Audit Summary

### [PASS] Cloud CI Axiom Audit Log
- All 26 §4.5 theorems verified in CI log with axioms subset of ['Classical.choice', 'Quot.sound', 'propext'].
- 'R304S79.Structure.no_incoming_scc_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.extremal_is_scc' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.pa_forward_determines_backward' depends on axioms: [propext, Quot.sound]
- 'R304S79.Structure.pa_backward_determines_forward' depends on axioms: [propext, Quot.sound]
- 'R304S79.Structure.Omega_part_eq_one_of_isPADecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.reducible_eq_one_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.rewrite_expectation_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.extremal_no_unary_const' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.sum_GA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Structure.sum_GB_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Entropy.gibbs_variational_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Entropy.adaptive_order_entropy_le_logloss' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Entropy.reporting_channel_loss_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Entropy.y_root_union_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Entropy.x_root_extra_hint_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Entropy.thinning_layer_regularity' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.unilateral_edge_charge_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.reciprocal_pair_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.delayed_host_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.two_site_cond_expectation' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.bilinear_grid_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.tail_pos_step' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.Bounds.tail_neg_step' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.MainTheorem.extremal_scc_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.MainTheorem.omega_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.MainTheorem.scc_eq_one_is_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.MainTheorem.omega_eq_one_iff_PA' depends on axioms: [propext, Classical.choice, Quot.sound]
- 'R304S79.MainTheorem.one_shot_converse_and_kl_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
