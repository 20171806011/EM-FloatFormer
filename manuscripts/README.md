# EM-FloatFormer Research Manuscripts, Proofs, Counterexamples & Negative Results Archive

> **Open Scientific Ethos:** We publish **both proved theorems and honest failures, explicit counterexamples, non-tightness witnesses, red-team critiques, intermediate audit passes, and open boundaries** alongside our machine-checked Lean 4.36.0 + Mathlib4 formalizations, so independent readers can cross-check every prose derivation against formal Lean proof terms and inspect every dead end we encountered.

## Side-by-Side Cross-Reference: Research Manuscripts vs. Lean 4.36.0 Formalizations

| Pillar | Manuscript Directory (This Archive) | Lean 4.36.0 Branch & Cloud CI | Files / Size | Key Negative Results, Counterexamples & Open Boundaries Preserved |
| :--- | :--- | :--- | :---: | :--- |
| **1. M01 v2.0** (Inverse Parameter Editing & Causal Neuron Localization) | [`01_M01_v2_Inverse_Editing/`](./01_M01_v2_Inverse_Editing/) | [`formalization/m01-v2-lean4`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/m01-v2-lean4) (Green Run `52521997695`, 12/12 thms, 0 sorry/axioms) | 5 files (214.9 KB) | Multi-channel Matrix-PEP strict non-tightness counterexample ($p=1,m=2,M=2$, `CERTIFIED_OUTER`); polysemantic superposition counterexample (`cri_ratio = 3.2 > 1`); deterministic kink gap open boundary |
| **2. R304-L2** (Memory Compression vs. Active Re-Read Limit Law) | [`02_R304_L2_Memory_Reread/`](./02_R304_L2_Memory_Reread/) | [`formalization/r304-l2-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/r304-l2-lean4-full) (Green Run `52555646103`, 0 sorry/axioms) | 376 files (2895.4 KB) | Full `stages/` constant audits and `records/` failure logs (`baseline_dyadicfail.txt`, `baseline_flowfail.txt`, etc.), non-tight constant gaps, and frontier obstructions |
| **3. UMT-1** (Unified Master Theorem of Quotient-Restricted Learning) | [`03_UMT1_Unified_Master_Theorem/`](./03_UMT1_Unified_Master_Theorem/) | [`formalization/umt1-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt1-lean4-full) (Green Run `52704236440`, 0 sorry/axioms) | 83 files (2712.5 KB) | All 9 audit passes (`stages/AUDIT_pass1..9*`), `RESEARCH_zero_reserve.md`, `RESEARCH_heterogeneous.md`, and exact scope boundaries in `UMT_ACCEPTANCE_MATRIX.md` |
| **4. UMT-2** (Theory A Minimum Memory & Decidability Separation) | [`04_UMT2_TheoryA_Decidability/`](./04_UMT2_TheoryA_Decidability/) | [`formalization/umt2-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt2-lean4-full) *(final CI clearance in progress)* | 53 files (3738.3 KB) | Referee critiques (`stages/M4_sparse_referee.md`, `M4_W_referee.md`), undecidability vs. decidability cutpoint counterexamples, and conditional reduction boundaries |
| **5. UMT-3** (Continuous Gauge Limits, Streaming GDN & Co-Channel Separation) | [`05_UMT3_Continuous_Gauge_Limits/`](./05_UMT3_Continuous_Gauge_Limits/) | [`formalization/umt3-lean4-full`](https://github.com/20171806011/EM-FloatFormer/tree/formalization/umt3-lean4-full) (Green Run `52576948443`, 0 sorry/axioms) | 62 files (1391.4 KB) | Full `stages/` proofs, numerical/asymptotic obstruction checks, hardware deconfounding rank-loss boundary, and co-channel non-identifiability conditions |
| **6. AGY-1** (Hierarchical Mondrian Conformal Open-Set Discovery) | [`06_AGY1_Hierarchical_Conformal/`](./06_AGY1_Hierarchical_Conformal/) | Implemented in `Qwen3.5-4B-EM v5.0` | 4 files (77.1 KB) | Exact finite-sample impossibility threshold $m_c < \lceil 1/\alpha \rceil - 1$ for flat Mondrian calibration and honest tail-leaf abstention |
| **7. AGY-2** (Red-Team Audit & Zero-Hallucination Literature Priority Matrix) | [`07_AGY2_RedTeam_And_Literature/`](./07_AGY2_RedTeam_And_Literature/) | Independent adversarial audit + 58 verified BibTeX refs | 5 files (117.2 KB) | **Full adversarial red-team report** (`REDTEAM_AUDIT_REPORT.md`) enumerating overclaims, fragile assumptions, failure modes, and referee attack vectors across all pillars |
| **8. Unified Theory Prep** (Master Object, Glossary, Theory B-1780 & Blueprint) | [`08_Unified_Theory_Prep/`](./08_Unified_Theory_Prep/) | Pre-integration master bridge | 7 files (197.0 KB) | Cross-pillar symbol reconciliation, `THEORY_B_1780_DIGEST.md`, `BRIDGE_L2_THEORY_B_SPEC.md`, and `SDR_BRIDGE_EXPERIMENTS_REPORT.md` |

## Companion Co-Located Manuscripts Inside Each Lean 4 Branch

In addition to this unified archive branch (`research/theory-manuscripts-and-negative-results-20261231`), each finalized Lean 4.36.0 branch also carries its own complete prose manuscript, acceptance matrix, and intermediate audit/failure logs directly alongside its `.lean` files:

- `formalization/m01-v2-lean4` -> `formalization/m01_v2_lean4/manuscript/`
- `formalization/r304-l2-lean4-full` -> `formalization/r304_l2_lean4/manuscript/`
- `formalization/umt1-lean4-full` -> `formalization/umt1_lean4/manuscript/`
- `formalization/umt3-lean4-full` -> `formalization/umt3_lean4/manuscript/`
- `formalization/umt2-lean4-full` -> co-located copy will be synced as soon as the final Lean 4 CI pass clears; full prose manuscript + `stages/` are already published right here in [`04_UMT2_TheoryA_Decidability/`](./04_UMT2_TheoryA_Decidability/).

---
*Sanitization & Reproducibility Notice: All files in this archive were normalized to UTF-8 LF and audited to remove local filesystem paths while preserving every mathematical statement, proof, counterexample, audit pass, and failure log verbatim.*
