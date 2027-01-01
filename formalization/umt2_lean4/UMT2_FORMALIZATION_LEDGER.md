# UMT-2 Lean 4.36.0 Formalization Ledger

## 1. Overview & Verification Posture

This ledger records every formalized claim across the UMT-2 Lean 4.36.0 + Mathlib
workspace (`formalization/umt2_lean4/`), mapping each result to its exact Lean constant,
source module, and honest scope classification:

- **`[Full General]`**: Proved over arbitrary finite parameters/tables (`LossTable`,
  `RawLossTable`, `MetricLossTable`, arbitrary block lengths `b : ℕ+`, arbitrary budgets
  `D : ℚ`, or the full finite DAG / `PermTest` compiler) with no auxiliary axioms and no
  unproved external promise parameters.
- **`[Core Structural/Conditional Kernel + Exact Witness]`**: Proved completely inside Lean
  from explicit theorem hypotheses (such as `hS : BCVIIPromise C`, `hSrc : Step2ConvexSource`,
  `hComp : Step2ConvexSourceComputable`, `SinglePriceConflictSpec`), finite-domain /
  nonuniform existence, or exact verified concrete witness tables (`2x1x2`, `6x6x3`, `3x4x2`,
  `3x2x3`, `100x30x3`, `50x18x2`, `54x54`, `witnessK2`).

**Zero Custom Axioms Policy**: Neither `UMT2` nor any imported chapter module introduces
`axiom`, `opaque`, `sorry`, `admit`, or `native_decide`. Every audited theorem in `UMT2.lean`
uses only the standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`, or
none). External dependence on Bowen-Chapman-Vidick II (`S`, Theorem 2.31 / `BCVIIPromise`)
and the Chapter 7 pre-metric convex source interface (`Step2ConvexSource`) is carried
explicitly as theorem hypotheses.

---

## 2. Explicit External Interfaces & Excluded Boundaries

| Boundary / External Dependency | Lean Representation & Scope | Honest Status |
|---|---|---|
| Bowen-Chapman-Vidick II (`S`, Thm 2.31) | `structure BCVIIPromise (C : ComputableModel)` in `UMT2.Basic` | External hypothesis `(hS : BCVIIPromise C)` passed explicitly to all `Ch04` and `Ch07` completeness/hardness reductions; never assumed as a Lean `axiom`. |
| Ch07 pre-metric convex source (`§7.5 + §19`) | `Step2ConvexSource` and `Step2ConvexSourceComputable` in `UMT2.Ch07_CutpointSeparationBelowL` | Explicit hypothesis alongside `(hS : BCVIIPromise C)` in `step6_yes_no_gap_and_input_completeness_cond` and the `input_cut_*` below-`L` completeness theorems. |
| `H = 2L` endpoint exclusion (`§21.5`) | `UMT2.boundary_H_eq_2L_forces_neg_cM` | Excluded from the `L < H < 2L` below-`L` cutpoint separation theorem; Lean explicitly proves that `H = 2L` forces nonpositive/negative curvature coefficient `cM ≤ 0`. |
| `Pi^0_2` exclusion below `L` (`0 < D < L`) | Documented boundary alongside `metric_rat_lt_in_Sigma01` / `metric_rat_ge_in_Pi01` | Below `L`, fixed/input cutpoints split cleanly (`Sigma01` vs `Pi01`, decidable for fixed cutpoints); `Pi^0_2` (`R_J <= r`, `R_J = r`) completeness does **not** hold below `L` and is explicitly excluded. |
| Fixed positive cutpoint + fixed positive margin on unbounded shapes (`§7.2`, `§18.8`) | `bounded_alphabet_nonuniform_decidability` (bounded alphabet); `fixed_cutpoint_decidable_below_L` (metric below `L`) | Unbounded-shape fixed-cutpoint + fixed-margin decidability remains open/unsettled for general `LossTable`s and is not claimed; only bounded-alphabet nonuniform decidability (`Ch04`) and below-`L` metric fixed-cutpoint nonuniform decidability (`Ch07`) are proved. |
| Nonuniform finite cutoff lookup below `L` | `UMT2.fixed_cutpoint_decidable_below_L` (`Ch07`) | Proves `∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧ ...` via finite lookup below `M_star` (nonuniform existence, not a uniform algorithm computing `M_star`). |
| 3-action binary tables (`T.A = 3`, `c ∈ {0, 1}`) | `UMT2.witness_100x30x3_gap` (`Ch05`) | Proves non-additivity (`2^(sCrit/3) * V_b < ...`) via the `100x30x3` witness; 3-action binary **undecidability** (`§19.4-19.5`) is **not** claimed. |

---

## 3. Module-by-Module Claim Ledger

### 3.0 `UMT2.Basic` — Shared Core Structures, Information Primitives & Computability Anchors

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.rowNormalize_bounds_and_zero` | `[Full General]` | Affine row normalization of `RawLossTable` into `[0, 1]` with per-`(x, q)` zero minimum. |
| `UMT2.g_le_gHat` | `[Full General]` | Upper-concave envelope bound `g T p <= gHat T p` for every probability distribution `p`. |
| `UMT2.gHat_le_one` | `[Full General]` | Normalization upper bound `gHat T p <= 1` on the simplex. |
| `UMT2.klDiv_nonneg` | `[Full General]` | Gibbs' inequality `0 <= klDiv p q` under absolute continuity `p x ≠ 0 → 0 < q x`. |
| `UMT2.binEntropy_bounds` | `[Full General]` | Bounds `0 <= binEntropy x <= 1` for `x ∈ [0, 1]`. |
| `UMT2.fracCover_ge_one` | `[Full General]` | Lower bound `1 <= fracCover H` for nonempty hypergraphs. |
| `UMT2.exists_exact_J_cover`, `UMT2.K_J_le_K_C`, `UMT2.K_C_le_K_L` | `[Full General]` | Finite existence of exact `J`-covers and operational covering hierarchy `K_J <= K_C <= K_L`. |
| `UMT2.zpow_neg_le_V_b`, `UMT2.V_b_pos`, `UMT2.V_b_le_one`, `UMT2.R_b_nonneg`, `UMT2.R_J_nonneg` | `[Full General]` | Moment-generating value bounds `0 < V_b <= 1`, rate nonnegativity `0 <= R_b`, `0 <= R_J`. |
| `UMT2.testValue_bounds` | `[Full General]` | Bounds `0 <= testValue T <= 1` for `PermTest` permutation tests. |
| `UMT2.diagonal_halting_undecidable` | `[Full General]` | Undecidability of `mathlibComputableModel.haltingSet` via Mathlib `ComputablePred.halting_problem`. |

### 3.1 `UMT2.Ch01_ModelAndLP` — Operational Models, Fekete Limit, Duality & Single-Letter Regime

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.rowNormalize_scale_invariant` | `[Full General]` | Scale invariance of normalized `LossTable` under positive scaling `α > 0`. |
| `UMT2.K_submultiplicative` | `[Full General]` | Submultiplicativity of `K_J`, `K_C`, and `K_L` under block concatenation `a + b`. |
| `UMT2.rate_ordering_and_fekete` | `[Full General]` | Rate ordering `0 <= R_J <= R_C <= R_L <= log2 X` and Fekete infimum characterization. |
| `UMT2.fekete_rate_tendsto` | `[Full General]` | Convergence of `log2 (K_J T n D) / n` to `R_J T D` as `n → ∞`. |
| `UMT2.R_J_convex_and_nonincreasing`, `UMT2.R_J_time_sharing_convex` | `[Full General]` | Monotonicity and time-sharing convexity of `R_J T D` in `D`. |
| `UMT2.sum_mul_g_le_gHat`, `UMT2.gHat_isConcave` | `[Full General]` | Concavity of `gHat` and Jensen-style convex-combination bound. |
| `UMT2.weighted_J_minimax`, `UMT2.upperVector_duality` | `[Full General]` | Minimax / LP duality characterization of upper vectors `IsUpperVector`. |
| `UMT2.posterior_risk_1_2` | `[Full General]` | Posterior risk `(1/2)` threshold characterization for `J`, `C`, and `L` decoders. |
| `UMT2.zero_rate_iff_one_letter_LP`, `UMT2.budget_one_zero_rate` | `[Full General]` | Exact one-letter LP characterization of `R_J T D = 0` and `R_J T 1 = 0`. |
| `UMT2.fracCover_dual`, `UMT2.budget_zero_fractional_cover_all`, `UMT2.budget_zero_fractional_cover` | `[Full General]` | Hypergraph fractional-cover duality and exact `D = 0` rate formula `log2 (fracCover H₀)`. |
| `UMT2.exists_optimal_prior_V_b`, `UMT2.R_b_le_log2_K_J`, `UMT2.mul_R_1_le_log2_K_C`, `UMT2.V_b_supermultiplicative` | `[Full General]` | Optimal prior attainment for `V_b`, converse inequalities, and supermultiplicativity of `V_b`. |
| `UMT2.exists_finite_channel_le_R_b`, `UMT2.method_of_types_achievability` | `[Full General]` | Method-of-types achievability `R_J <= R_b / b` for finite blocks `b : ℕ+`. |
| `UMT2.operational_bridge_R_C_eq_R_L_eq_R_1` | `[Full General]` | Operational collapse `R_C = R_L = R_b T 1` and `R_J = inf_b R_b / b`. |
| `UMT2.concave_g_implies_additivity`, `UMT2.concave_g_implies_R_b_additive` | `[Full General]` | Concavity of `g` (`g = gHat`) implies full additivity across all `J`, `C`, `L`. |

### 3.2 `UMT2.Ch02_DependencyDAGv2` — Dependency DAG Atlas & Isolation Audit

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.Ch02.acyclic_of_rank_lt`, `UMT2.Ch02.not_reachable_of_closed_pred`, `UMT2.Ch02.reachable_of_path` | `[Full General]` | Generic ranked-DAG acyclicity, closed-predicate non-reachability, and explicit path reachability lemmas. |
| `UMT2.Ch02.umt2_rank_lt`, `UMT2.Ch02.umt2_dag_acyclic` | `[Full General]` | Verified topological ranking (`umt2NodeCount = 729`, `umt2EdgeCount = 1601`) and acyclicity of the UMT-2 dependency graph. |
| `UMT2.Ch02.isJFamily_implies_isSFree_and_isQEFree`, `UMT2.Ch02.s_excluded_from_J`, `UMT2.Ch02.qe_excluded_from_J` | `[Full General]` | Closure invariance proving the entire `J`-family is unconditionally isolated from `S` and `QE`. |
| `UMT2.Ch02.s_isolation_theorems`, `UMT2.Ch02.chen_dgk_zuck_qe_isolation`, `UMT2.Ch02.key_dag_paths` | `[Full General]` | Exact reachability audit isolating which theorems depend on `S` vs `QE` (`CHEN`, `DGK`, `ZUCK`) vs `S`-free paths. |

### 3.3 `UMT2.Ch03_HypergraphAndNonAdditivity` — Hypergraph Duality, Theorem G & Minimal Witnesses

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.fracCover_weak_duality`, `UMT2.fractional_cover_minimax_duality` | `[Full General]` | Weak and strong minimax duality for finite hypergraph fractional covering. |
| `UMT2.minimal_forbidden_set_card_le`, `UMT2.jdecoder_exists_of_upperVector` | `[Full General]` | Caratheodory support bound on minimal forbidden sets and upper-vector decoder realization. |
| `UMT2.causal_exponential_converse`, `UMT2.block_type_covering_bound`, `UMT2.R_J_le_R_b_div`, `UMT2.R_L_le_R_1` | `[Full General]` | General causal exponential converse `R_b T 1 D <= R_C T D` and block type-covering upper bounds. |
| `UMT2.conflict_graph_tensor_ineq`, `UMT2.conflict_graph_tensor_word_ineq`, `UMT2.data_processing_R_b_le_log_K_J` | `[Full General]` | Conflict-graph tensor inequality on arbitrary symmetric graphs and data-processing converse. |
| `UMT2.theorem_G_full`, `UMT2.theorem_G_exact_formula` | `[Core Structural/Conditional Kernel + Exact Witness]` | Full single-price conflict graph rate formula specialized via `SinglePriceConflictSpec T h t`. |
| `UMT2.single_action_zero_rate`, `UMT2.single_question_g_concave`, `UMT2.essential_single_question_additive`, `UMT2.single_question_additive` | `[Full General]` | Triviality when `A = 1` and universal additivity whenever `Q = 1` (or at most one essential question). |
| `UMT2.hamming_2x1x2_witness`, `UMT2.witness_A_L2_separation` | `[Core Structural/Conditional Kernel + Exact Witness]` | Exact `2x1x2` Hamming witness (`L = 1` vs `K_L`) and `6x6x3` (`Witness A`) `L=2` vs `L=1` separation. |
| `UMT2.witness_3x4x2_minimal_action`, `UMT2.table342_deletions_additive` | `[Core Structural/Conditional Kernel + Exact Witness]` | Minimal `(X, Q, A) = (3, 4, 2)` non-additive witness and proof that every single-column/row deletion becomes additive. |
| `UMT2.witness_3x2x3_minimal_question`, `UMT2.table323_minimality_and_control` | `[Core Structural/Conditional Kernel + Exact Witness]` | Minimal `(X, Q, A) = (3, 2, 3)` non-additive witness with deletion control. |

### 3.4 `UMT2.Ch04_ArithmeticHierarchyAndS` — Arithmetic Hierarchy, Compiler & Conditional `S`-Reductions

`UMT2.Ch04_ArithmeticHierarchyAndS` aggregates and re-exports five modular sub-files:
`UMT2.Ch04_P0_Coding` (computable `Nat`/`Rat`/`LossTable` coding), `UMT2.Ch04_P1_Hierarchy`
(arithmetic hierarchy upper bounds), `UMT2.Ch04_P2_GridAndPermTest` (Lipschitz continuity,
scaling & `PermTest` compiler definitions), `UMT2.Ch04_P3_Combinatorics` (umbrella aggregating
`UMT2.Ch04_P3A_InfoAndDomination`, `UMT2.Ch04_P3B_Completeness`, `UMT2.Ch04_P3C_Soundness6AB`,
and `UMT2.Ch04_P3D_AnovaColoring6D`: Pinsker, method of types, 32-color balanced partition,
`permTest_completeness`, and ANOVA coloring), and `UMT2.Ch04_P4_Soundness` (umbrella aggregating
`UMT2.Ch04_P4A_OneRoleCoupling`, `UMT2.Ch04_P4B_QRoleAndExtraction` (with submodule
`UMT2.Ch04_P4B1_QRoleMaskVar`), and `UMT2.Ch04_P4C_RigidityAndSoundness` (with submodule
`UMT2.Ch04_P4C1_RigidityRepairAndStep4`, `UMT2.Ch04_P4C2_RigidityStep4`): one-role coupling,
Q-role lift & extraction, rigidity,
`permTest_soundness_core`, `permTest_equality_iff`, `permTest_gap_transfer`, and `S`-reductions
in the `Ch04` chain).

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.R_J_lt_iff_exists_pow`, `UMT2.R_J_lt_in_Sigma01`, `UMT2.R_J_fixed_lt_in_Sigma01` | `[Full General]` | (`P1`) Exact `Sigma01` upper bounds for rational `< r` and fixed-cut `< r₀` (for arbitrary `r0 : ℚ`) decision sets of `R_J`. |
| `UMT2.R_J_ge_in_Pi01`, `UMT2.R_J_le_eq_in_Pi02` | `[Full General]` | (`P1`) Exact `Pi01` upper bound for `R_J >= r` and `Pi02` upper bounds for `R_J <= r` and `R_J = r`. |
| `UMT2.R_b_div_gt_in_Sigma01`, `UMT2.R_b_div_lt_in_Sigma01`, `UMT2.strict_advantage_in_Sigma01`, `UMT2.attaining_block_in_Sigma02`, `UMT2.recognition_in_Sigma03` | `[Full General]` | (`P1`) Exact arithmetic-hierarchy upper bounds (`Sigma01`, `Sigma02`, `Sigma03`) for finite-block advantage, attainment, and computable-rate recognition. |
| `UMT2.price_perturbation_R_J_lip`, `UMT2.finite_grid_rounding_error`, `UMT2.bounded_alphabet_nonuniform_decidability` | `[Full General]` | (`P2`) Continuity of `R_J` in table prices, grid-rounding bound, and nonuniform decidability on bounded alphabets `X <= m`. |
| `UMT2.parallel_product_rate_scaling`, `UMT2.margin_amplification` | `[Full General]` | (`P2`) Exact rate scaling `R_J (parallelProduct T m) = m * R_J T` and constant-margin amplification. |
| `UMT2.cofinite_or_noncomputable_index_reduction`, `UMT2.Liouville_transcendence_criterion` | `[Full General]` | (`P0`/`P2`) Index-set `Sigma03` reduction helper and Diophantine Liouville criterion. |
| `UMT2.permTestToLossTable_computable`, `UMT2.klDiv_ge_two_sq_tv`, `UMT2.method_of_types_card_lower_bound`, `UMT2.one_coord_domination_3_1`, `UMT2.coloring_lemma_5_1` | `[Full General]` | (`P2`/`P3`) Computable `PermTest -> LossTable` compiler, Pinsker inequality, type-cardinality bound, single-coordinate domination, and 32-color balanced-partition lemma. |
| `UMT2.permTest_completeness`, `UMT2.permTest_soundness`, `UMT2.permTest_soundness_core`, `UMT2.permTest_equality_iff`, `UMT2.permTest_gap_transfer` | `[Full General]` | (`P3`/`P4`/`Ch04`) Unconditional completeness, soundness, equality, and additive-vs-separated gap transfer for compiled `PermTest` instances. |
| `UMT2.attaining_block_Sigma02_direct` | `[Full General]` | (`Ch04`) `S`-free structural `Sigma02` kernel: `FiniteEnumSet` `Sigma02`-completeness and reduction from `e/2`-block selectors to `e`-approximators. |
| `UMT2.strict_cut_Sigma01_hard_cond`, `UMT2.strict_cut_Sigma01_hard_mathlib_cond`, `UMT2.complement_cut_Pi01_hard_cond`, `UMT2.complement_cut_Pi01_hard_mathlib_cond` | `[Core Structural/Conditional Kernel + Exact Witness]` | (`Ch04`) Conditional `Sigma01` / `Pi01` completeness for strict and complement rational cuts given `(hS : BCVIIPromise C)`. |
| `UMT2.approx_degree_0prime_cond`, `UMT2.approx_degree_0prime_mathlib_cond` | `[Core Structural/Conditional Kernel + Exact Witness]` | (`Ch04`) Conditional `0'` approximation hardness given `(hS : BCVIIPromise C)`. |
| `UMT2.weak_and_equality_upper_and_halting_cond` | `[Core Structural/Conditional Kernel + Exact Witness]` | (`Ch04`) `Pi02`/`Sigma02` upper bounds (`R_J_le_eq_in_Pi02`) plus single-test `hS` halting reduction into `≤ r0`, `= r0`, `r0 <`, `≠ r0` (does NOT claim full `Pi02` hardness via countable-test Theorem H+F or `S_2+X`). |
| `UMT2.strict_advantage_upper_and_forbidSize1_cond` | `[Core Structural/Conditional Kernel + Exact Witness]` | (`Ch04`) `Sigma01` upper bounds for `R_J < R_C` and `R_J < R_b/b`, `forbidSize1` size-1 rejection (`acceptanceFrac = 0`), and `hS` halting reduction into `R_J < r0` (does NOT claim §10 `R_J < R_C` hardness). |
| `UMT2.fixed_dim_replication_and_finite_prefix_cond` | `[Core Structural/Conditional Kernel + Exact Witness]` | (`Ch04`) `R_J_repeatTable` coordinate replication, bounded-alphabet nonuniform decidability, and finite-prefix `Fin N` uniform-dimension embedding via `hS` (does NOT claim infinite-family fixed-shape §18 hardness). |
| `UMT2.recognition_Sigma03_upper_and_liouville_bridge` | `[Full General]` | (`Ch04`) Unconditional (`S`-free) `Sigma03` upper bounds, `CofSet` index reduction, and Diophantine Liouville bridge to `AlgebraicRateSet`/`RationalRateSet` (does NOT claim §§20.3–20.7 `Sigma03` recognition hardness without the explicit Liouville-clock construction). |

### 3.5 `UMT2.Ch05_BinaryLiftAndTwoPrices` — Binary Lift, Dichotomy & Two-Price Minimality

`UMT2.Ch05_BinaryLiftAndTwoPrices` aggregates and re-exports four modular sub-files:
`UMT2.Ch05_P1_BinaryLift` (balanced partition coupling & binary lift exact transfer),
`UMT2.Ch05_P2_TwoActionAnd100x30x3` (two-action binary additivity, §19.5 curves & `100x30x3`
witness), `UMT2.Ch05_P3_Witness50x18x2` (two-price `50x18x2` witness & restricted minimality),
and `UMT2.Ch05_P4_ScaledGuardAndCriticalScale` (scaled guard `T_s`, three-threshold path &
§21.3 unconditional `1/2` critical-scale threshold).

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.sharp_balanced_size_test`, `UMT2.bipartite_hall_coupling`, `UMT2.balanced_partition_coupling` | `[Full General]` | Sharp size condition, Hall coupling on weighted bipartite graphs, and balanced partition coupling. |
| `UMT2.binaryLift_isUpperVector_lift`, `UMT2.binaryLift_V_b_lift_ge`, `UMT2.binaryLift_pullback_isUpperVector`, `UMT2.binaryLift_V_b_eq_on_interval`, `UMT2.binary_lift_pullback_moment_ineq` | `[Full General]` | Exact equality of `V_b` on `[0, S]` between a general `LossTable` and its binary-alphabet lift, plus moment pullback inequalities. |
| `UMT2.two_action_binary_always_additive` | `[Full General]` | Universal additivity whenever `T.A <= 2` and losses are binary `{0, 1}`. |
| `UMT2.witness_100x30x3_gap` | `[Core Structural/Conditional Kernel + Exact Witness]` | Explicit binary (`{0, 1}`) `100x30x3` witness exhibiting non-additivity (note: 3-action binary undecidability is NOT claimed). |
| `UMT2.witness_50x18x2_two_prices`, `UMT2.restricted_minimality_50x18x2` | `[Core Structural/Conditional Kernel + Exact Witness]` | Explicit two-action (`A = 2`) `{0, 1/2, 1}` witness `50x18x2` and its restricted two-price minimality curve. |
| `UMT2.scaled_guard_invariance`, `UMT2.guard_path_three_thresholds`, `UMT2.critical_scale_half_error_threshold` | `[Full General]` | Scaled-guard invariance, three-threshold path, and the exact `1/2` approximation error threshold theorem on `MetricLossTable`. |

### 3.6 `UMT2.Ch06_MetricAndBandwidth` — Metric Tables, Bandwidth & `54x54` Witness

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.one_price_hamming_rate_formula`, `UMT2.one_price_hamming_g_concave`, `UMT2.hammingRateFormula_lt_rat_iff_nat` | `[Full General]` | Exact additivity and closed-form rate formula for one-price Hamming metric tables. |
| `UMT2.one_price_hamming_lower_bound_ineq`, `UMT2.one_price_metric_lower_bound` | `[Full General]` | Converse lower bounds for one-price metric tables in `InMetricClassLH L H`. |
| `UMT2.metric_extension_axioms`, `UMT2.metric_extension_V_b_ge`, `UMT2.metric_extension_V_b_eq`, `UMT2.metric_extension_moment_transfer` | `[Full General]` | General surjective metric extension construction preserving `InMetricClassLH`, `V_b`, and moment transfer. |
| `UMT2.sparse_cyclic_bounded_band_12`, `UMT2.sparse_cyclic_upper_12_3`, `UMT2.sparse_cyclic_lower_12_3`, `UMT2.sparse_cyclic_unbounded_band_12` | `[Core Structural/Conditional Kernel + Exact Witness]` | Sparse cyclic constructions establishing bounded vs unbounded band (`§12`) behavior. |
| `UMT2.metr_prescribed_band_bounded_21_2`, `UMT2.metr_prescribed_band_unbounded_21_2` | `[Full General]` | General metric prescribed-band dichotomy (`§21.2`) for bounded vs unbounded decay rates `η`. |
| `UMT2.base54_rate_formula`, `UMT2.witness_54x54_metric` | `[Core Structural/Conditional Kernel + Exact Witness]` | Exact `54x54` metric witness table and `2/5` budget rate gap verification. |

### 3.7 `UMT2.Ch07_CutpointSeparationBelowL` — Fixed vs Input Cutpoint Separation Below `L`

`UMT2.Ch07_CutpointSeparationBelowL` aggregates and re-exports three modular sub-files:
`UMT2.Ch07_P1_PositiveAndMetric` (Sections 0–3: unconditional below-`L` positive side, two-scale
metric embedding, `(21.5)` quadratic identity, parameter consistency, and YES achievability),
`UMT2.Ch07_P2_GibbsConverse` (Section 4: symbolic `Φ ≥ 0`, ceiling-slack retention, and
`(21.8)–(21.9)` Gibbs converse), and `UMT2.Ch07_P3_InputSetupAndPrimrec` (Section 5 prefix:
`metric_rat_lt_in_Sigma01`, `metric_rat_ge_in_Pi01`, `Step2ConvexSource`, and `primrec_step6_params`),
alongside Sections 5–6 tail (`step6_yes_no_gap_and_input_completeness_cond`, `input_cut_*`,
`H = 2L` boundary exclusion, and concrete regression witnesses).

| Lean Constant | Classification | Summary of Formalized Claim |
|---|---|---|
| `UMT2.one_price_lower_bound_below_L`, `UMT2.uniform_cloning_slope_divergence`, `UMT2.dedup_questions_preserves_R_J` | `[Full General]` | Lower bound below `L`, cloning slope divergence, and question deduplication invariance for `R_J`. |
| `UMT2.fixed_cutpoint_decidable_below_L` | `[Core Structural/Conditional Kernel + Exact Witness]` | Nonuniform decidability (`∃ dec : ℕ → Bool, ComputablePred1 dec ∧ ...`) of fixed rational cutpoints `R_J < r` for `0 < D < L < H < 2L` via finite cutoff lookup below `M_star`. |
| `UMT2.d_zero_input_cutpoint_decidable` | `[Full General]` | Uniformly computable decider `dZeroMetricLtDecider` for `D = 0` metric input cutpoints. |
| `UMT2.two_scale_metric_is_InMetricClassLH`, `UMT2.step2_exact_quadratic_identity_21_5`, `UMT2.step3_parameter_consistency`, `UMT2.step4_yes_achievability_21_7`, `UMT2.step5_phi_positivity_and_ceiling_slack` | `[Full General]` | Two-scale metric construction into `InMetricClassLH L H`, exact quadratic identity (`§21.5`), rational parameter consistency, YES achievability (`§21.7`), and slack positivity. |
| `UMT2.metric_rat_lt_in_Sigma01`, `UMT2.metric_rat_ge_in_Pi01` | `[Full General]` | `Sigma01` and `Pi01` arithmetic classification of rational input cutpoints on `InMetricClassLH L H` for `0 < D < L < H <= 1`. |
| `UMT2.step6_yes_no_gap_and_input_completeness_cond`, `UMT2.input_cut_lt_Sigma01_complete_below_L`, `UMT2.input_cut_ge_Pi01_complete_below_L`, `UMT2.input_cut_const_error_0prime_hard_below_L` | `[Core Structural/Conditional Kernel + Exact Witness]` | Input-cutpoint `Sigma01`/`Pi01` completeness and constant-error `0'` hardness below `L` (`0 < D < L < H < 2L`), proved cleanly from explicit hypotheses `(hS : BCVIIPromise C)`, `(hSrc : Step2ConvexSource C hS)`, and `(hComp : Step2ConvexSourceComputable hS hSrc)`. |
| `UMT2.boundary_H_eq_2L_forces_neg_cM` | `[Full General]` | Explicit `H = 2L` endpoint obstruction proving `cM <= 0`, justifying why `H < 2L` is required in the separation theorem. |
| `UMT2.nonmetric_zero_offdiag_fixed_cut_hard_note` | `[Core Structural/Conditional Kernel + Exact Witness]` | Conditional note contrasting metric tables with non-metric zero-off-diagonal scaled tables under `BCVIIPromise C`. |
| `UMT2.witness_check_cutpoint_separation` | `[Core Structural/Conditional Kernel + Exact Witness]` | Concrete `witnessK2` evaluation verifying `TwoScaleMetric` embedding and cutpoint bounds. |
