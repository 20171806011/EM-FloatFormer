# R304 Supplement 79 — Lean 4.36.0 Formalization (`R304S79`)

Faithful, zero-sorry Lean 4.36.0 + Mathlib v4.36.0 (`fc4f59e5`) formalization of **R304 Supplement 79** (`supplements/79.md` and `supplements/proof79/{structure,entropy,bounds}.md`).

## Package Layout

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml`: Package `r304_s79`, library `R304S79`, Mathlib `v4.36.0`
- `lake-manifest.json`: Pinned Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `R304S79.lean`: Root re-export (`Structure`, `Entropy`, `Bounds`, `MainTheorem`)
- `R304S79/Structure.lean`: Finite-graph structure, two-bank depth-2 read trees, crossing enclosure, Gibbs partition function, SCC reduction, P/A decomposition, local rewrites, and finite structural certificate
- `R304S79/Entropy.lean`: Gibbs variational identity, adaptive log-loss inequality, 3-round reporting cross-entropy identity, rank & binomial tail probabilities, Y-root union bound, X-root `1/6` extra hint, and backward-induction thinning regularity
- `R304S79/Bounds.lean`: Unilateral edge charges, reciprocal/delayed-host zero-sum laws, 2-site conditional expectation cancellation, `7 × 7` bilinear interpolation nonnegativity, and infinite-tail affine elimination
- `R304S79/MainTheorem.lean`: `CertificateBridge`, `extremal_scc_impossible`, `omega_le_one`, `scc_eq_one_is_PA`, `omega_eq_one_iff_PA`, and `one_shot_converse_and_kl_decomposition`
- `R304S79/AxiomAudit.lean`: `#check` + `#print axioms` audit across the entire frozen symbol registry

## Anti-Vacuity Contract

- **No `sorry`, `admit`, `native_decide`, `implemented_by`, or custom `axiom` declarations** anywhere in `R304S79/`.
- **Non-vacuous `CrossingEnclosure`**: Stores crossing parameters `(q, r, c)` inside rational/real enclosure boxes `(Q_L, Q_H, R_L, R_H, C_L, C_H)` with `0 < q < 1`, `0 < r ≤ R_H < 1/2`, `c^2 = P_poly q r`, `A_poly q r = (P_poly q r)^2`, `(1 + q * r) / c < 1`, and `q + r < 1 + q * r`.
- **Non-vacuous `StructuralCert`**: Anchored directly to `G.eval`, `essDep G`, and `gibbsLaw enc G` via concrete gate/role predicates (`isCopyGate`, `isBGate`, `isAGate`, `isXGate`, `isTGate`, `isUGate`, `usesWithRole`, `isMarkedA_G`, `isMarkedB_G`, `unmarkedB_pos1_G`, `hasUnidirB_pos2_G`, `IsClosedA5`, `IsClosedB4`); encodes S31 marginal bounds (`gate_marginal_ok`), S31/S33/S34 directed exclusions (`directed_exclusions_ok`), S32/S34 indegree bounds (`x_indegree_ok`, `u_indegree_ok`), S36 (`no_two_indeg1_ok`), S71 (`a_triple_open_impossible`, `closed_A5_lt_one` `< 0.984406`), and S62 (`closed_B4_lt_one` `< 0.993021`, `b_chain_4_impossible`).
- **Non-vacuous `CertificateBridge`**: Links the 17,782-key finite checks (`M_key ∈ {0, 1, 4}`, `key_local_finite_ok`, `key_tail_ok`), `7 × 7` piecewise-linear bilinear tables (`grid7` anchored to `enc.R_H`, `bilinear_nodes_nonneg`), and 2-site conditional slots (`SlotIdx`, `|slotShift| ≤ 2`, `two_site_tail_affine_of_grid7`) via `Entropy` + `Bounds` + `Structure` (`GA_charge`, `GB_charge`) to `extremal_scc_impossible` without assuming `Ω ≤ 1` or affine tail identities directly.

## 1-to-1 Alignment Map (`supplements/79.md` & `proof79/*.md` ↔ Lean 4)

### 1. `R304S79.Structure` (`79.md` §1, §2.1, §2.4; `proof79/structure.md` §1–§5)

| Lean Symbol | Source Section | Mathematical Content |
|---|---|---|
| `TwoBankGraph`, `ReadTree`, `evalTree` | `79.md` §1 | Finite two-bank graph `(n_x, n_y)` with depth-2 adaptive binary read trees |
| `essDep`, `IsSCC` | `79.md` §2.1 | Essential dependency digraph (`essDep`) and strong connectivity (`IsSCC`) |
| `IsPADecomp` | `79.md` §1, §2.4 | Extensional `P`/`A` block decomposition (copy-pair `P` and symmetric 4-cycle `A`) |
| `ValidRewrite`, `ExtremalRewriteBound` | `79.md` §2.1; `structure.md` §2–§4 | Local graph/tree rewrites preserving/controlling `Ω(G)` |
| `CrossingEnclosure` | `79.md` §1.1 | Crossing `(q, r, c)` and enclosure box `(Q_L..C_H)` (`c^2 = P(q,r)`, `A = P^2`, `r ≤ R_H < 1/2`) |
| `StructuralCert` | `structure.md` §3–§5 | Concrete S31–S34, S36, S62, S71 certificate (`Ω(A_5) < 0.984406`, `Ω(B_4) < 0.993021`, `G_A`/`G_B`) |
| `Z_part`, `W_weight`, `Omega_part`, `gibbsLaw` | `79.md` §1, §2.2 | Vertex factor `W_i(z)`, partition `Z(G)`, `Ω(G)`, and Gibbs distribution `μ` |
| `no_incoming_scc_factorization` | `79.md` §2.1 | Source-SCC conditional expectation factorization of `Z(G)` |
| `extremal_is_scc` | `79.md` §2.1 | Minimal counterexample `(n_x + n_y minimal)` with `Ω(G) ≥ 1` is strongly connected |
| `pa_forward_determines_backward` | `79.md` §2.4 | Forward-bank `P`/`A` structure determines backward-bank `P`/`A` partners |
| `reducible_eq_one_decomposition` | `79.md` §2.4 | Reducible graph with `Ω(G) = 1` decomposes cleanly into `IsPADecomp G` |
| `rewrite_expectation_le_zero` | `79.md` §2.1; `structure.md` §2–§4 | Weighted rewrite expectation bound `∑ p_r (Ω(G_r)/Ω(G) - 1) ≤ 0` |
| `extremal_no_unary_const` | `structure.md` §1–§2 | Extremal SCC graphs have no constant or unary-determined vertices |
| `sum_GA_nonneg`, `sum_GB_nonneg` | `structure.md` §5 | Global structural count invariants `∑ G_A ≥ 0` and `∑ G_B ≥ 0` |

### 2. `R304S79.Entropy` (`79.md` §2.2; `proof79/entropy.md` §1–§5)

| Lean Symbol | Source Section | Mathematical Content |
|---|---|---|
| `rankP`, `rankE`, `binomP`, `binomE`, `yUnionWeight` | `entropy.md` §1.2, §4.2, §5.1 | Algebraic rank probabilities `P(n,j)`, `E(n,j)`, binomial weights, and `w(n,b)` |
| `gibbs_variational_identity` | `79.md` §2.2; `entropy.md` §1 | `ln Ω(G) = H_μ(z) + ∑_i 𝔼_μ[ln W_i(z)]` |
| `adaptive_order_entropy_le_logloss` | `entropy.md` §1–§2 | Adaptive order-dependent binary tree entropy bounded by cross-entropy log-loss |
| `reporting_channel_loss_identity` | `entropy.md` §3.1 | 3-round reporting cross-entropy minus true-bit noise equals channel KL sum |
| `y_root_union_bound` | `entropy.md` §4.2 | Y-root tie-breaking failure probability union bound via `w(n,b)` |
| `x_root_extra_hint_prob` | `entropy.md` §4.1 | X-root extra hint probability identity (`1/6` gain coefficient) |
| `thinning_layer_regularity` | `entropy.md` §4.4 | Backward-induction monotone thinning regularity along prefix orderings |

### 3. `R304S79.Bounds` (`79.md` §2.2–§2.3; `proof79/bounds.md` §1–§3)

| Lean Symbol | Source Section | Mathematical Content |
|---|---|---|
| `unilateral_edge_charge_bound` | `bounds.md` §1.2 | Unilateral edge deductions `I_0, I_1` bounds and global telescope zero-sum |
| `reciprocal_pair_sum_zero` | `bounds.md` §1.3 | Antisymmetric reciprocal-pair charge cancellation |
| `delayed_host_sum_zero` | `bounds.md` §1.4 | Delayed-primary / receiving-host transfer charge cancellation |
| `two_site_cond_expectation` | `bounds.md` §2 | 2-site conditional expectation exact cancellation |
| `bilinear_grid_nonneg` | `bounds.md` §2.2 | `7 × 7` piecewise-linear bilinear interpolation nonnegativity from grid vertices |
| `tail_pos_step`, `tail_neg_step` | `bounds.md` §3.1 | Infinite-tail affine elimination for positive and negative residual slope steps |

### 4. `R304S79.MainTheorem` (`79.md` §1.2, §2.1–§2.4)

| Lean Symbol | Source Section | Mathematical Content |
|---|---|---|
| `CertificateBridge` | `79.md` §2.2–§2.3 | Verified bridge linking finite structural/bilinear certificate invariants to SCC impossibility |
| `CodingScheme` | `79.md` §1.2 | Two-bank adaptive coding scheme with induced residual graph and divergence terms |
| `extremal_scc_impossible` | `79.md` §2.1–§2.3 | No strongly connected non-P/A graph satisfies `Ω(G) ≥ 1` |
| `omega_le_one` | `79.md` §1, Theorem (`Ω ≤ 1`) | Global finite-graph inequality `Ω(G) ≤ 1` for arbitrary unequal bank lengths |
| `scc_eq_one_is_PA` | `79.md` §2.4 | Any SCC graph attaining `Ω(G) = 1` is `IsPADecomp G` |
| `omega_eq_one_iff_PA` | `79.md` §1, §2.4 | Complete equality characterization `Ω(G) = 1 ↔ IsPADecomp G` |
| `one_shot_converse_and_kl_decomposition` | `79.md` §1.2 | Exact KL/partition decomposition and one-shot converse `max (D0 - d) D2 ≥ γ_*` |

## Verification (Cloud CI)

Compilation and `#print axioms` verification run in GitHub Actions (`.github/workflows/r304-lean-and-audit.yml`):

```bash
lake exe cache get
lake build
lake env lean R304S79/AxiomAudit.lean
```
