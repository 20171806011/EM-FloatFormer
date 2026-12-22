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
- **Non-vacuous `CrossingEnclosure`**: Stores explicit rational/real bounds `(q_star, r_star, alpha, beta, gamma_star, eps_min)` together with real algebraic inequalities (`q_star + r_star = 1`, `P_poly q_star r_star > 1`, `1 + alpha ≤ A_poly q_star r_star`, etc.).
- **Non-vacuous `StructuralCert`**: Carries finite explicit `n_keys` (`17782 ≤ n_keys`), real-valued `tau`, `kappa` arrays, `d_B`, `d_X`, `b`, `m`, and explicit positivity/balance inequalities matching `supplements/proof79/structure.md` §5.
- **Non-vacuous `CertificateBridge`**: Encapsulates the verified bridge from finite certificate invariants (`17,782`-key partition & `7 × 7` bilinear grid) and entropy/bound lemmas to the absence of extremal strongly connected non-P/A counterexamples (`extremal_scc_impossible`), rather than assuming the conclusion directly.

## 1-to-1 Alignment Map (`supplements/79.md` & `proof79/*.md` ↔ Lean 4)

### 1. `R304S79.Structure` (`79.md` §1, §2.1, §2.4; `proof79/structure.md` §1–§5)

| Lean Symbol | Source Section | Mathematical Content |
|---|---|---|
| `TwoBankGraph`, `ReadTree`, `evalTree` | `79.md` §1 | Finite two-bank graph `(n_x, n_y)` with depth-2 adaptive binary read trees |
| `essDep`, `IsSCC` | `79.md` §2.1 | Essential dependency digraph (`essDep`) and strong connectivity (`IsSCC`) |
| `IsPADecomp` | `79.md` §1, §2.4 | Extensional `P`/`A` block decomposition (copy-pair `P` and symmetric 4-cycle `A`) |
| `ValidRewrite`, `ExtremalRewriteBound` | `79.md` §2.1; `structure.md` §2–§4 | Local graph/tree rewrites preserving/controlling `Ω(G)` |
| `CrossingEnclosure` | `79.md` §1.1 | Strict crossing parameter enclosure `(q_*, r_*, α, β, γ_*, ε_min)` |
| `StructuralCert` | `structure.md` §5 | Finite structural certificate (`n_keys ≥ 17782`, `τ`, `κ`, `d_B`, `d_X`, `b`, `m`) |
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
