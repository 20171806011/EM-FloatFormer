# Stage 22B Cloud-CI Lean 4.36.0 Formalization (`Stage22_CFO_NonDeg`)

**Toolchain:** `leanprover/lean4:v4.36.0`  
**Pinned `mathlib4`:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Compiler Flags:** `-DwarningAsError=true`  
**Allowed Kernel Axioms:** `{propext, Classical.choice, Quot.sound}` (strict 1:1 `#print axioms` audit; zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or `Lean.ofReduceBool`)  
**Verification Venue:** GitHub Actions Cloud CI via [`.github/workflows/stage22-cfo-nondeg-lean.yml`](../../../.github/workflows/stage22-cfo-nondeg-lean.yml) (no local Lean compilation required)

---

## 1. Public Theorems in [`Stage22_CFO_NonDeg.lean`](Stage22_CFO_NonDeg.lean)

| # | Theorem (`Stage22_CFO_NonDeg.*`) | Formalized Result | Companion Spec / Code |
|---|---|---|---|
| 1 | `edge_only_cfo_gauge_nonidentifiability` | Under edge-only phase observations $\theta_{ij}(\phi, g) = (\phi_j - \phi_i) + g(\tau_j - \tau_i)$ (clean and defective $\alpha_{ij}$), shifting $\phi'_i = \phi_i - \delta \tau_i$ and $g' = g + \delta$ leaves every directed edge phase, triangle holonomy sum, complex `edgeObs` / `unitEdge` / `triangleHolonomy` (via `Complex.exp`), and deterministic edge-only operator $F(\text{edgeObs})$ identically invariant for all $\delta \in \mathbb{R}$, while $\delta \neq 0$ yields strictly distinct parameters (`g + δ ≠ g`, and `φ' ≠ φ` whenever `τ` is non-constant). Also formalizes per-slot single-half coboundary invariance. | [`CFO_IDENTIFIABILITY_SPEC.md`](../CFO_IDENTIFIABILITY_SPEC.md), [`cfo_identifiability_audit.py`](../cfo_identifiability_audit.py) |
| 2 | `intraburst_two_half_breaks_gauge` | Under intra-burst two-half-window observations at centered offset $\pm\Delta\tau \neq 0$, the half-window difference $\theta_{ij}^{(+)} - \theta_{ij}^{(-)} = 2 g \Delta\tau$ (and complex cross-product $\overline{U^{(-)}} U^{(+)} = \exp(i \cdot 2 g \Delta\tau)$) cancels $\phi_j - \phi_i$ and $g(\tau_j - \tau_i)$ identically, uniquely recovers $g$ and $\phi_j - \phi_i$, and breaks the node-gauge degeneracy for every $\delta \neq 0$. Also formalizes the half-integer centered-grid Nyquist $\pi$-inversion identity $\exp(i \cdot 2\pi(t - H + \tfrac{1}{2})) = -1$. | [`CFO_IDENTIFIABILITY_SPEC.md`](../CFO_IDENTIFIABILITY_SPEC.md), [`cfo_identifiability_audit.py`](../cfo_identifiability_audit.py) |
| 3 | `b2_nondeg64_zero_single_edge_mi` | On the 4-node $\mathbb{Z}_4^4$ potential space (`256` states) and canonical quotient $\mathbb{Z}_4^4 / \mathbb{Z}_4 \cong \mathbb{Z}_4^3$ (`64` states), for every four-distinct-node directed edge pair $(u\to v, w\to z)$ and every non-self-loop edge $a\to b$, fixing $k(a\to b) = c$ leaves $r = k(u\to v) + k(w\to z) + d \pmod 4$ strictly uniform over all 4 residues (`16/64` conditioned on $k(a\to b)=c$ in $\mathbb{Z}_4^4$, `4/16` in $\mathbb{Z}_4^4 / \mathbb{Z}_4$; marginals `64/256` and `16/64`), proving exact `0` single-edge mutual information (`singleEdgeMI = 0`, `singleEdgeMIQuot = 0`) and exact `1/4` Bayes ceiling (`64/256`, `16/64`) across every deterministic single-edge predictor `f : Fin 4 → Fin 4`. | [`b2_shortcut_census.py`](../b2_shortcut_census.py) |
| 4 | `b2_collapsible_edge_pairs_exact_count` | On the 12-edge no-self-loop space $E_{12} \times E_{12}$ (`144` ordered pairs), proves exact partition counts: `72/144` (`50%`) collapsible (`12` reverse + `12` duplicate + `48` telescoping), `48/144` (`1/3`) shared-node non-telescoping, and `24/144` (`1/6`) four-distinct-node non-degenerate; proves exact equivalence between the `fourDistinctNodes` class and `FourDistinct`; and exhibits an explicit $\le 1$-edge collapse function for every collapsible pair. | [`b2_shortcut_census.py`](../b2_shortcut_census.py) |
| 5 | `deterministic_frontend_host_bound` | Formalizes Astra 6.3 §6.4's deterministic conditional accuracy bound $|\operatorname{Acc}(H \circ T_E) - \operatorname{Acc}(H \circ T_*)| \le \Pr(T_E \neq T_*)$ on any finite sample `s : Finset Ω` and deterministic host `H` in exact `ℕ`/`ℤ` counting form, uniform empirical `ℝ` form (`empAcc` / `empDisagree`), and weighted paired-query form (`weightedAcc` / `weightedDisagree`), together with zero-disagreement equality and a universal sharpness witness attaining equality. | [`eval_1bt_frozen_host.py`](../eval_1bt_frozen_host.py) |

---

## 2. Static & Cloud-CI Verification Commands

```bash
# Local static audit (zero Lean execution; checks UTF-8/LF, banned tokens, 1:1 #print axioms)
python -B scripts/ci/stage12_math_lean_audit.py --static-only \
  --files research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean

# Repository manifest & hygiene audit
python -B scripts/ci/verify_manifests_and_hygiene.py
```

Full Lean 4.36.0 kernel verification with pinned `mathlib4 @ fc4f59e5` runs automatically in GitHub Actions via [`.github/workflows/stage22-cfo-nondeg-lean.yml`](../../../.github/workflows/stage22-cfo-nondeg-lean.yml) (`push`, `pull_request`, and `workflow_dispatch`).
