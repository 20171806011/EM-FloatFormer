# Stage 22 Additive Cloud-CI Lean 4.36.0 Theorem Index (`Stage22_CFO_Unwrap`)

- **CI_STATUS:** `PENDING_CLOUD_CI_RUN` (zero local `lean`, `lake`, or `elan` execution; ledger count unchanged until a green GitHub Actions certificate URL lands)
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Pinned `mathlib4`:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Compiler Flags:** `-DwarningAsError=true`
- **Allowed Kernel Axioms:** `{propext, Classical.choice, Quot.sound}` (strict 1:1 `#print axioms` audit; zero `sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide`)
- **Cloud-CI Workflow:** [`.github/workflows/stage22-cfo-unwrap-lean.yml`](../../../.github/workflows/stage22-cfo-unwrap-lean.yml)
- **Module Relation:** Strictly additive beside frozen [`Stage22_CFO_NonDeg.lean`](Stage22_CFO_NonDeg.lean) (neither the frozen Lean file nor its workflow is modified)

---

## 1. Paper A Flagship Theorems (`T1`–`T6` + Zero-Slip Margin)

| # | Theorem (`Stage22_CFO_Unwrap.*`) | Group | Key Quantitative / Structural Content | Companion Code / Spec |
|---|---|---|---|---|
| 1 | `two_half_complex_alias_iff` | Paper A Flagship (`T1`) | Exact complex two-half cross-product alias iff `∃ k : ℤ, g' = g + k * π / Δτ`, pairwise uniqueness under `|g' - g| < π / |Δτ|`, complex wrapping periodicity `exp(i * 128 * (ω + 2π / 128)) = exp(i * 128 * ω)` and `exp(i * 2 * (ω + π / 128) * 128) = exp(i * 2 * ω * 128)`, and `π / 256 < π / 128 < 0.05` (exact `π / 128 ≈ 0.024544 < 0.05`). | [`CFO_IDENTIFIABILITY_SPEC.md`](../CFO_IDENTIFIABILITY_SPEC.md), [`Stage22_CFO_NonDeg.lean`](Stage22_CFO_NonDeg.lean) |
| 2 | `wrapped_phase_zero_slip_margin` | Paper A Lemma (`T1b`) | Principal-branch wrapper `wrapAngle : ℝ → [-π, π)`, exact invariance `exp(i * wrapAngle x) = exp(i * x)`, zero wrap-slip condition `|g| ≤ ν_admit ∧ |ε| < π - 2 * Δτ * ν_admit ⇒ wrapAngle (2 * g * Δτ + ε) = 2 * g * Δτ + ε`, and Stage 22B `g = 4, W = 512, Δτ = 128` margin `π - 2 > 1.1415 rad`. | [`CFO_IDENTIFIABILITY_SPEC.md`](../CFO_IDENTIFIABILITY_SPEC.md) |
| 3 | `full_burst_mf_global_identifiability` | Paper A Flagship (`T2`) | Explicit flat-fading non-vanishing pilot hypothesis `∀ t, p t ≠ 0`: consecutive-lag (`t, t+1`) matching uniquely identifies `exp(i * ω)` globally on `S¹` and `ω ∈ (-π, π]`; full even window `W = 2 * H ≥ 4` uniquely identifies `(ν, q, Δφ) ∈ [-π, π) × {+1, -1} × [-π, π)`. | [`operators_s20c.py`](../../stage20_pairformer_cpu/operators_s20c.py) |
| 4 | `mf_8w_grid_branch_margin_and_concavity` | Paper A Flagship (`T3`) | For all even `W = 2 * H ≥ 16`: `c₀ = 1 - (π / 16)² / 6 ∈ (0.993574, 0.993575) (internally tightened to `< 0.99357486` for `ε_crit < 0.122180`)`, `8W`-FFT nearest-bin lower bound `‖S(ν_g - ν₀, +1)‖ ≥ c₀ * W`, uniform wrong-branch ceiling `‖S(δ, -1)‖ ≤ (3 / 4) * W` for all `δ : ℝ`, deterministic `ℓ₂` lock-in radius `> 0.121787`, contrast floor `> 0.274`, and exact `HasDerivAt` second derivative `J''(δ) < 0` on `|δ| ≤ π / (16 * H)` with `> 74×` curvature margin (`S₁² * 74 < -S₀ * S₂`). | [`operators_s20c.py`](../../stage20_pairformer_cpu/operators_s20c.py) |
| 5 | `b2_ksubset_component_homomorphism` | Paper A Flagship (`T4`) | Additive-subgroup / component-sum homomorphism theorem over all `2^6 = 64` undirected edge subsets `Fin 6 → Bool` of `K₄(ℤ₄)` for `comp1` (`r = k(0→1) + k(2→3) + d`): exact `23 / 1 / 40` partition (`0`-bit `MI = 0, Bayes = 1/4`; `1`-bit `MI = ln 2, Bayes ≤ 1/2`; `2`-bit `MI = 2 ln 2`, exact deterministic determination). Unique `1`-bit subset is `M₃ = {(0,2),(1,3)}` (mask `18`). Non-queried `2`-bit rewiring `M₂ = {(0,3),(2,1)}` (mask `12`) satisfies `k(0→3) + k(2→1) + d = k(0→1) + k(2→3) + d`; orientation-matched `{(0,2),(3,1)}` satisfies `k(0→2) + k(3→1) + d = k(0→1) + k(3→2) + d`; general identity `k(u→z) + k(w→v) = k(u→v) + k(w→z)`. | [`b2_shortcut_census.py`](../b2_shortcut_census.py) |
| 6 | `discrete_coboundary_blindness` | Paper A Flagship (`T5`) | Any `ℤ₄` coboundary shift `δτ j - δτ i (mod 4)` preserves `100%` of triangle cocycle closures (`k_ij + k_jl + k_li = 0 mod 4`) while shifting every cross-gauge edge (`δτ i ≠ δτ j`) strictly off truth (`0%` truth on non-constant node-gauge shifts), instantiated explicitly on the `K₄` `2-neg / 2-pos` CFO coboundary `δτ = (0, 0, 1, 1)`. | [`b2_shortcut_census.py`](../b2_shortcut_census.py) |
| 7 | `em2_k4_holonomy_contraction_factor` | Paper A Flagship (`T6`) | Linearized `K₄` 2-layer `EM2` update matching `operators_s20c.py` (`EM2_ALPHA = 65/100`, `W = 512`, `τ_deg = 0.25 / √512`, `μ = α / (3 + τ_deg)`): exact contraction eigenvalue `λ = ((1 - 2μ) / (1 + 2μ))²`, `α₀₁ = π` fixed-point edge-sign preservation for `0 < 2μ < 1`, and numeric bounds `0.157 < λ < 0.158 < 1 / 5` (exact `≈ 0.157528`) with `√2 * λ < 1 / 2`. | [`operators_s20c.py`](../../stage20_pairformer_cpu/operators_s20c.py) |

---

## 2. Hardware Appendix & Demoted Coupling Proposition (`HW1`–`HW8` + `Prop. 1`)

| # | Theorem (`Stage22_CFO_Unwrap.*`) | Group | Key Quantitative / Structural Content | Notes / Scope Guard |
|---|---|---|---|---|
| 8 | `unitary_cfo_bargmann_invariance` | Hardware Appendix (`HW1`) | Scalar per-node unitary rotation and vector-valued global linear CFO leave the 3-point Bargmann triple identically invariant. | Global linear CFO cannot generate angular holonomy on any waveform. |
| 9 | `centered_diff_cfo_real_holonomy_dichotomy` | Hardware Appendix (`HW2`) | Centered symmetric Dirichlet sums `D_L(Δω)` are purely real (`Im D_L = 0`), forcing `Im(W) = 0` and `{0, π}` phase dichotomy when `W ≠ 0`. | Explains real-axis collapse under centered differential CFO. |
| 10 | `dd_unit_cp0_holonomy_zero` | Hardware Appendix (`HW3`) | Real / `ℂℙ⁰` projection forces `Im(W₀₁₂) = 0`; any scalar QPSK symbols satisfy `W₀₁₂ = ‖z₀‖² ‖z₁‖² ‖z₂‖² ∈ ℝ` (`= 1` when unit-modulus). | Single-antenna hard-sliced QPSK cannot carry angular holonomy. |
| 11 | `qpsk_3blk_pythagorean_witness` | Hardware Appendix (`HW4`) | Un-sliced `3blk-QPSK` `CURVED(+)` vs `CURVED(-)` across all 4 triangles give `W_c = (3 ± 4i) / 27`, identical per-triangle modulus `‖W_c‖ = 5 / 27`, opposite imaginary sign `±4 / 27`, and angular separation `2θ > 1.70 rad` (`cos 2θ = -7/25, sin 2θ = 24/25`, exact `≈ 1.8546 rad`). | Strict triangle-by-triangle iso-radial chirality witness. |
| 12 | `mf_wrong_branch_isi_perturbed` | Hardware Appendix (`HW5`) | Envelope-perturbation robustness (`|e[t]| ≤ ε_ISI`, `W = 2H ≥ 16`): `‖S_ε(+1)‖ ≥ (1 - ε_ISI) * c₀ * W` vs `‖S_ε(-1)‖ ≤ (3 / 4 + ε_ISI) * W`. Separation holds iff `ε_ISI < ε_crit = (c₀ - 3/4) / (1 + c₀)`, with exact sandwich `0.122179 < ε_crit < 0.122180` (rounded `0.122180`) and positive `ℓ₂` lock-in radius `((1 - ε_ISI) * c₀ - (3/4 + ε_ISI)) / 2 > 0`. | Matches flat-pilot assumption; fractional timing / unmatched RRC exceed `ε_crit`. |
| 13 | `dyadic_ladder_unwrapping` | Hardware Appendix (`HW6`) | General coprime two-lag CRT unwrapping (`Nat.Coprime L₁ L₂`) with explicit `(256, 255)` instantiation (`1 * 256 + (-1) * 255 = 1`), plus constant `π / 2`-margin dyadic lag-doubling ladder `{1, 2, 4, …, 2^k}`. | **`HIGH_SNR_ONLY >= 30 dB`** for CRT `(256, 255)` (`π / 256 = 0.01227 rad` Bézout margin fails below `~30 dB` AWGN; prefer full-burst `MF`). |
| 14 | `q4_aliasing_and_aligned_start_blinding` | Hardware Appendix (`HW7`) | `exp(i * 2π) = 1` blinds step-2 phase differences at `ω = π`; `Q4` 4th-power observations ignore `ω ↦ ω + k * π / 2`; `4 ∣ st` blinds `(512, 2048, 3584, 5632)`; `shifted_by_i` `(512, 2049, 3586, 5635)` separates all 4 mod-4 residue classes (`1, -i, -1, i`) at `k = -1` and separates `512` (`+1`) from `2049` (`-1`) at `k = -2`. | Documents why `Q4` is deprecated to diagnostic-only (`ω = π` aliases to `0`). |
| 15 | `s4_two_neg_two_pos_cfo_pairing_law` | Hardware Appendix (`HW8`) | Exact `S₄` (`24` permutations) partition under `2-neg / 2-pos` CFO shifts: `four_distinct → (8, 0, 8, 8) / 24` (`8/24 = 1/3` strict pairing floor), `shared_node → (0, 16, 8, 0) / 24`, plus `sin(g/2) * cos(g/4) > 0` on `0 < g < 2π`. | Explains `T_B0_PHYS` `~1/3` score at `(g=4, 5/10/20 dB)` and `0/64` on `B2_COMP`. |
| 16 | `deterministic_frontend_host_prop1` | Proposition 1 (demoted) | Companion to frozen `22B-5`: `ε`-faithful / `η`-vulnerable lower bound `d * (1 - ε - η) ≤ Δ ≤ d`, constant-host collapse `γ_host = 0`, stochastic BF16 total-variation coupling bound (`tvDist`), and same-page dual `FourDistinct` parity coupling `s₁ ≡ s₂ (mod 2)`. | Explicitly demoted to Proposition 1 (not a headline theorem). |

---

## 3. Orientation Note on `M₂` Rewiring

For `comp1` (`r = k(0→1) + k(2→3) + d`, i.e., `u=0, v=1, w=2, z=3`), the exact non-queried `2`-bit rewiring pair is `M₂ = {(0,3), (2,1)}` (undirected mask `12`: edges `(0,3)` and `(1,2)`), since `(p₃ - p₀) + (p₁ - p₂) = (p₁ - p₀) + (p₃ - p₂)`. Symmetrically, the pair `{(0,2), (3,1)}` is the exact `2`-bit rewiring for `k(0→1) + k(3→2) + d` (`u=0, v=1, w=3, z=2`). Both identities and the general law `k(u→z) + k(w→v) = k(u→v) + k(w→z)` are proved in `b2_ksubset_component_homomorphism`.

---

## 4. Verification Protocol

```bash
# Local static audit ONLY (zero Lean execution; checks UTF-8/LF, banned tokens, 1:1 #print axioms)
python -B scripts/ci/stage12_math_lean_audit.py --static-only \
  --files research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean
```

Full Lean 4.36.0 kernel verification runs exclusively in GitHub Actions Cloud CI via [`.github/workflows/stage22-cfo-unwrap-lean.yml`](../../../.github/workflows/stage22-cfo-unwrap-lean.yml). Update `CI_STATUS` and any repository-wide verified theorem counts **only after** a green Cloud-CI run certificate is archived.

## 5. Cloud-CI Repair Notes (`stage22/w04-lean-unwrap-fix`)

- Refactored `Stage22_CFO_Unwrap.lean` from 4,219 lines to 3,435 lines (pure LF, zero BOM, zero host paths) while preserving all 16 public theorem names and strict 1:1 `#print axioms` checks.
- Eliminated all deprecated `if_pos`/`if_neg`/`dif_pos`/`dif_neg` calls (replaced with `ite_eq_left`/`ite_eq_right`/`dite_eq_left` and boolean helpers) and reversed `add_le_add_left` usage under `-DwarningAsError=true`.
- Switched `Mathlib.Analysis.Calculus.MeanValue` import to `Mathlib.Analysis.Calculus.Deriv.MeanValue` for `monotoneOn_of_deriv_nonneg` in Mathlib4 `fc4f59e5`.
- Replaced bloated `whnf`/`nlinarith` proofs with `hasDerivAt_of_eq`, `nlinarith only` / `linarith only` with explicit `calc`/distributivity steps, `field_simp; ring`, `match`-based `k4Adj`/`subsetOfMask`, and 8-mask chunked `decide` proofs over `Fin 64`.
- Tightened internal `mfC0_bounds` upper bound to `mfC0 < 0.99357486` (required for `ε_crit < 0.122180` in `mf_wrong_branch_isi_perturbed`) and replaced `256`-case `fin_cases` in `deterministic_frontend_host_prop1` with `four_distinct_sum_eq`.
