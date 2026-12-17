import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Stage 8 Math Lab: Certified Track A Cluster γ Formalization (`Stage8Math.M6M7HostFrontier`)

Machine-checked Lean 4.36.0 + Mathlib4 formalization of the certified theorems from
`M6_M7_T11_DRAFT.md` v2 (`#46`, numerically certified in `#51` with `0` counterexamples).
Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

## Verified Root Theorem Inventory (22 Root Theorems)
1. **M6 — Rolle & Weighted-Rolle Zero Bounds (Lemma M6.2(1)–(3))**:
   - `rolle_zeros_card_le`, `exp_sum_zeros_bound`, `exp_poly1_zeros_bound`
   - `weighted_rolle_step`, `weighted_rolle_iter`, `boundary_exp_poly1_annihilated`
     (machine-checking the weighted-Rolle operator `(D - K)^2 (D + K)^2` annihilation
     and `S(q'') ≤ d + 2` / `≤ 3` induction backbone of Lemma M6.2(3)).
2. **M6 — Deep Constant-Width Binary-Modular ReLU (Theorem M6.4)**:
   - `deep_relu_binary_mod_exact` (margin `|e| ≤ 5/16`),
   - `deep_relu_binary_mod_exact_three_eighths` (exact arithmetic `|e| ≤ 3/8`),
   - `deep_relu_binary_mod_bounded` (global `m_0 ∈ [0, 2^k - 1]` and tight `u_0 ∈ [-3/8, 3/8]`).
3. **M7 — Sharper One-Sided BSS Barrier & Augmented-Space Universal Pool (Thms M7.1–M7.2)**:
   - `bss_cs_shift_ineq` (v2 zero-sqrt shift `δ = 1/(1+u)` via weighted Cauchy-Schwarz),
   - `bss_tight_step_count_bound` (`(1 + u)(Kr + r/u) = r(√K + 1)^2`, `4r` at `K = 1`),
   - `aug_pool_gram_psd` (`G_{t-1} ⪰ r M` and `‖v_t‖₂² = cᵀ G⁻¹ c ≤ 1`),
   - `aug_pool_unit_completion` (orthonormal causal completion `u_t = v_t + √(1 - ‖v_t‖²) e_{L+t}`).
4. **M7 — Carleman `κ > 1` Super-Polylogarithmic Separation (Thms M7.4–M7.5)**:
   - `carleman_kappa_kernels` (nonuniform prior: `(ln 16)^κ - ln 8 > 0`, `a_κ(h) < h`,
     and `K > (1/8) exp((ln(1/η))^(1/κ))`),
   - `carleman_uniform_two_cue_lower` (uniform-product-prior jointly `C^∞` 2-cue separation:
     `η^2 ≤ η ≤ ν` and `K ≥ (3/32)^(2/3) exp(D/3)`).
5. **T11 — DPI Telescoping, `𝔽₂^d` Span-Coverage, Host Advantage, & Depth Dynamics (Thms T11.1–T11.3)**:
   - `t11_five_term_telescoping`, `f2_span_unseen_flip` (exact `𝔽₂^d` annihilator bijection),
   - `bernoulli_unseen_lower`, `host_evidence_cos2_threshold`,
   - `two_channel_prose_closed_form`, `prose_snr_interior_peak_iff` (exact `SNR_prose(2) > SNR_prose(1)`
     iff condition + stationary prose constant-variance identity),
   - `schur_complement_snr_gain`, `markov_pure_prop_zero_gain`.
-/

namespace Stage8Math.M6M7HostFrontier

open scoped BigOperators Matrix

/-! ## Section 1: M6 — Rolle & Weighted-Rolle Zero Bounds (Lemma M6.2) -/

/-- **Root Theorem 1 (`rolle_zeros_card_le`)**:
If `f` has derivative `f'` everywhere on `ℝ` and every finite zero set of `f'` has card `≤ k`,
then every finite zero set of `f` has card `≤ k + 1`. -/
theorem rolle_zeros_card_le {f f' : ℝ → ℝ} {k : ℕ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hbound : ∀ W : Finset ℝ, (∀ y ∈ W, f' y = 0) → W.card ≤ k) :
    ∀ Z : Finset ℝ, (∀ x ∈ Z, f x = 0) → Z.card ≤ k + 1 := by
  classical
  intro Z hZ
  by_cases hsmall : Z.card ≤ 1
  · omega
  · have hm2 : 2 ≤ Z.card := by omega
    let m := Z.card
    let z : Fin m ↪o ℝ := Z.orderEmbOfFin rfl
    have hz_mem : ∀ i : Fin m, z i ∈ Z := fun i => Finset.orderEmbOfFin_mem Z rfl i
    have hstep : ∀ i : Fin (m - 1),
        ∃ y : ℝ, z ⟨i.val, by omega⟩ < y ∧ y < z ⟨i.val + 1, by omega⟩ ∧ f' y = 0 := by
      intro i
      let a := z ⟨i.val, by omega⟩
      let b := z ⟨i.val + 1, by omega⟩
      have hab : a < b := z.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      have hcont : ContinuousOn f (Set.Icc a b) :=
        fun x _ => (hderiv x).continuousAt.continuousWithinAt
      have hfa : f a = 0 := hZ a (hz_mem ⟨i.val, by omega⟩)
      have hfb : f b = 0 := hZ b (hz_mem ⟨i.val + 1, by omega⟩)
      obtain ⟨c, hcIoo, hfc⟩ := exists_hasDerivAt_eq_zero hab hcont (hfa.trans hfb.symm)
        (fun x _ => hderiv x)
      exact ⟨c, hcIoo.1, hcIoo.2, hfc⟩
    let y : Fin (m - 1) → ℝ := fun i => Classical.choose (hstep i)
    have hy_spec : ∀ i : Fin (m - 1),
        z ⟨i.val, by omega⟩ < y i ∧ y i < z ⟨i.val + 1, by omega⟩ ∧ f' (y i) = 0 :=
      fun i => Classical.choose_spec (hstep i)
    have hy_inj : Function.Injective y := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : y i < z ⟨i.val + 1, by omega⟩ := (hy_spec i).2.1
        have h2 : z ⟨i.val + 1, by omega⟩ ≤ z ⟨j.val, by omega⟩ :=
          z.monotone (Fin.mk_le_mk.mpr hlt)
        have h3 : z ⟨j.val, by omega⟩ < y j := (hy_spec j).1
        linarith
      · have h1 : y j < z ⟨j.val + 1, by omega⟩ := (hy_spec j).2.1
        have h2 : z ⟨j.val + 1, by omega⟩ ≤ z ⟨i.val, by omega⟩ :=
          z.monotone (Fin.mk_le_mk.mpr hgt)
        have h3 : z ⟨i.val, by omega⟩ < y i := (hy_spec i).1
        linarith
    let W : Finset ℝ := Finset.univ.image y
    have hW_zeros : ∀ w ∈ W, f' w = 0 := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact (hy_spec i).2.2
    have hW_card : W.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    have hle := hbound W hW_zeros
    omega

/-- **Root Theorem 2 (`exp_sum_zeros_bound` — Lemma M6.2(1))**:
Any nontrivial `M`-term real exponential sum with distinct exponents has at most `M - 1`
real zeros (`Z.card + 1 ≤ M`). -/
theorem exp_sum_zeros_bound :
    ∀ (M : ℕ) (α c : Fin M → ℝ),
      Function.Injective α →
      (∃ j : Fin M, c j ≠ 0) →
      ∀ Z : Finset ℝ,
        (∀ x ∈ Z, ∑ j : Fin M, c j * Real.exp (α j * x) = 0) →
        Z.card + 1 ≤ M
  | 0, _, _, _, ⟨j, _⟩, _, _ => Fin.elim0 j
  | M + 1, α, c, hα, ⟨j0, hj0⟩, Z, hZ => by
      by_cases hprev : ∃ i : Fin M, c i.castSucc ≠ 0
      · let αLast := α (Fin.last M)
        let α' : Fin M → ℝ := fun i => α i.castSucc - αLast
        let c' : Fin M → ℝ := fun i => c i.castSucc * (α i.castSucc - αLast)
        have hα'_inj : Function.Injective α' := by
          intro i₁ i₂ hEq
          have h1 : α i₁.castSucc = α i₂.castSucc := by dsimp [α'] at hEq; linarith
          exact Fin.castSucc_injective M (hα h1)
        have hc'_nz : ∃ i : Fin M, c' i ≠ 0 := by
          obtain ⟨i, hi⟩ := hprev
          refine ⟨i, mul_ne_zero hi ?_⟩
          intro hsub
          exact Fin.castSucc_ne_last i (hα (sub_eq_zero.mp hsub))
        let h : ℝ → ℝ := fun x =>
          c (Fin.last M) + ∑ i : Fin M, c i.castSucc * Real.exp (α' i * x)
        let h' : ℝ → ℝ := fun x => ∑ i : Fin M, c' i * Real.exp (α' i * x)
        have hderiv : ∀ x : ℝ, HasDerivAt h (h' x) x := by
          intro x
          have hsum : HasDerivAt
              (fun t => ∑ i : Fin M, c i.castSucc * Real.exp (α' i * t))
              (∑ i : Fin M, c' i * Real.exp (α' i * x)) x := by
            refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
            have hlin : HasDerivAt (fun t => α' i * t) (α' i) x := by
              simpa using (hasDerivAt_id x).const_mul (α' i)
            have hexp : HasDerivAt (fun t => Real.exp (α' i * t))
                (Real.exp (α' i * x) * α' i) x :=
              (Real.hasDerivAt_exp (α' i * x)).comp x hlin
            convert hexp.const_mul (c i.castSucc) using 1
            dsimp [c', α']; ring
          simpa [h, h'] using hsum.const_add (c (Fin.last M))
        have hZ_h : ∀ x ∈ Z, h x = 0 := by
          intro x hx
          have hfx := hZ x hx
          rw [Fin.sum_univ_castSucc] at hfx
          have hmul : Real.exp (-αLast * x) *
              ((∑ i : Fin M, c i.castSucc * Real.exp (α i.castSucc * x)) +
                c (Fin.last M) * Real.exp (αLast * x)) = 0 := by
            rw [hfx, mul_zero]
          have hrew : Real.exp (-αLast * x) *
              ((∑ i : Fin M, c i.castSucc * Real.exp (α i.castSucc * x)) +
                c (Fin.last M) * Real.exp (αLast * x)) = h x := by
            dsimp [h, α']
            rw [mul_add, Finset.mul_sum]
            have hlast : Real.exp (-αLast * x) * (c (Fin.last M) * Real.exp (αLast * x)) =
                c (Fin.last M) := by
              calc Real.exp (-αLast * x) * (c (Fin.last M) * Real.exp (αLast * x))
                  = c (Fin.last M) * (Real.exp (-αLast * x) * Real.exp (αLast * x)) := by ring
                _ = c (Fin.last M) * Real.exp (-αLast * x + αLast * x) := by rw [← Real.exp_add]
                _ = c (Fin.last M) := by simp
            have hterms : ∀ i : Fin M,
                Real.exp (-αLast * x) * (c i.castSucc * Real.exp (α i.castSucc * x)) =
                  c i.castSucc * Real.exp ((α i.castSucc - αLast) * x) := fun i => by
              calc Real.exp (-αLast * x) * (c i.castSucc * Real.exp (α i.castSucc * x))
                  = c i.castSucc * (Real.exp (-αLast * x) * Real.exp (α i.castSucc * x)) := by ring
                _ = c i.castSucc * Real.exp (-αLast * x + α i.castSucc * x) := by rw [← Real.exp_add]
                _ = c i.castSucc * Real.exp ((α i.castSucc - αLast) * x) := by congr 2; ring
            simp_rw [hterms]
            rw [hlast]; ring
          linarith
        have hM_pos : 1 ≤ M := by
          obtain ⟨i, _⟩ := hprev
          exact Nat.pos_of_ne_zero (Fin.pos i).ne'
        have hbound : ∀ W : Finset ℝ, (∀ y ∈ W, h' y = 0) → W.card ≤ M - 1 := by
          intro W hW
          have ih := exp_sum_zeros_bound M α' c' hα'_inj hc'_nz W hW
          omega
        have hZle := rolle_zeros_card_le hderiv hbound Z hZ_h
        omega
      · push Not at hprev
        have hcLast : c (Fin.last M) ≠ 0 := by
          cases j0 using Fin.lastCases with
          | last => exact hj0
          | cast i => exact False.elim (hj0 (hprev i))
        have hZempty : Z = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hfx := hZ x hx
          rw [Fin.sum_univ_castSucc] at hfx
          have hsum0 : ∑ i : Fin M, c i.castSucc * Real.exp (α i.castSucc * x) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hprev i, zero_mul]
          rw [hsum0, zero_add] at hfx
          exact mul_ne_zero hcLast (Real.exp_pos _).ne' hfx
        rw [hZempty, Finset.card_empty]
        omega

/-- **Root Theorem 3 (`exp_poly1_zeros_bound` — Lemma M6.2(2) & affine case of M6.2(3))**:
Any nontrivial `M`-term order-1 real exponential polynomial with distinct exponents has
at most `2 * M - 1` real zeros (`Z.card + 1 ≤ 2 * M`; in particular `≤ 3` at `M = 2`). -/
theorem exp_poly1_zeros_bound :
    ∀ (M : ℕ) (α a b : Fin M → ℝ),
      Function.Injective α →
      (∃ j : Fin M, a j ≠ 0 ∨ b j ≠ 0) →
      ∀ Z : Finset ℝ,
        (∀ x ∈ Z, ∑ j : Fin M, (a j * x + b j) * Real.exp (α j * x) = 0) →
        Z.card + 1 ≤ 2 * M
  | 0, _, _, _, _, ⟨j, _⟩, _, _ => Fin.elim0 j
  | M + 1, α, a, b, hα, ⟨j0, hj0⟩, Z, hZ => by
      by_cases hprev : ∃ i : Fin M, a i.castSucc ≠ 0 ∨ b i.castSucc ≠ 0
      · let αLast := α (Fin.last M)
        let β : Fin M → ℝ := fun i => α i.castSucc - αLast
        let a1 : Fin M → ℝ := fun i => a i.castSucc * β i
        let b1 : Fin M → ℝ := fun i => a i.castSucc + b i.castSucc * β i
        let a2 : Fin M → ℝ := fun i => a1 i * β i
        let b2 : Fin M → ℝ := fun i => a1 i + b1 i * β i
        have hβ_inj : Function.Injective β := by
          intro i₁ i₂ hEq
          have h1 : α i₁.castSucc = α i₂.castSucc := by dsimp [β] at hEq; linarith
          exact Fin.castSucc_injective M (hα h1)
        have hβ_ne : ∀ i : Fin M, β i ≠ 0 := by
          intro i h0
          exact Fin.castSucc_ne_last i (hα (sub_eq_zero.mp h0))
        have hab2_nz : ∃ i : Fin M, a2 i ≠ 0 ∨ b2 i ≠ 0 := by
          obtain ⟨i, hi⟩ := hprev
          refine ⟨i, ?_⟩
          by_contra hboth
          push Not at hboth
          have hβi := hβ_ne i
          have ha0 : a i.castSucc = 0 := by
            have h1 : a i.castSucc * (β i * β i) = 0 := by
              have := hboth.1; dsimp [a2, a1] at this; linarith
            rcases mul_eq_zero.mp h1 with h | h
            · exact h
            · exact False.elim ((mul_ne_zero hβi hβi) h)
          have hb0 : b i.castSucc = 0 := by
            have h2 := hboth.2
            dsimp [b2, b1, a1] at h2
            rw [ha0] at h2
            have h3 : b i.castSucc * (β i * β i) = 0 := by linarith
            rcases mul_eq_zero.mp h3 with h | h
            · exact h
            · exact False.elim ((mul_ne_zero hβi hβi) h)
          rcases hi with h | h
          · exact h ha0
          · exact h hb0
        let h : ℝ → ℝ := fun x =>
          (a (Fin.last M) * x + b (Fin.last M)) +
            ∑ i : Fin M, (a i.castSucc * x + b i.castSucc) * Real.exp (β i * x)
        let h1 : ℝ → ℝ := fun x =>
          a (Fin.last M) + ∑ i : Fin M, (a1 i * x + b1 i) * Real.exp (β i * x)
        let h2 : ℝ → ℝ := fun x =>
          ∑ i : Fin M, (a2 i * x + b2 i) * Real.exp (β i * x)
        have hterm_deriv : ∀ (u v r x : ℝ),
            HasDerivAt (fun t => (u * t + v) * Real.exp (r * t))
              ((u * r * x + (u + v * r)) * Real.exp (r * x)) x := by
          intro u v r x
          have hl : HasDerivAt (fun t => u * t + v) u x := by
            simpa using ((hasDerivAt_id x).const_mul u).add_const v
          have hr : HasDerivAt (fun t => r * t) r x := by
            simpa using (hasDerivAt_id x).const_mul r
          have he : HasDerivAt (fun t => Real.exp (r * t)) (Real.exp (r * x) * r) x :=
            (Real.hasDerivAt_exp (r * x)).comp x hr
          convert hl.mul he using 1; ring
        have hd1 : ∀ x : ℝ, HasDerivAt h (h1 x) x := by
          intro x
          have hlin : HasDerivAt (fun t => a (Fin.last M) * t + b (Fin.last M))
              (a (Fin.last M)) x := by
            simpa using ((hasDerivAt_id x).const_mul (a (Fin.last M))).add_const (b (Fin.last M))
          have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin M)))
            (fun i _ => hterm_deriv (a i.castSucc) (b i.castSucc) (β i) x)
          exact hlin.add hsum
        have hd2 : ∀ x : ℝ, HasDerivAt h1 (h2 x) x := by
          intro x
          have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin M)))
            (fun i _ => hterm_deriv (a1 i) (b1 i) (β i) x)
          simpa [h1, h2] using hsum.const_add (a (Fin.last M))
        have hZ_h : ∀ x ∈ Z, h x = 0 := by
          intro x hx
          have hfx := hZ x hx
          rw [Fin.sum_univ_castSucc] at hfx
          have hmul : Real.exp (-αLast * x) *
              ((∑ i : Fin M, (a i.castSucc * x + b i.castSucc) * Real.exp (α i.castSucc * x)) +
                (a (Fin.last M) * x + b (Fin.last M)) * Real.exp (αLast * x)) = 0 := by
            rw [hfx, mul_zero]
          have hrew : Real.exp (-αLast * x) *
              ((∑ i : Fin M, (a i.castSucc * x + b i.castSucc) * Real.exp (α i.castSucc * x)) +
                (a (Fin.last M) * x + b (Fin.last M)) * Real.exp (αLast * x)) = h x := by
            dsimp [h, β]
            rw [mul_add, Finset.mul_sum]
            have hlast : Real.exp (-αLast * x) *
                ((a (Fin.last M) * x + b (Fin.last M)) * Real.exp (αLast * x)) =
                a (Fin.last M) * x + b (Fin.last M) := by
              calc Real.exp (-αLast * x) *
                    ((a (Fin.last M) * x + b (Fin.last M)) * Real.exp (αLast * x))
                  = (a (Fin.last M) * x + b (Fin.last M)) *
                      (Real.exp (-αLast * x) * Real.exp (αLast * x)) := by ring
                _ = (a (Fin.last M) * x + b (Fin.last M)) *
                      Real.exp (-αLast * x + αLast * x) := by rw [← Real.exp_add]
                _ = a (Fin.last M) * x + b (Fin.last M) := by simp
            have hterms : ∀ i : Fin M,
                Real.exp (-αLast * x) *
                  ((a i.castSucc * x + b i.castSucc) * Real.exp (α i.castSucc * x)) =
                  (a i.castSucc * x + b i.castSucc) * Real.exp ((α i.castSucc - αLast) * x) :=
              fun i => by
                calc Real.exp (-αLast * x) *
                      ((a i.castSucc * x + b i.castSucc) * Real.exp (α i.castSucc * x))
                    = (a i.castSucc * x + b i.castSucc) *
                        (Real.exp (-αLast * x) * Real.exp (α i.castSucc * x)) := by ring
                  _ = (a i.castSucc * x + b i.castSucc) *
                        Real.exp (-αLast * x + α i.castSucc * x) := by rw [← Real.exp_add]
                  _ = (a i.castSucc * x + b i.castSucc) *
                        Real.exp ((α i.castSucc - αLast) * x) := by congr 2; ring
            simp_rw [hterms]
            rw [hlast]; ring
          linarith
        have hM_pos : 1 ≤ M := by
          obtain ⟨i, _⟩ := hprev
          exact Nat.pos_of_ne_zero (Fin.pos i).ne'
        have hb2 : ∀ W : Finset ℝ, (∀ y ∈ W, h2 y = 0) → W.card ≤ 2 * M - 1 := by
          intro W hW
          have ih := exp_poly1_zeros_bound M β a2 b2 hβ_inj hab2_nz W hW
          omega
        have hb1 : ∀ W : Finset ℝ, (∀ y ∈ W, h1 y = 0) → W.card ≤ 2 * M := by
          intro W hW
          have hle := rolle_zeros_card_le hd2 hb2 W hW
          omega
        have hZle := rolle_zeros_card_le hd1 hb1 Z hZ_h
        omega
      · push Not at hprev
        have hlast_nz : a (Fin.last M) ≠ 0 ∨ b (Fin.last M) ≠ 0 := by
          cases j0 using Fin.lastCases with
          | last => exact hj0
          | cast i =>
              rcases hj0 with ha | hb
              · exact False.elim (ha (hprev i).1)
              · exact False.elim (hb (hprev i).2)
        have hcard_le1 : Z.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have hlin : ∀ t ∈ Z, a (Fin.last M) * t + b (Fin.last M) = 0 := by
            intro t ht
            have hft := hZ t ht
            rw [Fin.sum_univ_castSucc] at hft
            have hsum0 : ∑ i : Fin M,
                (a i.castSucc * t + b i.castSucc) * Real.exp (α i.castSucc * t) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [(hprev i).1, (hprev i).2]; ring
            rw [hsum0, zero_add] at hft
            rcases mul_eq_zero.mp hft with h0 | hexp0
            · exact h0
            · exact False.elim ((Real.exp_pos _).ne' hexp0)
          have hx0 := hlin x hx
          have hy0 := hlin y hy
          rcases hlast_nz with ha | hb
          · have hdiff : a (Fin.last M) * (x - y) = 0 := by linarith
            rcases mul_eq_zero.mp hdiff with h0 | hxy
            · exact False.elim (ha h0)
            · linarith
          · rcases eq_or_ne (a (Fin.last M)) 0 with ha0 | ha
            · rw [ha0, zero_mul, zero_add] at hx0; exact False.elim (hb hx0)
            · have hdiff : a (Fin.last M) * (x - y) = 0 := by linarith
              rcases mul_eq_zero.mp hdiff with h0 | hxy
              · exact False.elim (ha h0)
              · linarith
        omega

/-- **Root Theorem 4 (`weighted_rolle_step` & `weighted_rolle_iter` — Lemma M6.2(3))**:
1. Single weighted-Rolle operator `(D - c) f = f' - c f`: if `(D - c) f` has at most `k`
   zeros, then `f` has at most `k + 1` zeros.
2. Iterated chain of `m` weighted-Rolle steps `(D - c_i) F_i = F_{i+1}` terminating in a
   nowhere-zero function `F_m` bounds the real zeros of `F_0` by `≤ m` (giving `S(q'') ≤ d + 2`
   when `m = 4 + (d - 2) = d + 2` in Lemma M6.2(3)!). -/
theorem weighted_rolle_step {f f' : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hbound : ∀ W : Finset ℝ, (∀ y ∈ W, f' y - c * f y = 0) → W.card ≤ k) :
    ∀ Z : Finset ℝ, (∀ x ∈ Z, f x = 0) → Z.card ≤ k + 1 := by
  let g : ℝ → ℝ := fun x => Real.exp (-c * x) * f x
  let g' : ℝ → ℝ := fun x => Real.exp (-c * x) * (f' x - c * f x)
  have hgderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hlin : HasDerivAt (fun t => -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hexp : HasDerivAt (fun t => Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x :=
      (Real.hasDerivAt_exp (-c * x)).comp x hlin
    convert hexp.mul (hderiv x) using 1
    dsimp [g']; ring
  have hgbound : ∀ W : Finset ℝ, (∀ y ∈ W, g' y = 0) → W.card ≤ k := by
    intro W hW
    refine hbound W fun y hy => ?_
    have h0 := hW y hy
    dsimp [g'] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  intro Z hZ
  refine rolle_zeros_card_le hgderiv hgbound Z fun x hx => ?_
  dsimp [g]; rw [hZ x hx, mul_zero]

/-- **Root Theorem 5 (`weighted_rolle_iter` — `m`-step weighted-Rolle zero bound)**: -/
theorem weighted_rolle_iter :
    ∀ (m : ℕ) (F : Fin (m + 1) → ℝ → ℝ) (c : Fin m → ℝ),
      (∀ (i : Fin m) (x : ℝ), HasDerivAt (F i.castSucc) (c i * F i.castSucc x + F i.succ x) x) →
      (∀ x : ℝ, F (Fin.last m) x ≠ 0) →
      ∀ Z : Finset ℝ, (∀ x ∈ Z, F 0 x = 0) → Z.card ≤ m
  | 0, F, _, _, hnz, Z, hZ => by
      have hEmpty : Z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact hnz x (hZ x hx)
      rw [hEmpty, Finset.card_empty]
  | m + 1, F, c, hstep, hnz, Z, hZ => by
      let F' : Fin (m + 1) → ℝ → ℝ := fun i => F i.succ
      let c' : Fin m → ℝ := fun i => c i.succ
      have hstep' : ∀ (i : Fin m) (x : ℝ),
          HasDerivAt (F' i.castSucc) (c' i * F' i.castSucc x + F' i.succ x) x := fun i x => by
        dsimp [F', c']
        exact hstep i.succ x
      have hnz' : ∀ x : ℝ, F' (Fin.last m) x ≠ 0 := fun x => hnz x
      have ih := weighted_rolle_iter m F' c' hstep' hnz'
      have hderiv0 : ∀ x : ℝ, HasDerivAt (F 0) (c 0 * F 0 x + F' 0 x) x := fun x =>
        hstep 0 x
      have hbound0 : ∀ W : Finset ℝ,
          (∀ y ∈ W, (c 0 * F 0 y + F' 0 y) - c 0 * F 0 y = 0) → W.card ≤ m := fun W hW =>
        ih W fun y hy => by linarith [hW y hy]
      exact weighted_rolle_step hderiv0 hbound0 Z hZ

/-- **Root Theorem 6 (`boundary_exp_poly1_annihilated` — Lemma M6.2(3) boundary annihilation)**:
Two applications of `(D - c)` annihilate `(a * x + b) * exp (c * x)` identically, while
multiplying any exponential kernel `exp (y * x)` by `(y - c)^2` (so `(D - K)^2 (D + K)^2`
annihilates both `±K` boundary terms and multiplies the interior kernel by `(y^2 - K^2)^2 ≥ 0`). -/
theorem boundary_exp_poly1_annihilated (a b c y : ℝ) :
    (∀ x : ℝ, HasDerivAt (fun t => (a * t + b) * Real.exp (c * t))
      (c * ((a * x + b) * Real.exp (c * x)) + a * Real.exp (c * x)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun t => a * Real.exp (c * t))
      (c * (a * Real.exp (c * x)) + 0) x) ∧
    (∀ x : ℝ, HasDerivAt (fun t => Real.exp (y * t))
      (c * Real.exp (y * x) + (y - c) * Real.exp (y * x)) x) ∧
    ((y - c) ^ 2 * (y + c) ^ 2 = (y ^ 2 - c ^ 2) ^ 2 ∧ 0 ≤ (y ^ 2 - c ^ 2) ^ 2) := by
  refine ⟨?_, ?_, ?_, by ring, sq_nonneg _⟩
  · intro x
    have hl : HasDerivAt (fun t => a * t + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    have hr : HasDerivAt (fun t => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have he : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * x) * c) x :=
      (Real.hasDerivAt_exp (c * x)).comp x hr
    convert hl.mul he using 1; ring
  · intro x
    have hr : HasDerivAt (fun t => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have he : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * x) * c) x :=
      (Real.hasDerivAt_exp (c * x)).comp x hr
    convert he.const_mul a using 1; ring
  · intro x
    have hr : HasDerivAt (fun t => y * t) y x := by
      simpa using (hasDerivAt_id x).const_mul y
    have he : HasDerivAt (fun t => Real.exp (y * t)) (Real.exp (y * x) * y) x :=
      (Real.hasDerivAt_exp (y * x)).comp x hr
    convert he using 1; ring

/-! ## Section 2: M6 — Deep Constant-Width Binary-Modular ReLU Readout (Theorem M6.4) -/

/-- ReLU activation `max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Bit-`j` trapezoidal ReLU step `ψ_j(u) ∈ [0, 1]`. -/
noncomputable def psiStep (j : ℕ) (u : ℝ) : ℝ :=
  4 * (relu (u - ((2 : ℝ) ^ j - 5 / 8)) - relu (u - ((2 : ℝ) ^ j - 3 / 8)))

/-- Configurable Layer-0 clamp onto `[-δ, 2^k - 1 + δ]`. -/
noncomputable def clampL0With (δ : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  -δ + relu (u + δ) - relu (u - ((2 : ℝ) ^ k - 1 + δ))

/-- Recursive execution of layers `j-1, ..., 0` returning `(u_0, m_0)`. -/
noncomputable def runLayers : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, u, m => (u, m)
  | j + 1, u, m =>
      let p := psiStep j u
      runLayers j (u - (2 : ℝ) ^ j * p) (m + (2 : ℝ) ^ j * p)

/-- Standard `5/16`-clamped deep binary-modular ReLU network (`2(k+1)` scalar ReLUs). -/
noncomputable def deepReluMod (k : ℕ) (u : ℝ) : ℝ × ℝ :=
  runLayers k (clampL0With (5 / 16) k u) 0

/-- Exact-arithmetic `3/8`-clamped deep binary-modular ReLU network. -/
noncomputable def deepReluModExact (k : ℕ) (u : ℝ) : ℝ × ℝ :=
  runLayers k (clampL0With (3 / 8) k u) 0

private lemma psiStep_eq_zero {j : ℕ} {u : ℝ} (hu : u ≤ (2 : ℝ) ^ j - 5 / 8) :
    psiStep j u = 0 := by
  unfold psiStep relu
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma psiStep_eq_one {j : ℕ} {u : ℝ} (hu : (2 : ℝ) ^ j - 3 / 8 ≤ u) :
    psiStep j u = 1 := by
  unfold psiStep relu
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma psiStep_bounds (j : ℕ) (u : ℝ) :
    0 ≤ psiStep j u ∧ psiStep j u ≤ 1 := by
  unfold psiStep relu
  by_cases h1 : u ≤ (2 : ℝ) ^ j - 5 / 8
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num
  · by_cases h2 : u ≤ (2 : ℝ) ^ j - 3 / 8
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      constructor <;> linarith
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num

private lemma runLayers_exact_three_eighths :
    ∀ (j : ℕ) (mLo : ℕ) (u mAcc : ℝ),
      mLo < 2 ^ j →
      |u - (mLo : ℝ)| ≤ 3 / 8 →
      runLayers j u mAcc = (u - (mLo : ℝ), mAcc + (mLo : ℝ))
  | 0, mLo, u, mAcc, hm, _ => by
      have hm0 : mLo = 0 := by omega
      subst hm0; simp [runLayers]
  | j + 1, mLo, u, mAcc, hm, hu => by
      have habs := abs_le.mp hu
      unfold runLayers; dsimp only
      by_cases hbit : mLo < 2 ^ j
      · have hm_le : (mLo : ℝ) ≤ (2 : ℝ) ^ j - 1 := by
          have hnat : mLo + 1 ≤ 2 ^ j := hbit
          have hcast : ((mLo + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hcast; linarith
        have hpsi : psiStep j u = 0 := psiStep_eq_zero (by linarith)
        rw [hpsi, mul_zero, sub_zero, add_zero]
        exact runLayers_exact_three_eighths j mLo u mAcc hbit hu
      · have hge : 2 ^ j ≤ mLo := Nat.le_of_not_lt hbit
        have hgeR : (2 : ℝ) ^ j ≤ (mLo : ℝ) := by exact_mod_cast hge
        have hpsi : psiStep j u = 1 := psiStep_eq_one (by linarith)
        rw [hpsi, mul_one]
        let mRem := mLo - 2 ^ j
        have hmRem_lt : mRem < 2 ^ j := by
          have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
          omega
        have hmRem_cast : (mRem : ℝ) = (mLo : ℝ) - (2 : ℝ) ^ j := by
          simpa [mRem] using Nat.cast_sub (R := ℝ) hge
        have hu' : |u - (2 : ℝ) ^ j - (mRem : ℝ)| ≤ 3 / 8 := by
          rw [hmRem_cast]
          have heq : u - (2 : ℝ) ^ j - ((mLo : ℝ) - (2 : ℝ) ^ j) = u - (mLo : ℝ) := by ring
          rw [heq]; exact hu
        have ih := runLayers_exact_three_eighths j mRem (u - (2 : ℝ) ^ j) (mAcc + (2 : ℝ) ^ j)
          hmRem_lt hu'
        rw [ih, hmRem_cast]; ext <;> ring

/-- **Root Theorem 7 (`deep_relu_binary_mod_exact` — Theorem M6.4(1), BOTH `5/16` & `3/8` margins)**:
Exact bit-by-bit recovery `m_0 = mStar`, `u_0 = u - mStar` for all `mStar < 2^k` on
`|u - mStar| ≤ 5/16` (finite-wordlength guard clamp) and `|u - mStar| ≤ 3/8` (exact clamp). -/
theorem deep_relu_binary_mod_exact (k mStar : ℕ) (u : ℝ) (hm : mStar < 2 ^ k) :
    (|u - (mStar : ℝ)| ≤ 5 / 16 → deepReluMod k u = (u - (mStar : ℝ), (mStar : ℝ))) ∧
    (|u - (mStar : ℝ)| ≤ 3 / 8 → deepReluModExact k u = (u - (mStar : ℝ), (mStar : ℝ))) := by
  have hm_ge : (0 : ℝ) ≤ (mStar : ℝ) := Nat.cast_nonneg mStar
  have hm_le : (mStar : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have hnat : mStar + 1 ≤ 2 ^ k := hm
    have hcast : ((mStar + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  refine ⟨?_, ?_⟩
  · intro hu
    have habs := abs_le.mp hu
    have hclamp : clampL0With (5 / 16) k u = u := by
      unfold clampL0With relu
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    unfold deepReluMod
    rw [hclamp, runLayers_exact_three_eighths k mStar u 0 hm (by linarith), zero_add]
  · intro hu
    have habs := abs_le.mp hu
    have hclamp : clampL0With (3 / 8) k u = u := by
      unfold clampL0With relu
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    unfold deepReluModExact
    rw [hclamp, runLayers_exact_three_eighths k mStar u 0 hm hu, zero_add]

private lemma runLayers_bounded :
    ∀ (j : ℕ) (u mAcc : ℝ),
      -(3 / 8 : ℝ) ≤ u →
      u ≤ (2 : ℝ) ^ j - 1 + 3 / 8 →
      -(3 / 8 : ℝ) ≤ (runLayers j u mAcc).1 ∧
      (runLayers j u mAcc).1 ≤ 3 / 8 ∧
      mAcc ≤ (runLayers j u mAcc).2 ∧
      (runLayers j u mAcc).2 ≤ mAcc + ((2 : ℝ) ^ j - 1)
  | 0, u, mAcc, hul, huu => by
      simp only [runLayers, pow_zero]
      exact ⟨hul, by linarith, le_rfl, by linarith⟩
  | j + 1, u, mAcc, hul, huu => by
      unfold runLayers; dsimp only
      have hp := psiStep_bounds j u
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
      have hu'_bounds : -(3 / 8 : ℝ) ≤ u - (2 : ℝ) ^ j * psiStep j u ∧
          u - (2 : ℝ) ^ j * psiStep j u ≤ (2 : ℝ) ^ j - 1 + 3 / 8 := by
        by_cases h1 : u ≤ (2 : ℝ) ^ j - 5 / 8
        · rw [psiStep_eq_zero h1, mul_zero, sub_zero]; exact ⟨hul, by linarith⟩
        · by_cases h2 : u ≤ (2 : ℝ) ^ j - 3 / 8
          · have hpsi_eq : psiStep j u = 4 * (u - ((2 : ℝ) ^ j - 5 / 8)) := by
              unfold psiStep relu
              rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
            rw [hpsi_eq]
            have hfac : 0 ≤ 4 * (2 : ℝ) ^ j - 1 := by linarith
            have hlow : -(3 / 8 : ℝ) ≤ u - (2 : ℝ) ^ j * (4 * (u - ((2 : ℝ) ^ j - 5 / 8))) := by
              have hrew : u - (2 : ℝ) ^ j * (4 * (u - ((2 : ℝ) ^ j - 5 / 8))) - (-(3 / 8)) =
                  (4 * (2 : ℝ) ^ j - 1) * (((2 : ℝ) ^ j - 3 / 8) - u) := by ring
              nlinarith
            have hhi : u - (2 : ℝ) ^ j * (4 * (u - ((2 : ℝ) ^ j - 5 / 8))) ≤ (2 : ℝ) ^ j - 1 + 3 / 8 := by
              have hrew : ((2 : ℝ) ^ j - 1 + 3 / 8) -
                  (u - (2 : ℝ) ^ j * (4 * (u - ((2 : ℝ) ^ j - 5 / 8)))) =
                  (4 * (2 : ℝ) ^ j - 1) * (u - ((2 : ℝ) ^ j - 5 / 8)) := by ring
              nlinarith
            exact ⟨hlow, hhi⟩
          · rw [psiStep_eq_one (by linarith), mul_one]
            have h2pow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by ring
            exact ⟨by linarith, by linarith⟩
      have ih := runLayers_bounded j (u - (2 : ℝ) ^ j * psiStep j u)
        (mAcc + (2 : ℝ) ^ j * psiStep j u) hu'_bounds.1 hu'_bounds.2
      have h2pow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by ring
      refine ⟨ih.1, ih.2.1, ?_, ?_⟩
      · have : 0 ≤ (2 : ℝ) ^ j * psiStep j u := by nlinarith
        linarith [ih.2.2.1]
      · have : (2 : ℝ) ^ j * psiStep j u ≤ (2 : ℝ) ^ j := by nlinarith
        linarith [ih.2.2.2]

/-- **Root Theorem 8 (`deep_relu_binary_mod_bounded` — Theorem M6.4(2))**:
For EVERY `k : ℕ`, EVERY `δ ∈ [0, 3/8]` (covering both `5/16` and `3/8`), and EVERY `u : ℝ`,
`u_0 ∈ [-3/8, 3/8]` and `m_0 ∈ [0, 2^k - 1]`. -/
theorem deep_relu_binary_mod_bounded (k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 3 / 8) (u : ℝ) :
    let out := runLayers k (clampL0With δ k u) 0;
    -(3 / 8 : ℝ) ≤ out.1 ∧ out.1 ≤ 3 / 8 ∧ 0 ≤ out.2 ∧ out.2 ≤ (2 : ℝ) ^ k - 1 := by
  intro out
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
  have hclamp : -(3 / 8 : ℝ) ≤ clampL0With δ k u ∧ clampL0With δ k u ≤ (2 : ℝ) ^ k - 1 + 3 / 8 := by
    unfold clampL0With relu
    by_cases h1 : u + δ ≤ 0
    · rw [max_eq_right h1, max_eq_right (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · by_cases h2 : u ≤ (2 : ℝ) ^ k - 1 + δ
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        exact ⟨by linarith, by linarith⟩
  have h := runLayers_bounded k (clampL0With δ k u) 0 hclamp.1 hclamp.2
  exact ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩

/-! ## Section 3: M7 — Sharper One-Sided BSS Barrier & Augmented-Space Pool (Thms M7.1–M7.2) -/

/-- **Root Theorem 9 (`bss_cs_shift_ineq` — Theorem M7.1 v2 weighted Cauchy-Schwarz shift)**:
With the zero-square-root shift `δ = 1 / (1 + u)` (`u > 0`) and positive eigenvalues `x_i > 0`
summing to `∑ x_i ≤ u`, setting `y_i = x_i / (1 - δ x_i)` and `Δ = ∑ (y_i - x_i)`:
1. `0 < 1 - δ x_i` for all `i`, and `Δ = δ ∑ x_i y_i`;
2. Division-free barrier preservation: `Δ * (1 + ∑ y_i) ≤ ∑ y_i^2`;
3. When `Δ > 0`: `1 ≤ (∑ y_i^2) / Δ - ∑ y_i`. -/
theorem bss_cs_shift_ineq {r : ℕ} {u : ℝ} (hu : 0 < u)
    (x : Fin r → ℝ) (hx : ∀ i : Fin r, 0 < x i) (hsum : ∑ i : Fin r, x i ≤ u) :
    let δ : ℝ := 1 / (1 + u)
    let y : Fin r → ℝ := fun i => x i / (1 - δ * x i)
    let Δ : ℝ := ∑ i : Fin r, (y i - x i)
    (∀ i : Fin r, 0 < 1 - δ * x i) ∧
    (Δ = δ * ∑ i : Fin r, x i * y i) ∧
    (Δ * (1 + ∑ i : Fin r, y i) ≤ ∑ i : Fin r, (y i) ^ 2) ∧
    (0 < Δ → 1 ≤ (∑ i : Fin r, (y i) ^ 2) / Δ - ∑ i : Fin r, y i) := by
  intro δ y Δ
  have h1u : 0 < 1 + u := by linarith
  have hδ_pos : 0 < δ := div_pos one_pos h1u
  have hδu_lt1 : δ * u < 1 := by
    dsimp [δ]
    rw [one_div_mul_eq_div, div_lt_one h1u]
    linarith
  have hxi_le_u : ∀ i : Fin r, x i ≤ u := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ i)) hsum
  have h1dxi : ∀ i : Fin r, 0 < 1 - δ * x i := fun i => by
    have : δ * x i ≤ δ * u := mul_le_mul_of_nonneg_left (hxi_le_u i) hδ_pos.le
    linarith
  have hy_pos : ∀ i : Fin r, 0 < y i := fun i => div_pos (hx i) (h1dxi i)
  have hΔ_eq : Δ = δ * ∑ i : Fin r, x i * y i := by
    dsimp [Δ, y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hden : 1 - δ * x i ≠ 0 := (h1dxi i).ne'
    have hden' : 1 - x i * δ ≠ 0 := by linarith [h1dxi i]
    field_simp [hden, hden']
    ring
  have hquad_id : ∑ i : Fin r, (y i) ^ 2 - ∑ i : Fin r, x i * y i =
      δ * ∑ i : Fin r, x i * (y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [y]
    have hden : 1 - δ * x i ≠ 0 := (h1dxi i).ne'
    have hden' : 1 - x i * δ ≠ 0 := by linarith [h1dxi i]
    field_simp [hden, hden']
    ring
  -- Weighted Cauchy-Schwarz: (∑ x_i y_i)^2 ≤ (∑ x_i) * (∑ x_i y_i^2)
  have hcs : (∑ i : Fin r, x i * y i) ^ 2 ≤ (∑ i : Fin r, x i) * (∑ i : Fin r, x i * (y i) ^ 2) := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
      (fun i => Real.sqrt (x i)) (fun i => Real.sqrt (x i) * y i)
    have hlhs : ∑ i : Fin r, Real.sqrt (x i) * (Real.sqrt (x i) * y i) =
        ∑ i : Fin r, x i * y i :=
      Finset.sum_congr rfl fun i _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hx i).le]
    have hr1 : ∑ i : Fin r, Real.sqrt (x i) ^ 2 = ∑ i : Fin r, x i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hx i).le
    have hr2 : ∑ i : Fin r, (Real.sqrt (x i) * y i) ^ 2 = ∑ i : Fin r, x i * (y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hx i).le]
    rwa [hlhs, hr1, hr2] at hraw
  have hΔ_sq_le : Δ ^ 2 ≤ δ * ∑ i : Fin r, x i * (y i) ^ 2 := by
    have hδsum_le1 : δ * ∑ i : Fin r, x i ≤ 1 := by
      have : δ * ∑ i : Fin r, x i ≤ δ * u := mul_le_mul_of_nonneg_left hsum hδ_pos.le
      linarith
    have hxy2_nn : 0 ≤ δ * ∑ i : Fin r, x i * (y i) ^ 2 :=
      mul_nonneg hδ_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg (y i)))
    rw [hΔ_eq, mul_pow]
    calc δ ^ 2 * (∑ i : Fin r, x i * y i) ^ 2
        ≤ δ ^ 2 * ((∑ i : Fin r, x i) * (∑ i : Fin r, x i * (y i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
      _ = (δ * ∑ i : Fin r, x i) * (δ * ∑ i : Fin r, x i * (y i) ^ 2) := by ring
      _ ≤ 1 * (δ * ∑ i : Fin r, x i * (y i) ^ 2) := mul_le_mul_of_nonneg_right hδsum_le1 hxy2_nn
      _ = δ * ∑ i : Fin r, x i * (y i) ^ 2 := one_mul _
  have hsum_xy : ∑ i : Fin r, x i * y i = (1 + u) * Δ := by
    rw [hΔ_eq]
    dsimp [δ]
    field_simp [h1u.ne']
  have hsum_y_eq : ∑ i : Fin r, y i = (∑ i : Fin r, x i) + Δ := by
    dsimp [Δ]; rw [Finset.sum_sub_distrib]; ring
  have hΔ_nn : 0 ≤ Δ := by
    rw [hΔ_eq]
    exact mul_nonneg hδ_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (hy_pos i).le)
  have hmain : Δ * (1 + ∑ i : Fin r, y i) ≤ ∑ i : Fin r, (y i) ^ 2 := by
    rw [hsum_y_eq]
    have h1 : (1 + u) * Δ + Δ ^ 2 ≤ ∑ i : Fin r, (y i) ^ 2 := by linarith
    have h2 : Δ * (1 + (∑ i : Fin r, x i) + Δ) ≤ Δ * (1 + u + Δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hΔ_nn
    linarith [show Δ * (1 + u + Δ) = (1 + u) * Δ + Δ ^ 2 by ring]
  refine ⟨h1dxi, hΔ_eq, hmain, ?_⟩
  intro hΔpos
  have hdiv := (le_div_iff₀ hΔpos).mpr (by linarith [hmain] : (1 + ∑ i : Fin r, y i) * Δ ≤ ∑ i : Fin r, (y i) ^ 2)
  linarith

/-- **Root Theorem 10 (`bss_tight_step_count_bound` — Theorem M7.1 v2 exact `r(√K + 1)^2` law)**:
With `δ = 1/(1 + u)` and `u = 1 / √K` (`K > 0`), `(1 + u) * (K * r + r / u) = r * (√K + 1)^2`
identically (evaluating to `4 * r` at `K = 1`!). -/
theorem bss_tight_step_count_bound {r K : ℝ} (hK : 0 < K) :
    let u := 1 / Real.sqrt K
    (1 + u) * (K * r + r / u) = r * (Real.sqrt K + 1) ^ 2 ∧
    (1 + (1 : ℝ) / Real.sqrt 1) * (1 * r + r / (1 / Real.sqrt 1)) = 4 * r := by
  intro u
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  refine ⟨?_, ?_⟩
  · dsimp [u]
    set sK := Real.sqrt K
    have hsK_sq : sK ^ 2 = K := Real.sq_sqrt hK.le
    rw [← hsK_sq]
    field_simp [hsK.ne']
  · rw [Real.sqrt_one]; ring

/-- Euclidean dot product on `Fin n → ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u

/-- **Root Theorem 11 (`aug_pool_gram_psd` — Theorem M7.2 Gram domination & `‖v_t‖₂² ≤ 1`)**:
If `Cᵀ C ⪰ K * r • M` and each past action `c_s` (`s : Fin t`, `t < K`) obeys the
Kiefer-Wolfowitz Cauchy-Schwarz bound `(dot c_s x)^2 ≤ r * dot x (M *ᵥ x)`, then:
1. The remaining Gram matrix `G := CTC - ∑ s, outer(c_s)` dominates `((K - t) * r) • M` and
   in particular `r • M`;
2. For any new action `c` obeying `(dot c x)^2 ≤ r * dot x (M *ᵥ x)` and solution `G *ᵥ x = c`,
   we have `0 ≤ dot c x` and `dot c x ≤ 1` (`‖v_t‖₂² = cᵀ G⁻¹ c ≤ 1`!). -/
theorem aug_pool_gram_psd {r K t : ℕ} (htK : t < K)
    (M CTC : Matrix (Fin r) (Fin r) ℝ)
    (hM_psd : ∀ x : Fin r → ℝ, 0 ≤ dot x (M.mulVec x))
    (hCTC : ∀ x : Fin r → ℝ, ((K : ℝ) * (r : ℝ)) * dot x (M.mulVec x) ≤ dot x (CTC.mulVec x))
    (cPast : Fin t → (Fin r → ℝ))
    (hKW_past : ∀ (s : Fin t) (x : Fin r → ℝ), (dot (cPast s) x) ^ 2 ≤ (r : ℝ) * dot x (M.mulVec x)) :
    let G : Matrix (Fin r) (Fin r) ℝ :=
      CTC - ∑ s : Fin t, Matrix.of fun i j => cPast s i * cPast s j
    (∀ x : Fin r → ℝ, ((K - t : ℕ) : ℝ) * (r : ℝ) * dot x (M.mulVec x) ≤ dot x (G.mulVec x)) ∧
    (∀ x : Fin r → ℝ, (r : ℝ) * dot x (M.mulVec x) ≤ dot x (G.mulVec x)) ∧
    (∀ (c x : Fin r → ℝ),
      (∀ z : Fin r → ℝ, (dot c z) ^ 2 ≤ (r : ℝ) * dot z (M.mulVec z)) →
      G.mulVec x = c →
      0 ≤ dot c x ∧ dot c x ≤ 1) := by
  intro G
  have hG_quad : ∀ x : Fin r → ℝ,
      dot x (G.mulVec x) = dot x (CTC.mulVec x) - ∑ s : Fin t, (dot (cPast s) x) ^ 2 := by
    intro x
    have houter : ∀ s : Fin t,
        dot x ((Matrix.of fun i j => cPast s i * cPast s j).mulVec x) = (dot (cPast s) x) ^ 2 := by
      intro s
      unfold dot
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hterm : ∀ i : Fin r, x i * ∑ j : Fin r, cPast s i * cPast s j * x j =
          (cPast s i * x i) * ∑ j : Fin r, cPast s j * x j := fun i => by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm, ← Finset.sum_mul, sq]
    have hsum_mv : (∑ s : Fin t, Matrix.of fun i j => cPast s i * cPast s j).mulVec x =
        ∑ s : Fin t, (Matrix.of fun i j => cPast s i * cPast s j).mulVec x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hsub_dot : dot x (G.mulVec x) = dot x (CTC.mulVec x) -
        dot x ((∑ s : Fin t, Matrix.of fun i j => cPast s i * cPast s j).mulVec x) := by
      dsimp [G, dot]
      rw [Matrix.sub_mulVec, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply, mul_sub]
    rw [hsub_dot, hsum_mv]
    congr 1
    have hdot_sum : ∀ (f : Fin t → Fin r → ℝ), dot x (∑ s : Fin t, f s) = ∑ s : Fin t, dot x (f s) := by
      intro f
      unfold dot
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hdot_sum]
    exact Finset.sum_congr rfl fun s _ => houter s
  have hdom1 : ∀ x : Fin r → ℝ,
      ((K - t : ℕ) : ℝ) * (r : ℝ) * dot x (M.mulVec x) ≤ dot x (G.mulVec x) := by
    intro x
    rw [hG_quad x]
    have hpast_sum : ∑ s : Fin t, (dot (cPast s) x) ^ 2 ≤ (t : ℝ) * ((r : ℝ) * dot x (M.mulVec x)) := by
      calc ∑ s : Fin t, (dot (cPast s) x) ^ 2
          ≤ ∑ _s : Fin t, (r : ℝ) * dot x (M.mulVec x) := Finset.sum_le_sum fun s _ => hKW_past s x
        _ = (t : ℝ) * ((r : ℝ) * dot x (M.mulVec x)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((K - t : ℕ) : ℝ) = (K : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt htK)
    rw [hcast]
    linarith [hCTC x]
  have hdom2 : ∀ x : Fin r → ℝ, (r : ℝ) * dot x (M.mulVec x) ≤ dot x (G.mulVec x) := by
    intro x
    have h1le : (1 : ℝ) ≤ ((K - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - t)
    have hrM_nn : 0 ≤ (r : ℝ) * dot x (M.mulVec x) := mul_nonneg (Nat.cast_nonneg r) (hM_psd x)
    have hmul : 1 * ((r : ℝ) * dot x (M.mulVec x)) ≤ ((K - t : ℕ) : ℝ) * ((r : ℝ) * dot x (M.mulVec x)) :=
      mul_le_mul_of_nonneg_right h1le hrM_nn
    linarith [hdom1 x]
  refine ⟨hdom1, hdom2, ?_⟩
  intro c x hKW hGx
  have hdot_eq : dot c x = dot x (G.mulVec x) := by
    rw [hGx]
    unfold dot
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hnn : 0 ≤ dot c x := by
    rw [hdot_eq]
    exact le_trans (mul_nonneg (Nat.cast_nonneg r) (hM_psd x)) (hdom2 x)
  have hsq : (dot c x) ^ 2 ≤ dot c x := by
    have h1 := hKW x
    have h2 := hdom2 x
    linarith
  exact ⟨hnn, by nlinarith⟩

/-- **Root Theorem 12 (`aug_pool_unit_completion` — Theorem M7.2 orthonormal causal completion)**:
Given `v : Fin (L + K) → ℝ` with `normSq v ≤ 1`, `v` supported on `{j | j < L + t}` (so
`v (L + t) = 0`), and `v ⊥ u_s` for all past `u_s` supported on `{j | j < L + t}`, setting
`u_t := v + sqrt(1 - normSq v) • e_{L + t}` produces an exact unit vector orthogonal to all
`u_s`, matching `v` identically on all physical coordinates `j < L`, and supported on
`{j | j ≤ L + t}`. -/
theorem aug_pool_unit_completion {L K t : ℕ} (ht : t < K)
    (v : Fin (L + K) → ℝ) (hv_norm : normSq v ≤ 1)
    (hv_supp : ∀ j : Fin (L + K), L + t ≤ j.val → v j = 0)
    (uPast : Fin t → (Fin (L + K) → ℝ))
    (hu_orth : ∀ s : Fin t, dot v (uPast s) = 0)
    (hu_supp : ∀ (s : Fin t) (j : Fin (L + K)), L + t ≤ j.val → uPast s j = 0) :
    let idx : Fin (L + K) := ⟨L + t, by omega⟩
    let uNew : Fin (L + K) → ℝ := fun j => v j + if j = idx then Real.sqrt (1 - normSq v) else 0
    normSq uNew = 1 ∧
    (∀ s : Fin t, dot uNew (uPast s) = 0) ∧
    (∀ j : Fin (L + K), j.val < L → uNew j = v j) ∧
    (∀ j : Fin (L + K), L + t < j.val → uNew j = 0) := by
  intro idx uNew
  have hv_idx : v idx = 0 := hv_supp idx le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold normSq dot
    have h1m : 0 ≤ 1 - normSq v := by linarith
    have hexp : ∀ j : Fin (L + K), uNew j * uNew j =
        v j * v j + if j = idx then (1 - normSq v) else 0 := fun j => by
      dsimp [uNew]
      by_cases hji : j = idx
      · subst hji
        simp [hv_idx, Real.mul_self_sqrt h1m]
      · simp [hji]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [normSq, dot]
  · intro s
    unfold dot
    have hexp : ∀ j : Fin (L + K), uNew j * uPast s j = v j * uPast s j := fun j => by
      dsimp [uNew]
      by_cases hji : j = idx
      · subst hji
        simp [hu_supp s idx le_rfl]
      · simp [hji]
    simp_rw [hexp]
    exact hu_orth s
  · intro j hj
    dsimp [uNew]
    have hne : j ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
    simp [hne]
  · intro j hj
    dsimp [uNew]
    have hne : j ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
    simp [hne, hv_supp j (le_of_lt hj)]

/-! ## Section 4: M7 — Carleman `κ > 1` Super-Polylogarithmic Kernels (Thms M7.4–M7.5) -/

/-- **Root Theorem 13 (`carleman_kappa_kernels` — Theorem M7.4)**:
For EVERY `κ > 1`:
1. `(ln 16)^κ - ln 8 > 0`;
2. `∀ h ∈ (0, 1/16], exp(-(ln(1/h))^κ) < h`;
3. `∀ η ∈ (0, 1), K ≥ 2`: `(1/(8 exp(-(ln 16)^κ))) * exp(-(ln(8K))^κ) ≤ η → (1/8) exp((ln(1/η))^(1/κ)) < K`. -/
theorem carleman_kappa_kernels {κ : ℝ} (hκ : 1 < κ) :
    (0 < (Real.log 16) ^ κ - Real.log 8) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 / 16 → Real.exp (-((Real.log (1 / h)) ^ κ)) < h) ∧
    (∀ η K : ℝ, 0 < η → η < 1 → 2 ≤ K →
      (1 / (8 * Real.exp (-((Real.log 16) ^ κ)))) * Real.exp (-((Real.log (8 * K)) ^ κ)) ≤ η →
      (1 / 8 : ℝ) * Real.exp ((Real.log (1 / η)) ^ (1 / κ)) < K) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow]; ring
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]; ring
  have hlog16_gt1 : 1 < Real.log 16 := by
    have hneg : (1 / 2 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hpos4 : Real.exp (1 / 4 : ℝ) < 2 := by
      rw [Real.exp_neg] at hneg
      have hepos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      have hm := mul_lt_mul_of_pos_right hneg hepos
      rw [inv_mul_cancel₀ hepos.ne'] at hm; linarith
    have hexp1 : Real.exp 1 < 16 := by
      have h4 : Real.exp 1 = (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) :=
            pow_lt_pow_left₀ hpos4 (Real.exp_pos _).le (by norm_num)
        _ = 16 := by norm_num
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at hlt
  have hshift : 0 < (Real.log 16) ^ κ - Real.log 8 := by
    have hpow : Real.log 16 < (Real.log 16) ^ κ := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hlog16_gt1 hκ
    linarith [hlog16, hlog8]
  refine ⟨hshift, ?_, ?_⟩
  · intro h hh0 hh16
    have h1h : 16 ≤ 1 / h := (le_div_iff₀ hh0).mpr (by linarith)
    have hlog_gt1 : 1 < Real.log (1 / h) :=
      lt_of_lt_of_le hlog16_gt1 (Real.log_le_log (by norm_num) h1h)
    have hpow : Real.log (1 / h) < (Real.log (1 / h)) ^ κ := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hlog_gt1 hκ
    have hneg : -((Real.log (1 / h)) ^ κ) < Real.log h := by
      have hinv : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
      linarith
    calc Real.exp (-((Real.log (1 / h)) ^ κ)) < Real.exp (Real.log h) :=
          Real.exp_lt_exp.mpr hneg
      _ = h := Real.exp_log hh0
  · intro η K hη0 hη1 hK2 hle
    have h8K_ge16 : (16 : ℝ) ≤ 8 * K := by linarith
    have hlog8K_pos : 0 < Real.log (8 * K) :=
      lt_trans zero_lt_one (lt_of_lt_of_le hlog16_gt1 (Real.log_le_log (by norm_num) h8K_ge16))
    have hlog1η_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
    have hlog_ineq :
        Real.log ((1 / (8 * Real.exp (-((Real.log 16) ^ κ)))) *
          Real.exp (-((Real.log (8 * K)) ^ κ))) ≤ Real.log η :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog_ineq
    have hκ_pos : 0 < κ := by linarith
    have hpow_lt : Real.log (1 / η) < (Real.log (8 * K)) ^ κ := by
      rw [one_div, Real.log_inv]; linarith
    have hroot_lt : (Real.log (1 / η)) ^ (1 / κ) < Real.log (8 * K) := by
      have hr := Real.rpow_lt_rpow hlog1η_pos.le hpow_lt (div_pos one_pos hκ_pos)
      rw [← Real.rpow_mul hlog8K_pos.le, mul_one_div_cancel hκ_pos.ne', Real.rpow_one] at hr
      exact hr
    have hexp_lt : Real.exp ((Real.log (1 / η)) ^ (1 / κ)) < 8 * K := by
      calc Real.exp ((Real.log (1 / η)) ^ (1 / κ)) < Real.exp (Real.log (8 * K)) :=
            Real.exp_lt_exp.mpr hroot_lt
        _ = 8 * K := Real.exp_log (by linarith)
    linarith

/-- **Root Theorem 14 (`carleman_uniform_two_cue_lower` — Theorem M7.5 uniform-prior core)**:
For the uniform-product-prior jointly `C^∞` 2-cue construction (`H₀ = 1/16`, `D = (ln(1/η))^(1/κ)`,
`ν = η * exp(D/2)`):
1. `η^2 ≤ η ≤ ν` for all `η ∈ (0, 1)`;
2. Exact constant `(3/8) * (ν/(4 √K)) * (1/(8 K (1/16))) * (1/2) = 3 η exp(D/2) / (32 K^(3/2))`;
3. Enforcing `3 η exp(D/2) / (32 K^(3/2)) ≤ η` forces `(3/32)^(2/3) * exp(D/3) ≤ K`. -/
theorem carleman_uniform_two_cue_lower {κ η K : ℝ}
    (hκ : 1 < κ) (hη0 : 0 < η) (hη1 : η < 1) (hK : 0 < K) :
    let D := (Real.log (1 / η)) ^ (1 / κ)
    let ν := η * Real.exp (D / 2)
    0 < 1 / κ ∧ 1 / κ < 1 ∧
    η ^ 2 ≤ η ∧ η < ν ∧
    ((3 / 8 : ℝ) * (ν / (4 * Real.sqrt K)) * (1 / (8 * K * (1 / 16))) * (1 / 2) =
      3 * η * Real.exp (D / 2) / (32 * K ^ (3 / 2 : ℝ))) ∧
    (3 * η * Real.exp (D / 2) / (32 * K ^ (3 / 2 : ℝ)) ≤ η →
      (3 / 32 : ℝ) ^ (2 / 3 : ℝ) * Real.exp (D / 3) ≤ K) := by
  intro D ν
  have hκ0 : 0 < κ := by linarith
  have h1κ_pos : 0 < 1 / κ := div_pos one_pos hκ0
  have h1κ_lt1 : 1 / κ < 1 := (div_lt_one hκ0).mpr hκ
  have hlog1η : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hlog1η _
  have hexp_gt1 : 1 < Real.exp (D / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hK32 : K * Real.sqrt K = K ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one K]
    rw [← Real.rpow_add hK]
    norm_num
  refine ⟨h1κ_pos, h1κ_lt1, by nlinarith, ?_, ?_, ?_⟩
  · dsimp [ν]
    nlinarith
  · dsimp [ν]
    rw [← hK32]
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    field_simp [hsK, hK.ne']
    ring
  · intro hle
    have hK32_pos : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
    have h1 : 3 * η * Real.exp (D / 2) ≤ η * (32 * K ^ (3 / 2 : ℝ)) :=
      (div_le_iff₀ (by positivity)).mp hle
    have h2 : (3 / 32 : ℝ) * Real.exp (D / 2) ≤ K ^ (3 / 2 : ℝ) := by
      have hmul : (3 / 32 : ℝ) * Real.exp (D / 2) * (32 * η) ≤ K ^ (3 / 2 : ℝ) * (32 * η) := by
        linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
      ← Real.rpow_mul hK.le] at hpow
    have hexp_arg : D / 2 * (2 / 3 : ℝ) = D / 3 := by ring
    have hK_arg : (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 := by norm_num
    rw [hexp_arg, hK_arg, Real.rpow_one] at hpow
    exact hpow

/-! ## Section 5: T11 — DPI Telescoping, `𝔽₂^d` Span-Coverage, & Two-Channel Depth Dynamics -/

/-- **Root Theorem 15 (`t11_five_term_telescoping` — Theorem T11.1(2))**:
Exact 5-term late-minus-early risk decomposition across `(B, B̃, P, G, R)`. -/
theorem t11_five_term_telescoping (B1 B2 Bt1 Bt2 P1 P2 G1 G2 R1 R2 : ℝ) :
    (R2 - R1) =
      (B2 - B1) + ((Bt2 - B2) - (Bt1 - B1)) + ((P2 - Bt2) - (P1 - Bt1)) +
        ((G2 - P2) - (G1 - P1)) + ((R2 - G2) - (R1 - G1)) := by
  ring

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- **Root Theorem 16 (`f2_span_unseen_flip` — Theorem T11.2(1a) exact `𝔽₂^d` span-coverage)**:
Over `𝔽₂ = ZMod 2`, for any training subspace `S : Submodule (ZMod 2) (Fin d → ZMod 2)` and
any test feature `φ : Fin d → ZMod 2`:
1. If `φ ∈ S`, any two parameters `θ₁, θ₂` agreeing on `S` yield identical test labels
   `dotProduct φ θ₁ = dotProduct φ θ₂` (exact `0` error!).
2. If `φ ∉ S`, there exists an annihilator vector `h` (`∀ s ∈ S, dotProduct s h = 0`) with
   `dotProduct φ h = 1`, so the involution `θ ↦ θ + h` preserves ALL training labels on `S`
   while strictly flipping the test label `dotProduct φ (θ + h) ≠ dotProduct φ θ` (exact
   minimax error `1/2`!). -/
theorem f2_span_unseen_flip {d : ℕ}
    (S : Submodule (ZMod 2) (Fin d → ZMod 2)) (φ : Fin d → ZMod 2) :
    (φ ∈ S → ∀ θ₁ θ₂ : Fin d → ZMod 2,
      (∀ s ∈ S, dotProduct s θ₁ = dotProduct s θ₂) →
      dotProduct φ θ₁ = dotProduct φ θ₂) ∧
    (φ ∉ S → ∃ h : Fin d → ZMod 2,
      (∀ s ∈ S, dotProduct s h = 0) ∧
      dotProduct φ h = 1 ∧
      (∀ θ : Fin d → ZMod 2, (θ + h) + h = θ) ∧
      (∀ (θ : Fin d → ZMod 2) (s : Fin d → ZMod 2), s ∈ S → dotProduct s (θ + h) = dotProduct s θ) ∧
      (∀ θ : Fin d → ZMod 2, dotProduct φ (θ + h) ≠ dotProduct φ θ)) := by
  refine ⟨fun hmem θ₁ θ₂ hEq => hEq φ hmem, fun hnotmem => ?_⟩
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Build a linear functional on the quotient `(Fin d → ZMod 2) ⧸ S` mapping `[φ] ↦ 1`
  let Q := (Fin d → ZMod 2) ⧸ S
  let qφ : Q := Submodule.Quotient.mk φ
  have hqφ_ne : qφ ≠ 0 := by
    intro h0
    exact hnotmem ((Submodule.Quotient.mk_eq_zero S).mp h0)
  -- Define functional on span {qφ} mapping `c • qφ ↦ c`, then extend to Q
  let L0 : Submodule.span (ZMod 2) ({qφ} : Set Q) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => if x.val = 0 then 0 else 1
      map_add' := fun x y => by
        have hx : x.val = 0 ∨ x.val = qφ := by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · left; rw [zero_smul] at hc; exact hc.symm
          · right; rw [one_smul] at hc; exact hc.symm
        have hy : y.val = 0 ∨ y.val = qφ := by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · left; rw [zero_smul] at hc; exact hc.symm
          · right; rw [one_smul] at hc; exact hc.symm
        change (if (x.val + y.val : Q) = 0 then (0 : ZMod 2) else 1) =
          (if x.val = 0 then 0 else 1) + (if y.val = 0 then 0 else 1)
        rcases hx with hx0 | hxq <;> rcases hy with hy0 | hyq
        · rw [hx0, hy0]; simp
        · rw [hx0, hyq]; simp [hqφ_ne]
        · rw [hxq, hy0]; simp [hqφ_ne]
        · have h2 : qφ + qφ = 0 := by
            have hchar : (2 : ZMod 2) = 0 := rfl
            calc qφ + qφ = (2 : ZMod 2) • qφ := by rw [two_smul]
              _ = 0 := by rw [hchar, zero_smul]
          rw [hxq, hyq, h2]
          simp only [↓reduceIte, hqφ_ne]
          rfl
      map_smul' := fun c x => by
        change (if (c • x.val : Q) = 0 then (0 : ZMod 2) else 1) =
          c * (if x.val = 0 then 0 else 1)
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, ↓reduceIte, zero_mul]
        · simp only [one_smul, one_mul] }
  obtain ⟨ψQ, hψQ⟩ := L0.exists_extend
  let ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψQ.comp S.mkQ
  let h : Fin d → ZMod 2 := fun i => ψ (Pi.single i 1)
  have hψ_eq : ∀ v : Fin d → ZMod 2, dotProduct v h = ψ v := by
    intro v
    have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hS0 : ∀ s ∈ S, dotProduct s h = 0 := fun s hs => by
    rw [hψ_eq s]
    dsimp [ψ]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs, map_zero]
  have hφ1 : dotProduct φ h = 1 := by
    rw [hψ_eq φ]
    dsimp [ψ]
    have hmem_span : qφ ∈ Submodule.span (ZMod 2) ({qφ} : Set Q) :=
      Submodule.subset_span (Set.mem_singleton qφ)
    have hval := LinearMap.congr_fun hψQ ⟨qφ, hmem_span⟩
    change ψQ qφ = if qφ = 0 then 0 else 1 at hval
    simp only [hqφ_ne, ↓reduceIte] at hval
    exact hval
  refine ⟨h, hS0, hφ1, ?_, ?_, ?_⟩
  · intro θ
    ext i
    have h2 : h i + h i = 0 := by
      have h20 : (2 : ZMod 2) = 0 := rfl
      calc h i + h i = (2 : ZMod 2) * h i := by ring
        _ = 0 := by rw [h20, zero_mul]
    simp [add_assoc, h2]
  · intro θ s hs
    rw [dotProduct_add, hS0 s hs, add_zero]
  · intro θ hEq
    rw [dotProduct_add, hφ1] at hEq
    exact one_ne_zero (add_left_cancel (a := dotProduct φ θ) (by rw [add_zero]; exact hEq))

/-- **Root Theorem 17 (`bernoulli_unseen_lower` — Theorem T11.2(2))**:
For `M ≥ 1` tasks and `n : ℕ` training draws, `max 0 (1 - n / M) ≤ (1 - 1 / M)^n`. -/
theorem bernoulli_unseen_lower (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    max 0 (1 - (n : ℝ) / M) ≤ (1 - 1 / M) ^ n := by
  have hbase : 0 ≤ 1 - 1 / M := by
    have : 1 / M ≤ 1 := (div_le_one (by linarith)).mpr hM
    linarith
  refine max_le (pow_nonneg hbase n) ?_
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]; push_cast
      have h1 : (1 - (k : ℝ) / M) * (1 - 1 / M) ≤ (1 - 1 / M) ^ k * (1 - 1 / M) :=
        mul_le_mul_of_nonneg_right ih hbase
      have h2 : 1 - ((k : ℝ) + 1) / M ≤ (1 - (k : ℝ) / M) * (1 - 1 / M) := by
        have hdiff : (1 - (k : ℝ) / M) * (1 - 1 / M) - (1 - ((k : ℝ) + 1) / M) = (k : ℝ) / M ^ 2 := by
          field_simp [(by linarith : M ≠ 0)]; ring
        have hnn : 0 ≤ (k : ℝ) / M ^ 2 := by positivity
        linarith
      linarith

/-- **Root Theorem 18 (`host_evidence_cos2_threshold` — Theorem T11.2(3))**:
Exact isotropic Gaussian evidence-read threshold `Δ_host > Δ_direct ↔ cos^2 θ > q(1+λ)/(m(q+λ))`. -/
theorem host_evidence_cos2_threshold {CM lam m q cos2 : ℝ}
    (hCM : 0 < CM) (hlam : 0 < lam) (hm : 0 < m) (hq : 0 < q) :
    CM * (q / m) * ((lam / q) / (1 + lam / q)) < CM * (lam / (1 + lam)) * cos2 ↔
      q * (1 + lam) / (m * (q + lam)) < cos2 := by
  have h1lam : 0 < 1 + lam := by linarith
  have hqlam : 0 < q + lam := by linarith
  have hlhs : CM * (q / m) * ((lam / q) / (1 + lam / q)) =
      (CM * (lam / (1 + lam))) * (q * (1 + lam) / (m * (q + lam))) := by
    have h1lq : 1 + lam / q ≠ 0 := by positivity
    field_simp [hCM.ne', hlam.ne', hm.ne', hq.ne', h1lam.ne', hqlam.ne', h1lq]
  rw [hlhs]
  exact mul_lt_mul_iff_right₀ (by positivity : 0 < CM * (lam / (1 + lam)))

/-- Two-channel prose-stream signal loading recurrence `g_p(0) = 0, g_p(ℓ+1) = a_p g_p(ℓ) + c a_s^ℓ`. -/
def proseGain (a_s a_p c : ℝ) : ℕ → ℝ
  | 0 => 0
  | ℓ + 1 => a_p * proseGain a_s a_p c ℓ + c * a_s ^ ℓ

/-- **Root Theorem 19 (`two_channel_prose_closed_form` — Theorem T11.3(1a))**:
Closed-form prose pulse `c * (a_s^ℓ - a_p^ℓ) / (a_s - a_p)` (`a_s ≠ a_p`) and equal-rate
limit `c * ℓ * a^(ℓ-1)`. -/
theorem two_channel_prose_closed_form (a_s a_p c : ℝ) :
    (a_s ≠ a_p → ∀ ℓ : ℕ, proseGain a_s a_p c ℓ = c * (a_s ^ ℓ - a_p ^ ℓ) / (a_s - a_p)) ∧
    (∀ ℓ : ℕ, proseGain a_s a_s c (ℓ + 1) = c * ((ℓ + 1 : ℕ) : ℝ) * a_s ^ ℓ) := by
  refine ⟨?_, ?_⟩
  · intro hne ℓ
    have hsub : a_s - a_p ≠ 0 := sub_ne_zero.mpr hne
    induction ℓ with
    | zero => simp [proseGain]
    | succ k ih => unfold proseGain; rw [ih]; field_simp [hsub]; ring
  · intro ℓ
    induction ℓ with
    | zero => simp [proseGain]
    | succ k ih => unfold proseGain; rw [ih]; push_cast; ring

/-- **Root Theorem 20 (`prose_snr_interior_peak_iff` — Theorem T11.3(1b), resolving `#35`)**:
1. Exact stationary prose variance invariance: when `V_bg = σ_p² / (1 - a_p²)` (`a_p² ≠ 1`),
   `a_p^(2ℓ) * V_bg + σ_p² * (1 - a_p^(2ℓ)) / (1 - a_p²) = V_bg` for all `ℓ : ℕ`.
2. Exact necessary & sufficient interior-peak condition (`SNR_prose(2) > SNR_prose(1)`):
   `a_p² * V_bg * ((a_s + a_p)² - a_p²) + σ_p² * (a_s² + 2 * a_s * a_p - 1) > c² * σ_s²`. -/
theorem prose_snr_interior_peak_iff {a_s a_p c S0 N0 σs2 σp2 Vbg : ℝ}
    (hc : c ≠ 0) (hS0 : 0 < S0)
    (hV1 : 0 < c ^ 2 * N0 + a_p ^ 2 * Vbg + σp2)
    (hV2 : 0 < c ^ 2 * (a_s + a_p) ^ 2 * N0 + σs2 * c ^ 2 + a_p ^ 4 * Vbg + σp2 * (1 + a_p ^ 2)) :
    (a_p ^ 2 ≠ 1 → ∀ ℓ : ℕ,
      a_p ^ (2 * ℓ) * (σp2 / (1 - a_p ^ 2)) + σp2 * (1 - a_p ^ (2 * ℓ)) / (1 - a_p ^ 2) =
        σp2 / (1 - a_p ^ 2)) ∧
    (S0 * (proseGain a_s a_p c 1) ^ 2 / (c ^ 2 * N0 + a_p ^ 2 * Vbg + σp2) <
      S0 * (proseGain a_s a_p c 2) ^ 2 /
        (c ^ 2 * (a_s + a_p) ^ 2 * N0 + σs2 * c ^ 2 + a_p ^ 4 * Vbg + σp2 * (1 + a_p ^ 2)) ↔
      c ^ 2 * σs2 <
        a_p ^ 2 * Vbg * ((a_s + a_p) ^ 2 - a_p ^ 2) + σp2 * (a_s ^ 2 + 2 * a_s * a_p - 1)) := by
  refine ⟨?_, ?_⟩
  · intro hap1 ℓ
    have hden : 1 - a_p ^ 2 ≠ 0 := sub_ne_zero.mpr hap1.symm
    field_simp [hden]
    ring
  · have hg1 : proseGain a_s a_p c 1 = c := by simp [proseGain]
    have hg2 : proseGain a_s a_p c 2 = c * (a_s + a_p) := by simp [proseGain]; ring
    rw [hg1, hg2, div_lt_div_iff₀ hV1 hV2]
    have hfac : 0 < S0 * c ^ 2 := mul_pos hS0 (sq_pos_of_ne_zero hc)
    have hdiff :
        S0 * (c * (a_s + a_p)) ^ 2 * (c ^ 2 * N0 + a_p ^ 2 * Vbg + σp2) -
          S0 * c ^ 2 *
            (c ^ 2 * (a_s + a_p) ^ 2 * N0 + σs2 * c ^ 2 + a_p ^ 4 * Vbg + σp2 * (1 + a_p ^ 2)) =
        (S0 * c ^ 2) *
          (a_p ^ 2 * Vbg * ((a_s + a_p) ^ 2 - a_p ^ 2) +
            σp2 * (a_s ^ 2 + 2 * a_s * a_p - 1) - c ^ 2 * σs2) := by ring
    constructor <;> intro h
    · have hpos : 0 < (S0 * c ^ 2) *
          (a_p ^ 2 * Vbg * ((a_s + a_p) ^ 2 - a_p ^ 2) +
            σp2 * (a_s ^ 2 + 2 * a_s * a_p - 1) - c ^ 2 * σs2) := by linarith
      have hpos2 := pos_of_mul_pos_right hpos hfac.le
      linarith
    · have hpos : 0 < (S0 * c ^ 2) *
          (a_p ^ 2 * Vbg * ((a_s + a_p) ^ 2 - a_p ^ 2) +
            σp2 * (a_s ^ 2 + 2 * a_s * a_p - 1) - c ^ 2 * σs2) :=
        mul_pos hfac (by linarith)
      linarith

/-- **Root Theorem 21 (`schur_complement_snr_gain` & `markov_pure_prop_zero_gain` — Thm T11.3(2))**:
Exact Schur-complement multi-tap BLUE SNR gain `≥ 0` and exact Markov pure-propagation
zero-gain identity for deeper noiseless taps. -/
theorem schur_complement_snr_gain {k : ℕ}
    (A : Fin k → Fin k → ℝ) (hSymm : ∀ i j, A i j = A j i)
    (b g1 u v : Fin k → ℝ) (d g2 : ℝ)
    (hu : ∀ i : Fin k, ∑ j : Fin k, A i j * u j = g1 i)
    (hv : ∀ i : Fin k, ∑ j : Fin k, A i j * v j = b i)
    (hs : 0 < d - ∑ i : Fin k, b i * v i) :
    let s := d - ∑ i : Fin k, b i * v i
    let α := (g2 - ∑ i : Fin k, b i * u i) / s
    let w1 : Fin k → ℝ := fun i => u i - α * v i
    let w2 : ℝ := α
    (∀ i : Fin k, (∑ j : Fin k, A i j * w1 j) + b i * w2 = g1 i) ∧
    ((∑ i : Fin k, b i * w1 i) + d * w2 = g2) ∧
    ((∑ i : Fin k, g1 i * w1 i) + g2 * w2 - (∑ i : Fin k, g1 i * u i) =
      (g2 - ∑ i : Fin k, b i * u i) ^ 2 / s) ∧
    (0 ≤ (g2 - ∑ i : Fin k, b i * u i) ^ 2 / s) := by
  intro s α w1 w2
  have hrec : ∑ i : Fin k, g1 i * v i = ∑ i : Fin k, b i * u i := by
    calc ∑ i : Fin k, g1 i * v i
        = ∑ i : Fin k, (∑ j : Fin k, A i j * u j) * v i :=
            Finset.sum_congr rfl fun i _ => by rw [hu i]
      _ = ∑ i : Fin k, ∑ j : Fin k, A i j * u j * v i := by simp_rw [Finset.sum_mul]
      _ = ∑ j : Fin k, ∑ i : Fin k, A i j * u j * v i := Finset.sum_comm
      _ = ∑ j : Fin k, (∑ i : Fin k, A j i * v i) * u j :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by rw [hSymm i j]; ring
      _ = ∑ j : Fin k, b j * u j := Finset.sum_congr rfl fun j _ => by rw [hv j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [w1, w2]
    have hsplit : ∑ j : Fin k, A i j * (u j - α * v j) =
        (∑ j : Fin k, A i j * u j) - α * (∑ j : Fin k, A i j * v j) := by
      have hterm : ∀ j : Fin k, A i j * (u j - α * v j) = A i j * u j - α * (A i j * v j) :=
        fun j => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hu i, hv i]; ring
  · dsimp [w1, w2]
    have hsplit : ∑ i : Fin k, b i * (u i - α * v i) =
        (∑ i : Fin k, b i * u i) - α * (∑ i : Fin k, b i * v i) := by
      have hterm : ∀ i : Fin k, b i * (u i - α * v i) = b i * u i - α * (b i * v i) :=
        fun i => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hαs : α * s = g2 - ∑ i : Fin k, b i * u i := div_mul_cancel₀ _ hs.ne'
    dsimp [s] at hαs; linarith
  · dsimp [w1, w2]
    have hsplit : ∑ i : Fin k, g1 i * (u i - α * v i) =
        (∑ i : Fin k, g1 i * u i) - α * (∑ i : Fin k, g1 i * v i) := by
      have hterm : ∀ i : Fin k, g1 i * (u i - α * v i) = g1 i * u i - α * (g1 i * v i) :=
        fun i => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hrec]
    dsimp [α]; field_simp [hs.ne']; ring
  · positivity

theorem markov_pure_prop_zero_gain {k : ℕ} (b : Fin k → ℝ) (i0 : Fin k) (c0 g2 s : ℝ)
    (hmarkov : g2 = c0 * b i0) :
    let u : Fin k → ℝ := fun i => if i = i0 then c0 else 0
    (g2 - ∑ i : Fin k, b i * u i) ^ 2 / s = 0 := by
  intro u
  have hsum : ∑ i : Fin k, b i * u i = c0 * b i0 := by
    rw [Finset.sum_eq_single i0]
    · simp [u, mul_comm]
    · intro i _ hi; simp [u, hi]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i0))
  rw [hsum, hmarkov, sub_self, zero_pow (by norm_num), zero_div]

/-! ## Section 6: Standard Kernel Axiom Audit -/

#print axioms rolle_zeros_card_le
#print axioms exp_sum_zeros_bound
#print axioms exp_poly1_zeros_bound
#print axioms weighted_rolle_step
#print axioms weighted_rolle_iter
#print axioms boundary_exp_poly1_annihilated
#print axioms deep_relu_binary_mod_exact
#print axioms deep_relu_binary_mod_bounded
#print axioms bss_cs_shift_ineq
#print axioms bss_tight_step_count_bound
#print axioms aug_pool_gram_psd
#print axioms aug_pool_unit_completion
#print axioms carleman_kappa_kernels
#print axioms carleman_uniform_two_cue_lower
#print axioms t11_five_term_telescoping
#print axioms f2_span_unseen_flip
#print axioms bernoulli_unseen_lower
#print axioms host_evidence_cos2_threshold
#print axioms two_channel_prose_closed_form
#print axioms prose_snr_interior_peak_iff
#print axioms schur_complement_snr_gain
#print axioms markov_pure_prop_zero_gain

end Stage8Math.M6M7HostFrontier
