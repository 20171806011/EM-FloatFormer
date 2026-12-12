import Annuli
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-!
Two distinct spacer lengths end in the same state. Each resulting family
obeys its own short-distance implication. Their packets are never identified
across lengths. The second argument fixes one total length first.
-/
namespace PhaseCost.Geom
open Finset
variable {I J L : Type} {σ δ : ℝ} {P Q : ℂ}

theorem norm_diff_step (a b : ℂ) : ‖a‖ ≤ ‖b‖ + ‖a-b‖ := by
  linarith [norm_sub_norm_le a b]

theorem two_rotations {x y : ℂ} (small : δ ≤ σ)
    (slope : δ < ‖P-Q‖ * σ) (thin : ‖P-Q‖ * ‖y‖ ≤ σ)
    (gap : 2*σ < ‖y‖)
    (first : ‖x + P*y‖ ≤ δ)
    (second : ‖x + Q*y‖ ≤ 2*σ → ‖x + Q*y‖ ≤ δ) : False := by
  have id : ‖(x + P*y) - (x + Q*y)‖ = ‖P-Q‖ * ‖y‖ := by
    rw [← norm_mul, show (x + P*y) - (x + Q*y) = (P-Q)*y by ring]
  have close := norm_diff_step (x + Q*y) (x + P*y)
  rw [norm_sub_rev, id] at close
  have both := norm_sub_le_of_le first (second (by linarith))
  rw [id] at both
  have ub := mul_le_mul_of_nonneg_left gap.le (norm_nonneg (P-Q))
  linarith

/-- All cross choices are separated, even if the controller only has a
one-sided jump rule on each of the two individual families. -/
theorem separate_product (B : I → ℂ) (C : J → ℂ)
    (small : δ ≤ σ) (slope : δ < ‖P-Q‖ * σ)
    (sepB : ∀ i i', i ≠ i' → 2*σ < ‖B i - B i'‖)
    (sepC : ∀ j j', j ≠ j' → 2*σ < ‖C j - C j'‖)
    (thin : ∀ j j', ‖P-Q‖ * ‖C j - C j'‖ ≤ σ)
    (jump : ∀ R, R = P ∨ R = Q → ∀ i i' j j',
      ‖B i - B i' + R * (C j - C j')‖ ≤ 2*σ →
      ‖B i - B i' + R * (C j - C j')‖ ≤ δ)
    (u v : I × J) (ne : u ≠ v) :
    2*σ < ‖(B u.1 + P * C u.2) - (B v.1 + P * C v.2)‖ := by
  rcases u with ⟨i,j⟩
  rcases v with ⟨i',j'⟩
  change 2*σ < ‖B i + P*C j - (B i' + P*C j')‖
  rw [show B i + P*C j - (B i' + P*C j') =
        B i - B i' + P * (C j - C j') by ring]
  by_cases hj : j = j'
  · have hi : i ≠ i' := fun he => ne (Prod.ext he hj)
    simpa [hj] using sepB i i' hi
  apply lt_of_not_ge
  intro h
  exact two_rotations small slope (thin _ _) (sepC _ _ hj)
    (jump P (.inl rfl) _ _ _ _ h) (jump Q (.inr rfl) _ _ _ _)

theorem packet_count [Fintype I] [Fintype J] [Fintype L]
    (val : I × J → ℂ) (classOf : I × J → L)
    (sep : ∀ i j, i ≠ j → 2*σ < ‖val i - val j‖)
    (diam : ∀ i j, classOf i = classOf j → ‖val i - val j‖ ≤ 2*σ) :
    Fintype.card I * Fintype.card J ≤ Fintype.card L := by
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective classOf
  intro i j eq
  exact Classical.byContradiction fun ne => (sep _ _ ne).not_ge (diam _ _ eq)

/-- A common middle ambiguity has a different displacement for different
initial lengths. -/
theorem rotated_gap {e u v : ℂ}
    (large : 2*σ < ‖e‖) (slope : δ < ‖u-v‖ * σ) :
    2*δ < ‖u*e-v*e‖ := by
  rw [← sub_mul, norm_mul]
  have h := mul_le_mul_of_nonneg_left large.le (norm_nonneg (u-v))
  linarith

/-- Representatives need only approximate their own packet, but the
injectivity argument uses pairwise diameter on each packet. -/
theorem edge_injection {W : Type} (F : Finset W) (V : Finset I) (v : I → ℂ)
    (left right : W → ℂ) (lab : W → I × I) (b : ℝ) (hs : δ ≤ 3*σ^3)
    (inside : ∀ a ∈ F, lab a ∈ V ×ˢ V)
    (rad : ∀ a ∈ F, ‖left a - right a‖ = b)
    (center : ∀ a ∈ F, ‖v (lab a).1 - left a‖ ≤ δ ∧ ‖v (lab a).2 - right a‖ ≤ δ)
    (diam : ∀ a ∈ F, ∀ c ∈ F, lab a = lab c →
      ‖left a - left c‖ ≤ δ ∧ ‖right a - right c‖ ≤ δ)
    (sep : ∀ a ∈ F, ∀ c ∈ F, a ≠ c →
      2*δ < ‖(left a - right a) - (left c - right c)‖) :
    F.card ≤ ∑ z ∈ V, (V.filter fun i => |‖v z - v i‖ - b| ≤ 6*σ^3).card := by
  classical
  let edge : I × I → Prop := fun a => |‖v a.1 - v a.2‖ - b| ≤ 6*σ^3
  let E := (V ×ˢ V).filter edge
  have card : E.card = ∑ z ∈ V, (V.filter fun i => |‖v z - v i‖ - b| ≤ 6*σ^3).card := by
    simp only [E, edge, card_filter, sum_product]
  rw [← card]
  apply card_le_card_of_injOn lab
  · intro a ha
    refine mem_filter.mpr ⟨inside _ ha, ?_⟩
    dsimp [edge]
    rw [← rad _ ha]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [show v (lab a).1 - v (lab a).2 - (left a - right a) =
       (v (lab a).1 - left a) - (v (lab a).2 - right a) by ring]
    exact (norm_sub_le_of_le (center a ha).1 (center a ha).2).trans (by linarith)
  · intro a ha c hc he
    by_contra ne
    have bad := sep a ha c hc ne
    rw [show left a - right a - (left c - right c) =
      (left a - left c) - (right a - right c) by ring] at bad
    have h := diam _ ha _ hc he
    linarith [norm_sub_le_of_le h.1 h.2]

/-- Annuli.lean is unchanged from Round 4 C. This wrapper checks the
actual complex distance and applies the new equal-total-time injection. -/
theorem bound_fiber {W : Type} (F : Finset W) (V : Finset I) (v : I → ℂ)
    (left right : W → ℂ) (lab : W → I × I) (b : ℝ)
    (hp : 0 < σ) (hs : σ ≤ 1/12) (hd : δ ≤ 3*σ^3) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (rangeV : ∀ i ∈ V, ∀ j ∈ V, ‖v j - v i‖ ≤ 1)
    (sepV : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 2*σ < ‖v j - v i‖)
    (inside : ∀ a ∈ F, lab a ∈ V ×ˢ V)
    (rad : ∀ a ∈ F, ‖left a - right a‖ = b)
    (center : ∀ a ∈ F, ‖v (lab a).1 - left a‖ ≤ δ ∧ ‖v (lab a).2 - right a‖ ≤ δ)
    (diam : ∀ a ∈ F, ∀ c ∈ F, lab a = lab c →
      ‖left a - left c‖ ≤ δ ∧ ‖right a - right c‖ ≤ δ)
    (sep : ∀ a ∈ F, ∀ c ∈ F, a ≠ c →
      2*δ < ‖(left a - right a) - (left c - right c)‖) :
    F.card^2 ≤ 15 * V.card^3 := by
  have le := edge_injection F V v left right lab b hd inside rad center diam sep
  apply (Nat.pow_le_pow_left le 2).trans
  refine RoundFour.Annuli.annulus_bound hp hs hb hb1 V (fun i => (v i).re)
    (fun i => (v i).im) (fun i j => ‖v j - v i‖) ?_
    (fun i hi j hj => ⟨norm_nonneg _, rangeV i hi j hj⟩) sepV
  intro i _ j _
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

def fiber (A C : Finset ℕ) (s : ℕ) := (A ×ˢ C).filter (fun z => z.1 + z.2 = s)

theorem first_distinct {A C : Finset ℕ} {s : ℕ} {a c : ℕ × ℕ}
    (ha : a ∈ fiber A C s) (hc : c ∈ fiber A C s) (ne : a ≠ c) : a.1 ≠ c.1 := by
  have x := (mem_filter.mp ha).2
  have y := (mem_filter.mp hc).2
  intro e
  exact ne (Prod.ext e (by omega))

theorem all_lengths (A C : Finset ℕ) {T M : ℕ} (hT : 0 < T)
    (fit : ∀ z ∈ A ×ˢ C, z.1 + z.2 < T)
    (each : ∀ s < T, (fiber A C s).card^2 ≤ 15*M^3) :
    (A.card * C.card)^2 ≤ T^2 * (15*M^3) := by
  have cover : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(A ×ˢ C) ↑(range T) :=
    fun z hz => mem_range.mpr (fit _ hz)
  obtain ⟨s, hs, most⟩ := exists_max_image (range T) (fun r => (fiber A C r).card)
    (nonempty_range_iff.mpr hT.ne')
  have size : A.card*C.card ≤ T*(fiber A C s).card := by
    rw [← card_product, card_eq_sum_card_fiberwise cover]
    simpa [fiber] using sum_le_card_nsmul (range T) (fun r => (fiber A C r).card)
      (fiber A C s).card most
  apply (Nat.pow_le_pow_left size 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (each s (mem_range.mp hs))

#print axioms norm_diff_step
#print axioms two_rotations
#print axioms separate_product
#print axioms packet_count
#print axioms rotated_gap
#print axioms edge_injection
#print axioms bound_fiber
#print axioms first_distinct
#print axioms all_lengths
end PhaseCost.Geom
