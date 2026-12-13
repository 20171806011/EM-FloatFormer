import CarryCover

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {n : ℕ} {c : ℝ}

theorem concentrated (j : J) {q : ℝ} (a : 0 < q) (b : q < c) :
    ∃ p : Law J, q < c*p.p j ∧ ∀ i, 0 < p.p i := by
  let _ : Nonempty J := ⟨j⟩
  have m : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have z : 0 < c := a.trans b
  let w := (c-q)/(2*c)
  have d : 0 < w := div_pos (sub_pos.mpr b) (by positivity)
  have e : w < 1 := (div_lt_one (by positivity : (0:ℝ) < 2*c)).mpr (by linarith)
  have k : 0 < w/(Fintype.card J : ℝ) := div_pos d m
  let p : Law J := {
    p i := (if i = j then 1-w else 0) + w/Fintype.card J
    nn _ := by split <;> linarith
    total := by
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,
        mul_div_cancel₀ _ m.ne',sub_add_cancel] }
  refine ⟨p,?_,fun i => ?_⟩
  · have t : (2*c)*w = c-q := mul_div_cancel₀ _ (by positivity : (2:ℝ)*c ≠ 0)
    simp only [p,ite_true]
    nlinarith [mul_pos z k]
  · simp only [p]
    split <;> linarith

theorem slots_necessary {k : J → ℕ} (j : J) (a : n < k j) (b : ∀ i, 0 < k i) :
    slots J n < ∑ i, k i := by
  have w : ∑ i : J, (1 + if i = j then n else 0) ≤ ∑ i, k i := by
    apply sum_le_sum
    intro i _
    split
    · rename_i e
      subst i
      omega
    · have := b i
      omega
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,smul_eq_mul,
    mul_one] at w
  have m : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  unfold slots
  omega

/-- The uniform coordinatewise retention factor is best possible,
even if the support is known to be full. -/
theorem cover_optimal (j : J) (h : 0 < n) (b : keep J n < c) :
    ∃ p : Law J, (∀ i, 0 < p.p i) ∧
      ∀ r : Law J, Counts (slots J n) r → ∃ i, r.p i < c * p.p i := by
  obtain ⟨p,q,w⟩ := concentrated j (keep_pos J h) b
  have z : 0 < c := (keep_pos J h).trans b
  have den : 0 < (slots J n:ℝ) := Nat.cast_pos.mpr (slots_pos J h)
  refine ⟨p,w,?_⟩
  rintro r ⟨k,s,f⟩
  by_contra! a
  have y : n < k j := Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right den).mp
    ((q.trans_le (a j)).trans_eq (f j)))
  have g (i) : 0 < k i := by
    have u := ((mul_pos z (w i)).trans_le (a i)).trans_eq (f i)
    rw [lt_div_iff₀ den,zero_mul,Nat.cast_pos] at u
    exact u
  exact (slots_necessary j y g).ne s.symm

end Carry

#print axioms Carry.concentrated
#print axioms Carry.slots_necessary
#print axioms Carry.cover_optimal
