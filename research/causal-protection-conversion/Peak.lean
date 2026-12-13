import ActiveCut
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Finset J} {z : J → K} {p r : ℕ}

theorem cheap_sign (x : K) (s : Bool) : 1-|x|≤loss x s := by
  cases s <;> simp [loss,signBit] <;> linarith [le_abs_self x,neg_le_abs x]

theorem costly_sign (x : K) : ∃ s, loss x s=1+|x| := by
  by_cases p : 0≤x
  · exact ⟨false,by simp [loss,signBit,abs_of_nonneg p]⟩
  exact ⟨true,by simp [loss,signBit,abs_of_nonpos (le_of_not_ge p),sub_eq_add_neg]⟩

theorem coordinate_bill (h : Cut A z p r) (j : J) (m : j∈A) :
    (A.card:K)+2*|z j|≤r+mass z A := by
  obtain ⟨s,b⟩ := costly_sign (z j)
  obtain ⟨w,c,u⟩ := h.alternatives j m s
  have sub : (∑ i∈A,loss (z i) (w i))≤cost z w := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    have a := h.inside i
    exact le_trans (sub_nonneg.mpr (abs_le.mpr a)) (cheap_sign _ _)
  have lo : (∑ i∈A, ((1-|z i|)+(if i=j then 2*|z j| else 0)))≤
      ∑ i∈A,loss (z i) (w i) := by
    apply sum_le_sum
    intro i _
    by_cases e : i=j
    · subst i
      rw [ite_eq_left rfl,c,b]
      linarith
    rw [ite_eq_right e,add_zero]
    exact cheap_sign _ _
  have v := lo.trans (sub.trans u)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq',ite_eq_left m] at v
  unfold mass
  linarith

omit [Fintype J] [DecidableEq J] in
theorem mass_at_most {a : K} (peak : ∀ j∈A, |z j|≤a) :
    mass z A≤A.card*a := by
  have b := sum_le_sum peak
  simpa [mass] using b

theorem peak_structure (h : Cut A z p r) (extra : r<A.card) :
    ∃ j∈A, 0 < |z j| ∧ |z j|≤1 ∧
      (A.card:K)+2*|z j|≤r+p ∧
      (A.card:K)+2*|z j|≤r+(A.card:K)*|z j| := by
  obtain ⟨j,m,peak⟩ := exists_max_image A (fun i => |z i|) (card_pos.mp (by omega))
  have hi := mass_at_most peak
  have lo := coordinate_bill h _ m
  have positive : 0 < |z j| := by
    by_contra! no
    have n : (r:K)<A.card := Nat.cast_lt.mpr extra
    have z0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=K) A.card) no
    linarith [abs_nonneg (z j)]
  exact ⟨j,m,positive,abs_le.mpr (h.inside _),lo.trans (add_le_add (le_refl _) h.budget),
    lo.trans (add_le_add (le_refl _) hi)⟩

#print axioms cheap_sign
#print axioms costly_sign
#print axioms coordinate_bill
#print axioms mass_at_most
#print axioms peak_structure
end Reveal
