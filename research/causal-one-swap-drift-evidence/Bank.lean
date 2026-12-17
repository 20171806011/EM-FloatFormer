import Risk
import Mathlib.Data.Finset.Max

noncomputable section
namespace Drift
open Finset

/-- Exactly two active labels are directed away from the background leaf. -/
theorem pair_side (A : Class → Bool) (h : Balanced A) :
    #{i : Site | A (some i) ≠ A none} = 2 := by
  let p := fun i : Site => A (some i) = A none
  have hp := h (A none)
  rw [card_filter,Fintype.sum_option] at hp
  have hp' : #{i : Site | p i} ≤ 1 := by
    rw [card_filter]
    simp [p] at hp ⊢
    omega
  have hh := h (!(A none))
  rw [card_filter,Fintype.sum_option] at hh
  have hn : #{i : Site | ¬p i} ≤ 2 := by
    rw [card_filter]
    simp [p,Bool.eq_not_iff] at hh ⊢
    exact hh
  have he := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ,Fintype.card_fin] at he
  change #{i : Site | ¬p i} = 2
  have arith (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 2) (hs : x+y = 3) : y = 2 := by omega
  exact arith _ _ hp' hn he

theorem second_fiducial (A : Class → Bool) (h : Balanced A) (z : Bool) :
    ∃ s : Site, ∀ i j : Class, A i = z → A j = z →
      (i = some s ↔ j = some s) → i = j := by
  have count := h z
  let C := (univ : Finset Class).filter fun i => A i = z
  by_cases existsSite : ∃ s : Site, A (some s) = z
  · obtain ⟨s,hs⟩ := existsSite
    refine ⟨s,?_⟩
    intro i j hi hj he
    by_cases his : i = some s
    · exact his.trans (he.mp his).symm
    have hjs : j ≠ some s := mt he.mpr his
    have hcard : #(C.erase (some s)) ≤ 1 := by
      rw [card_erase_of_mem (by simp [C,hs])]
      change C.card ≤ 2 at count
      omega
    apply card_le_one.mp hcard
    · exact mem_erase.mpr ⟨his,by simp [C,hi]⟩
    · exact mem_erase.mpr ⟨hjs,by simp [C,hj]⟩
  · refine ⟨0,?_⟩
    intro i j hi hj _
    cases i with
    | some s => exact (existsSite ⟨s,hi⟩).elim
    | none =>
      cases j with
      | some s => exact (existsSite ⟨s,hj⟩).elim
      | none => rfl

variable {O : Type} [Fintype O]

/-- If no exact pair exists then for every aligned first group at least
one background state goes to the same side as two task swaps. -/
theorem missing_pair_charge (g : O → Bool) (z : Bool) (bad : ∃ o, g o ≠ z) :
    (1 : ℝ) / Fintype.card O ≤ load (fun _ => 1 / Fintype.card O) g z := by
  obtain ⟨o,ho⟩ := bad
  unfold load
  let v := fun i : O => if g i = z then (0 : ℝ) else 1 / Fintype.card O
  have h : v o ≤ ∑ i, v i := by
    apply single_le_sum _ (mem_univ o)
    intro i _
    unfold v
    split <;> positivity
  exact (show 1 / (Fintype.card O : ℝ) ≤ v o by simp [v,ho]).trans h

theorem local_split (p : Law) (ν : O → ℝ) (hn : ∑ o, ν o = 1)
    (nn : ∀ o, 0 ≤ ν o) (g : O → Bool) (f : Site → Bool)
    (h1 : #{i | f i = true} ≤ 1)
    (h2 : ∀ j, f j = true → ∀ o, g o = false)
    (act : ∀ i z, branch p (some i) z = likely 1 (f i) z)
    (bg : ∀ z, branch p none z = ∑ o, ν o * likely 1 (g o) z) :
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Split p 1 a := by
  intro a _ ha
  apply physical_split p ν hn nn g f 1 a (by norm_num) act bg
  intro A hA hf
  have hh := pair_side A hA
  simp only [hf] at hh
  cases hc : A none with
  | false =>
    rw [hc] at hh
    simp at hh
    omega
  | true =>
    rw [hc] at hh
    have hj : ∃ j, f j = true := by
      by_contra! e
      simp [e,Site] at hh
    obtain ⟨j,hj⟩ := hj
    simpa [load,h2 j hj,hn] using ha

/-- Elementary extremal count. R is the relation of *missing* two-port
groups. Take a vertex of maximum degree; its neighborhood is independent. -/
theorem pair_bank_minimum {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (symm : ∀ i j, R i j → R j i)
    (free : ∀ i j k, R i j → R i k → R j k → False)
    (missing stored : ℕ)
    (count : ∑ i, #{j | R i j} = 2*missing)
    (cover : (Fintype.card V).choose 2 ≤ missing + stored) :
    (Fintype.card V).choose 2 - (Fintype.card V)^2 / 4 ≤ stored := by
  let N := fun x => univ.filter (R x)
  let deg := fun x => (N x).card
  obtain ⟨v,_,hv⟩ := exists_max_image univ deg univ_nonempty
  let A := N v
  have sm (x : V) (hx : x ∈ A) :
      deg x ≤ ∑ y ∈ Aᶜ, if R y x then 1 else 0 := by
    rw [← card_filter]
    apply card_le_card
    intro y hy
    have hxy := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_compl.mpr fun h =>
      free v x y (mem_filter.mp hx).2 (mem_filter.mp h).2 hxy, symm x y hxy⟩
  have hcross : ∑ x ∈ A, deg x ≤ ∑ y ∈ Aᶜ, deg y := by
    apply (sum_le_sum sm).trans
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    exact sum_le_sum_of_subset (subset_univ A) |>.trans (by rw [← card_filter])
  have hb : ∑ y ∈ Aᶜ, deg y ≤ (Fintype.card V - A.card)*A.card := by
    have hm := sum_le_card_nsmul (Aᶜ) deg (deg v) (fun y _ => hv y (mem_univ _))
    rw [card_compl,smul_eq_mul] at hm
    exact hm
  have hsum : ∑ x ∈ A, deg x + ∑ y ∈ Aᶜ, deg y = 2*missing :=
    (sum_add_sum_compl A deg).trans count
  have hc := card_le_univ A
  have hm : missing ≤ (Fintype.card V - A.card)*A.card := by omega
  have ht : missing ≤ (Fintype.card V)^2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have he : (Fintype.card V - A.card) + A.card = Fintype.card V :=
      Nat.sub_add_cancel hc
    conv_rhs => rw [← he]
    nlinarith [four_mul_le_sq_add (Fintype.card V - A.card) A.card]
  omega

end Drift
#print axioms Drift.pair_side
#print axioms Drift.second_fiducial
#print axioms Drift.missing_pair_charge
#print axioms Drift.local_split
#print axioms Drift.pair_bank_minimum
