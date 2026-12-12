import CarryPairCost

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ} [NeZero n]

/-- Uniform mass, reciprocal odds and separate allowance. -/
def atomSize (n : ℕ) : ℝ := (n:ℝ)⁻¹

theorem atomSize_pos (n : ℕ) [NeZero n] : 0 < atomSize n := inv_pos.mpr (n_real n)

omit [NeZero n] in
theorem atom_small (h : 4 ≤ n) : atomSize n ≤ 1/4 := by
  have w : (4:ℝ) ≤ n := by exact_mod_cast h
  rw [atomSize,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) w

def offsetMass (n : ℕ) (mode : Bool) := if mode then -atomSize n else 1/2

def receipt (e : Bool × Fin n) (i : Fin n) :=
  (1-offsetMass n e.1) * atomSize n + if e.2 = i then offsetMass n e.1 else 0

theorem receipt_pos (e : Bool × Fin n) (i : Fin n) : 0 < receipt e i := by
  have p := atomSize_pos n
  have q := mul_pos p p
  rcases e with ⟨(_|_),j⟩ <;> simp only [receipt,offsetMass,ite_true,Bool.false_eq_true,
    ite_false] <;> split <;> linarith

theorem receipt_total (e : Bool × Fin n) : ∑ i, receipt e i = 1 := by
  have k : ∑ _ : Fin n, atomSize n = 1 := (uniform n).total
  rw [show (∑ i, receipt e i) =
      (∑ _ : Fin n, (1-offsetMass n e.1) * atomSize n) +
      (∑ i : Fin n, if e.2=i then offsetMass n e.1 else 0) from sum_add_distrib]
  rw [← mul_sum,k]
  simp

def hiddenLaw (e : Bool × Fin n) : Law (Fin n) :=
  ⟨receipt e,fun i => (receipt_pos e i).le,receipt_total e⟩

def commonPairs (p : Law (Fin n)) (e : Bool × Fin n) : Pair (Fin n) :=
  ⟨p,hiddenLaw e⟩

theorem common_shared (p : Law (Fin n)) (e : Bool × Fin n) : Shared (commonPairs p e) :=
  fun i _ => receipt_pos e i

theorem high_single (p : Law (Fin n)) :
    ∃ j, p.p j ≤ atomSize n := by
  have w : ∑ _ : Fin n, atomSize n = 1 := (uniform n).total
  by_contra! h
  obtain ⟨i,_⟩ := positive_member p
  have u := sum_lt_sum (s := univ) (fun j _ => (h j).le) ⟨i,mem_univ _,h i⟩
  exact u.ne (w.trans p.total.symm)

theorem small_single (p : Law (Fin n)) :
    ∃ j, atomSize n ≤ p.p j := by
  have w : ∑ _ : Fin n, atomSize n = 1 := (uniform n).total
  by_contra! h
  obtain ⟨i,_⟩ := positive_member p
  have u := sum_lt_sum (s := univ) (fun j _ => (h j).le) ⟨i,mem_univ _,h i⟩
  exact u.ne (p.total.trans w.symm)

theorem forced_ends (p : Law (Fin n)) :
    let x := atomSize n
    (∃ j, x*x ≤ deficit (commonPairs p (false,j)) (2*x)) ∧
    (∃ j, x*x ≤ deficit (flipPair (commonPairs p (true,j))) (2*x)) := by
  intro x
  obtain ⟨i,e⟩ := high_single p
  obtain ⟨j,f⟩ := small_single p
  have g : x ≤ p.p j := f
  have u := mul_le_mul_of_nonneg_left g (show 0 ≤ x from (atomSize_pos n).le)
  constructor
  · refine ⟨i,le_trans ?_ (single_le_sum (s := univ)
      (f := fun k => pp (2*x*receipt (false,i) k - 1*p.p k))
      (fun _ _ => pp_nonneg _) (mem_univ i))⟩
    apply le_trans _ (pp_large _)
    simp only [receipt,offsetMass,Bool.false_eq_true,ite_false,ite_true]
    unfold x
    linarith
  · refine ⟨j,le_trans ?_ (single_le_sum (s := univ)
      (f := fun k => pp (2*x*p.p k - 1*receipt (true,j) k))
      (fun _ _ => pp_nonneg _) (mem_univ j))⟩
    apply le_trans _ (pp_large _)
    simp only [receipt,offsetMass,ite_true]
    unfold x at *
    linarith

theorem equal_ends (h : 4 ≤ n) (j : Fin n) :
    let x := atomSize n
    let L := commonPairs (uniform n) (false,j)
    let H := commonPairs (uniform n) (true,j)
    deficit L (2*x) = x*x ∧ deficit (flipPair L) (2*x) = 0 ∧
    deficit H (2*x) = 0 ∧ deficit (flipPair H) (2*x) = x*x := by
  intro x L H
  have y : 0 < x := atomSize_pos n
  have a : x ≤ 1/4 := atom_small h
  have i := mul_pos y y
  have v := mul_pos i y
  have r := mul_le_mul_of_nonneg_left a y.le
  have t := mul_le_mul_of_nonneg_left a i.le
  have eq (k : Fin n) : (uniform n).p k = x := rfl
  have z : atomSize n = x := rfl
  simp only [L,H,deficit,tail,flipPair,commonPairs,hiddenLaw,receipt,eq,offsetMass,
    Bool.false_eq_true,ite_false,ite_true,z]
  refine ⟨?_,?_,?_,?_⟩
  · rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro k _ e
      rw [ite_eq_right (Ne.symm e),pp_zero _ (by linarith)])]
    rw [ite_eq_left rfl,pp_id _ (by linarith)]
    ring
  · apply sum_eq_zero
    intro k _
    apply pp_zero
    split <;> linarith
  · apply sum_eq_zero
    intro k _
    apply pp_zero
    split <;> linarith
  · rw [sum_eq_single_of_mem j (mem_univ _) (by
      intro k _ e
      rw [ite_eq_right (Ne.symm e),pp_zero _ (by linarith)])]
    rw [ite_eq_left rfl,pp_id _ (by linarith)]
    ring

end Carry

#print axioms Carry.atomSize_pos
#print axioms Carry.atom_small
#print axioms Carry.receipt_pos
#print axioms Carry.receipt_total
#print axioms Carry.common_shared
#print axioms Carry.high_single
#print axioms Carry.small_single
#print axioms Carry.forced_ends
#print axioms Carry.equal_ends
