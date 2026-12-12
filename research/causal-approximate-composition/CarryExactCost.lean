import CarryIntegers

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M]
variable {b n : ℕ} [NeZero n] {c e : ℝ}

def weightedCost (b : ℕ) (c : ℝ) (A : Pair I) :=
  c*tv A + leftCost b A + rightCost b A

def IntegerBudget (n b : ℕ) (c e : ℝ) (m : ℕ) :=
  ∃ T U V : ℕ, c*T+U+V ≤ n*e ∧ Reaches n b T U V m

theorem integer_budget (a : 1 ≤ b) (p : 0 ≤ c) :
    let q := uniform n
    Feasible q fare 0 (fun s => weightedCost b c (⟨s,q⟩ : Pair _) ≤ e) M ↔
    IntegerBudget n b c e (Fintype.card M) := by
  intro q
  have z := n_real n
  constructor
  · rintro ⟨F,G,t,h⟩
    let s := outputLaw q F G
    let A := (⟨s,q⟩ : Pair (Fin n))
    have u := tv_nonneg A
    have v : 0 ≤ leftCost b A :=
      mul_nonneg (Nat.cast_nonneg _) (deficit_nonneg _ _)
    have w : 0 ≤ rightCost b A :=
      mul_nonneg (Nat.cast_nonneg _) (deficit_nonneg _ _)
    have r : TestsMet (priceTests b (tv A) (leftCost b A) (rightCost b A)) q s :=
      (price_met a _ _).mpr ⟨le_rfl,le_rfl,le_rfl⟩
    refine ⟨_,_,_,?_,(price_width a u v w).mp ⟨F,G,t,r⟩⟩
    change weightedCost b c A ≤ e at h
    unfold weightedCost at h
    have j := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg z.le u)) p
    linarith [Nat.floor_le (mul_nonneg z.le v),Nat.floor_le (mul_nonneg z.le w),
      mul_le_mul_of_nonneg_left h z.le]
  · rintro ⟨T,U,V,r,h⟩
    have f (i : ℕ) : ⌊n*((i:ℝ)/n)⌋₊ = i := by
      rw [mul_div_cancel₀ _ z.ne',Nat.floor_natCast]
    have y (i : ℕ) : (0:ℝ) ≤ i/(n:ℝ) := by positivity
    obtain ⟨F,G,t,k⟩ := (price_width (n := n) (M := M) a (y T) (y U) (y V)).mpr
      (by rw [f,f,f];exact h)
    refine ⟨F,G,t,?_⟩
    obtain ⟨j,l,u⟩ := (price_met a _ _).mp k
    have v : c*((T:ℝ)/n)+U/n+V/n ≤ e := by
      rw [← mul_div_assoc,← add_div,← add_div,div_le_iff₀ z]
      linarith
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left j p) l) u).trans v

theorem standard_cost (A : Pair I) :
    weightedCost 2 0 A = 3*(fixed A standard-1/3) := by
  rw [weightedCost,leftCost,rightCost,deficit_price,twice]
  norm_num
  rw [reverse_price _ (by norm_num)]
  norm_num
  ring

theorem switch_cost (A : Pair I) :
    weightedCost 3 1 A = 5*(afterMark A-2/5) := by
  have e : leftCost 3 A+rightCost 3 A = spill A := by
    rw [leftCost,rightCost,deficit,deficit,tail,tail,mul_sum,mul_sum,← sum_add_distrib,spill]
    apply sum_congr rfl
    intro i _
    rw [← pp_mul (Nat.cast_nonneg _),← pp_mul (Nat.cast_nonneg _)]
    simp only [flipPair]
    congr 2 <;> norm_num <;> ring
  unfold weightedCost
  linarith [switched_price A]

theorem integer_standard (e : ℝ) :
    let q := uniform n
    Feasible q fare 0 (fun s => fixed (⟨s,q⟩ : Pair _) standard ≤ 1/3+e) M ↔
      IntegerBudget n 2 0 (3*e) (Fintype.card M) := by
  intro q
  have h (s : Law (Fin n)) :
      fixed (⟨s,q⟩ : Pair _) standard ≤ 1/3+e ↔ weightedCost 2 0 (⟨s,q⟩ : Pair _) ≤ 3*e := by
    rw [standard_cost]
    constructor <;> intro z <;> linarith
  simpa only [Feasible,h] using
    integer_budget (n := n) (M := M) (b := 2) (e := 3*e) (by decide) (le_refl (0:ℝ))

theorem integer_switch (e : ℝ) :
    let q := uniform n
    Feasible q fare 0 (fun s => afterMark (⟨s,q⟩ : Pair _) ≤ 2/5+e) M ↔
      IntegerBudget n 3 1 (5*e) (Fintype.card M) := by
  intro q
  have h (s : Law (Fin n)) :
      afterMark (⟨s,q⟩ : Pair _) ≤ 2/5+e ↔ weightedCost 3 1 (⟨s,q⟩ : Pair _) ≤ 5*e := by
    rw [switch_cost]
    constructor <;> intro z <;> linarith
  simpa only [Feasible,h] using
    integer_budget (n := n) (M := M) (b := 3) (e := 5*e) (by decide) (zero_le_one (α := ℝ))

end Carry

#print axioms Carry.integer_budget
#print axioms Carry.standard_cost
#print axioms Carry.switch_cost
#print axioms Carry.integer_standard
#print axioms Carry.integer_switch
