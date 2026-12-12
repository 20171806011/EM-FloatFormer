import CarryCredit

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {n : ℕ} {t : Plan J} {u v : ℝ}

theorem power_loss (j : ℕ) {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    1 - x^j ≤ (j:ℝ)*(1-x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have p : x^j ≤ 1 := pow_le_one₀ a b
    rw [pow_succ,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr b)]

theorem budget_loss (h : 0 < n) (t : Plan J) (a : 0 ≤ u) (b : 0 ≤ v) :
    (u+v)*(1-keep J n^depth t) ≤ (u+v)*depth t*(Fintype.card J - 1 : ℕ) / slots J n := by
  have d : 0 < (slots J n:ℝ) := Nat.cast_pos.mpr (slots_pos J h)
  refine (mul_le_mul_of_nonneg_left
    (power_loss (depth t) (keep_pos J h).le (keep_le J h)) (add_nonneg a b)).trans ?_
  have q : 1 - keep J n = ((Fintype.card J - 1 : ℕ):ℝ) / slots J n := by
    rw [keep,eq_div_iff d.ne',sub_mul,div_mul_cancel₀ _ d.ne',one_mul,slots,Nat.cast_add]
    ring
  rw [q]
  exact le_of_eq (by ring)

/-- Any common finite denominator at least the alphabet size gives
a concrete near-extremizer inside the original profile constraints. -/
theorem stage_approximation (h : 0 < n) (r : Ready t) (a : 0 ≤ u) (b : 0 < v) :
    ∃ T : Machine (Fin (slots J n)) J, Valid Certified t (template T) ∧
      Optimal T (copy T) ∧ OneOptimal T (refill T) ∧
      limit t u v - (u*pay T (refill T) - v*pay T (copy T))
        ≤ (u+v)*(1 - (keep J n)^depth t) := by
  obtain ⟨t',g⟩ := round_exists h r
  obtain ⟨k,y⟩ := round_prepared g
  let _ : NeZero (slots J n) := ⟨(slots_pos J h).ne'⟩
  obtain ⟨T,w,e,f,d⟩ := realized_sharp k (cells_tiled y) a b
  refine ⟨T,inside g (identity_certified k w),e,f,?_⟩
  rw [d]
  exact rounded_loss h g a b.le

theorem approach (r : Ready t) (a : 0 ≤ u) (b : 0 < v) {δ : ℝ} (e : 0 < δ) :
    ∃ (N : ℕ) (T : Machine (Fin N) J), Valid Certified t (template T) ∧
      Optimal T (copy T) ∧ OneOptimal T (refill T) ∧
      limit t u v - δ < u*pay T (refill T) - v*pay T (copy T) := by
  let c := (u+v)*depth t*(Fintype.card J - 1 : ℕ)
  have non : 0 ≤ c := mul_nonneg (mul_nonneg (add_nonneg a b.le) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  obtain ⟨n,f⟩ := exists_nat_gt (c/δ)
  have h : 0 < n := Nat.cast_pos.mp ((div_nonneg non e.le).trans_lt f)
  have d : 0 < (slots J n:ℝ) := Nat.cast_pos.mpr (slots_pos J h)
  have z : (n:ℝ) ≤ slots J n := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have p : c / slots J n < δ := (div_lt_iff₀ d).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ e).mp (f.trans_le z))
  obtain ⟨T,w,y,o,g⟩ := stage_approximation h r a b
  refine ⟨_,T,w,y,o,?_⟩
  have q := (g.trans (budget_loss h t a b.le)).trans_lt p
  linarith

/-- Equality of least uniform bounds over finite physical machines.
The original boxes may have arbitrary real probabilities. -/
theorem physical_complete (r : Ready t) (a : 0 ≤ u) (b : 0 < v) (c : ℝ) :
    (∀ (N : ℕ) (T : Machine (Fin N) J), Valid Certified t (template T) →
      ∀ π σ : Policy T, Optimal T π → OneOptimal T σ → u*pay T σ - v*pay T π ≤ c) ↔
      limit t u v ≤ c := by
  constructor
  · intro k
    by_contra! e
    obtain ⟨N,T,w,y,o,g⟩ := approach r a b (sub_pos.mpr e)
    linarith [k N T w _ _ y o]
  · intro k _ T w π σ y o
    exact (realized_bound r w π σ y.1 o.1 o.2.1 a b.le).trans k

end Carry

#print axioms Carry.power_loss
#print axioms Carry.budget_loss
#print axioms Carry.stage_approximation
#print axioms Carry.approach
#print axioms Carry.physical_complete
