import CarryLevels
import CarryRates

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k g : ℕ} {a : ℕ → ℕ} {t : ℝ}

def Gap (n : ℕ) (t : ℝ) (g : ℕ) :=
  (n:ℝ)*t < g ∧ (g:ℝ) ≤ n*t+1

theorem gap_width (w : Walk n (WaitAt n 0 0 t 0) a 0 k) (v : 0 ≤ t)
    (s : Gap n t g) (m : ℕ) : k ≤ m ↔ n ≤ m*g := by
  have l (i : ℕ) (d : i ≤ k) : a i ≤ i*g := by
    induction i with
    | zero => simp [w.first]
    | succ i ih =>
      have e := (walk_last_skip w d zero_le_one zero_le_one le_rfl v).1
      have h : (a (i+1):ℝ) < ↑(a i + g + 1) := by push_cast;linarith [s.1]
      have z := Nat.cast_lt.mp h
      rw [Nat.succ_mul]
      have u := ih (by omega)
      omega
  have r (i : ℕ) (d : i < k) : i*g ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have q := walk_interior w d
      have e : a i + g ≤ a (i+1) := by
        by_contra! f
        have b : (a (i+1):ℝ)+1 ≤ (a i:ℝ)+g := by exact_mod_cast (Nat.succ_le_of_lt f)
        exact w.need i (by omega) ⟨fun u => (q.ne (by rw [u])).elim,by linarith [s.2],
          by simp,by linarith⟩
      rw [Nat.succ_mul]
      have u := ih (by omega)
      omega
  constructor
  · intro e
    exact (w.done.symm.le.trans (l k le_rfl)).trans (Nat.mul_le_mul_right _ e)
  · intro e
    by_contra! d
    exact (walk_interior w d).not_ge (Nat.cast_le.mpr (e.trans (r _ d)))

theorem tv_width {M : Type} [Fintype M] [NeZero n] (v : 0 ≤ t) (s : Gap n t g) :
    Feasible (uniform n) fare 0 (Near (uniform n) t) M ↔ n ≤ Fintype.card M*g := by
  obtain ⟨k,a,w⟩ := wait_walk n 0 0 t 0
  have z := clean_budget le_rfl zero_le_one zero_le_one v le_rfl
  have r := (walk_width (M := M) le_rfl le_rfl z w).trans (gap_width w v s _)
  have c (p : Law (Fin n)) : TestsMet (budgetTests 0 0 t 0) (uniform n) p ↔
      Near (uniform n) t p := by
    rw [met_budget _ _ _ _ _ _ le_rfl le_rfl]
    simp [Near,deficit_zero]
  simpa only [Feasible,c] using r

end Carry

#print axioms Carry.gap_width
#print axioms Carry.tv_width
