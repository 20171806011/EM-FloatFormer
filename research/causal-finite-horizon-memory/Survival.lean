import Spend
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] {δ : ℝ} {p m : ℕ}
variable (C : Private M)

open Classical in
/-- Prefix w is newest-first, future inputs a are in chronological order.
    Failure is absorbing; only the private write kernel is sampled. -/
def testPath (p : ℕ) (δ : ℝ) : Word → Word → M → ℝ
  | [], w, i => if passes C p δ w i then 1 else 0
  | l::a, w, i => if passes C p δ w i then
      avg (C.step l i) (testPath p δ a (l::w)) else 0

def survival (p : ℕ) (δ : ℝ) (a : Word) := avg C.root (testPath C p δ a [])

def ray (H : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => Input.hi::(List.replicate H Input.idle ++ ray H n)

theorem ray_length (H n : ℕ) : (ray H n).length = n*(1+H) := by
  induction n with
  | zero => simp [ray]
  | succ n ih => simp only [ray,List.length_cons,List.length_append,List.length_replicate,ih]; ring

theorem compare_tail {F : Word → M → ℝ} {a : Word}
    (b : ∀ w i, passes C p δ w i → testPath C p δ a w i ≤ F w i) (j : ℕ) (w : Word) (i : M) :
    testPath C p δ (List.replicate j Input.idle ++ a) w i ≤ stretchPass C p δ F j w i := by
  induction j generalizing w i with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,stretchPass]
    split
    next h => exact b w i h
    next h =>
      cases a <;> rw [testPath,ite_eq_right h]
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,testPath,stretchPass]
    split
    · exact avg_mono _ (ih _)
    exact le_rfl

theorem ignore_start (p : ℕ) (δ : ℝ) (H n : ℕ) :
    survival C p δ (ray H n) ≤ commonPass C p δ H n := by
  have aux (n : ℕ) (w : Word) (i : M) (ok : passes C p δ w i) :
      testPath C p δ (ray H n) w i ≤ repeatPass C p δ H n w i := by
    induction n generalizing w i with
    | zero => rw [ray,testPath,ite_eq_left ok,repeatPass]
    | succ n ih =>
      rw [ray,testPath,ite_eq_left ok,repeatPass]
      exact avg_mono _ (compare_tail C ih _ _)
  have nn (n : ℕ) (w : Word) (i : M) : 0 ≤ repeatPass C p δ H n w i := by
    induction n generalizing w i with
    | zero => simp [repeatPass]
    | succ n ih =>
      have pos (j : ℕ) (w : Word) (i : M) :
          0 ≤ stretchPass C p δ (repeatPass C p δ H n) j w i := by
        induction j generalizing w i with
        | zero => rw [stretchPass]; split <;> first | exact le_rfl | exact ih _ _
        | succ j v =>
          rw [stretchPass]; split
          · exact avg_lower _ (v _)
          exact le_rfl
      rw [repeatPass]
      exact avg_lower _ (pos _ _)
  apply avg_mono
  intro i
  by_cases e : passes C p δ [] i
  · exact aux _ _ _ e
  cases n <;> rw [ray,testPath,ite_eq_right e] <;> exact nn _ _ _

/-- One fixed input ray defeats every controller with too few labels.
    The controller does not receive the date or horizon as an input. -/
theorem ray_obstruction (hp : 0 < p) (hd : 0 < δ) (hm : 0 < m)
    (small : loadRatio p δ (64*m) ≤ 1/256) :
    ∃ H : ℕ, 1+H ≤ 128*m ∧ deletion p δ m ≤ 1/2 ∧
      ∀ (M : Type) [Fintype M] (D : Private M), Fintype.card M ≤ m → ∀ n : ℕ,
        survival D p δ (ray H n) ≤ (1-(1-deletion p δ m^2)^m/16)^n := by
  obtain ⟨I,E,e,l,s,g,v⟩ := parameters hp hd hm small
  refine ⟨endTime I,s,e ▸ l,?_⟩
  intro N inst D card n
  have z := block_obstruction D I hp hd g card v n
  rw [survive,tailCost,e] at z
  exact (ignore_start D p δ _ _).trans z

end Marginal.Horizon
#print axioms Marginal.Horizon.ray_length
#print axioms Marginal.Horizon.compare_tail
#print axioms Marginal.Horizon.ignore_start
#print axioms Marginal.Horizon.ray_obstruction
