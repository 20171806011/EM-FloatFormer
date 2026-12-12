import CarryMatch

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {n : ℕ} {t : Plan J}

def cells (n : ℕ) : Plan J → Prop
  | .stop => True
  | .take B t => Counts n B.left ∧ cells n t
  | .fork l r => cells n l ∧ cells n r

def IntegerRows : Plan J → Prop
  | .stop => True
  | .take B t => (∃ n : ℕ, n ≠ 0 ∧ Counts n B.left) ∧ IntegerRows t
  | .fork l r => IntegerRows l ∧ IntegerRows r

theorem cells_tiled [NeZero n] (h : cells n t) : tiled (Fin n) t := by
  induction t with
  | stop => trivial
  | take _ _ ih => exact ⟨make_grid h.1, ih h.2⟩
  | fork _ _ i j => exact ⟨i h.1,j h.2⟩

theorem enlarge (h : cells n t) (k : ℕ) [NeZero k] : cells (n*k) t := by
  induction t with
  | stop => trivial
  | take _ _ ih => exact ⟨stretch_palette h.1 k,ih h.2⟩
  | fork _ _ i j => exact ⟨i h.1,j h.2⟩

theorem common_size (g : IntegerRows t) : ∃ n : ℕ, n ≠ 0 ∧ cells n t := by
  induction t with
  | stop => exact ⟨1,one_ne_zero,trivial⟩
  | take B t ih =>
    obtain ⟨n,u,h⟩ := g.1
    obtain ⟨m,v,k⟩ := ih g.2
    let _ : NeZero n := ⟨u⟩
    let _ : NeZero m := ⟨v⟩
    exact ⟨n*m,mul_ne_zero u v,stretch_palette h m,mul_comm m n ▸ enlarge k n⟩
  | fork l r i j =>
    obtain ⟨n,u,h⟩ := i g.1
    obtain ⟨m,v,k⟩ := j g.2
    let _ : NeZero n := ⟨u⟩
    let _ : NeZero m := ⟨v⟩
    exact ⟨n*m,mul_ne_zero u v,enlarge h m,mul_comm m n ▸ enlarge k n⟩

theorem rational_attainment (r : Ready t) (g : IntegerRows t)
    {u v : ℝ} (a : 0 ≤ u) (b : 0 < v) :
    ∃ (n : ℕ) (T : Machine (Fin n) J), Valid Eq t (template T) ∧ Optimal T (copy T) ∧
      OneOptimal T (refill T) ∧ u*pay T (refill T) - v*pay T (copy T) = limit t u v := by
  obtain ⟨n,h,q⟩ := common_size g
  let _ : NeZero n := ⟨h⟩
  exact ⟨n,realized_sharp r (cells_tiled q) a b⟩

end Carry

#print axioms Carry.cells_tiled
#print axioms Carry.enlarge
#print axioms Carry.common_size
#print axioms Carry.rational_attainment
