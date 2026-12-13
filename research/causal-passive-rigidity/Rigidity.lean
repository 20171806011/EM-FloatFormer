import Realize

namespace PassiveGrid.Rigidity
open Letter

variable {h n k : Nat} {r : Rat} {p : Forecast (2*h+1+1)}

theorem end_zero (n : Nat) : x (history n 0)=0 := by
  induction n with
  | zero => simp [history,x]
  | succ n ih => simp [history,x,ih]; grind

theorem end_one (n : Nat) : x (history n (2^n))=1 := by
  have c := (mesh n (2^n) (by omega)).2
  have d : 0<((2^n:Nat):Rat) :=
    Rat.natCast_pos.mpr (by have := Nat.lt_two_pow_self (n:=n); omega)
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right _ d; grind
  · apply Rat.le_of_mul_le_mul_right _ d; grind

theorem pin_zero (g : After p r n) (c : Causal p) (w : Fine h n k r)
    (a : Chain (2*h+1) (2^n) k) {u : Word} (l : u.length=n+1) (z : x u=0) :
    p.tag u = rank p n a 0 := by
  obtain ⟨j,jb,e⟩ := complete (rank_ordered g c w a) (p.cap u)
  by_cases b : j=0
  · subst j; exact e.symm
  have s := a.sep 0 j (by omega) (by omega)
  have m0 := mesh n (a.atI j) (a.bound _ (by omega))
  have h0 : x u*((2^n:Nat):Rat)=((0:Nat):Rat) := by simp [z]
  exact False.elim (far g w.gap l m0.1 (by omega) h0 m0.2 (by omega) e.symm)

theorem pin_one (g : After p r n) (c : Causal p) (w : Fine h n k r)
    (a : Chain (2*h+1) (2^n) k) {u : Word} (l : u.length=n+1) (z : x u=1) :
    p.tag u = rank p n a (2*h+1) := by
  obtain ⟨j,jb,e⟩ := complete (rank_ordered g c w a) (p.cap u)
  by_cases b : j=2*h+1
  · subst j; exact e.symm
  have s := a.sep j (2*h+1) (by omega) (by omega)
  rw [a.last] at s
  have m0 := mesh n (a.atI j) (a.bound _ (by omega))
  have h0 : x u*((2^n:Nat):Rat)=((2^n:Nat):Rat) := by simp [z]
  exact False.elim (far g w.gap m0.1 l (by omega) m0.2 h0 s e)

theorem force_LH (hh : 1≤h) (g : After p r n) (c : Causal p) (w : Fine h n k r)
    (a : Chain (2*h+1) (2^n) k) {u : Word} (l : u.length=n+1)
    {j : Nat} (b : j≤2*h+1) (e : p.tag u=rank p n a j) :
    p.tag (L::u)=rank p (n+1) (advance a) (j/2) ∧
    p.tag (H::u)=rank p (n+1) (advance a) (h+1+j/2) := by
  have l0 := (mesh n _ (a.bound j b)).1
  have l1 := c L u (history n (a.atI j)) (l.trans l0.symm) e
  have h1 := c H u (history n (a.atI j)) (l.trans l0.symm) e
  have a1 := pair_L (frame p g c w) a hh w.pos w.fit (j/2) (by omega)
  have a2 := pair_H (frame p g c w) a hh w.pos w.fit (j/2) (by omega)
  simp only [frame] at a1 a2
  rw [l1,h1,rank_L p a (j/2) (by omega),rank_H w.pos p a (j/2) (by omega)]
  by_cases d : 2*(j/2)=j
  · rw [d] at a2 ⊢
    exact ⟨rfl,a2⟩
  · have dd : 2*(j/2)+1=j := by omega
    rw [dd] at a1 ⊢
    exact ⟨a1,rfl⟩

/-- Every actual word at the parent time has a unique rank. Under the
next frame's naming every update, including resets, is determined. -/
theorem force_table (hh : 1≤h) (g : After p r n) (c : Causal p) (w : Fine h n k r)
    (a : Chain (2*h+1) (2^n) k) (u : Word) (l : u.length=n+1) :
    ∃ j, j≤2*h+1 ∧ p.tag u=rank p n a j ∧
    (∀ i, i≤2*h+1 → p.tag u=rank p n a i → i=j) ∧
    p.tag (A::u)=rank p (n+1) (advance a) 0 ∧
    p.tag (B::u)=rank p (n+1) (advance a) (2*h+1) ∧
    p.tag (L::u)=rank p (n+1) (advance a) (j/2) ∧
    p.tag (H::u)=rank p (n+1) (advance a) (h+1+j/2) := by
  have ma := rank_ordered g c w a
  obtain ⟨j,b,e⟩ := complete ma (p.cap u)
  refine ⟨j,by omega,e.symm,?_,?_,?_,force_LH hh g c w a l (by omega) e.symm⟩
  · intro i ib d
    by_cases t : i<j
    · exact False.elim (ma.2 i j t b (e.trans d).symm)
    by_cases v : j<i
    · exact False.elim (ma.2 j i v (by omega) (e.trans d))
    omega
  · exact pin_zero g.later c w.step (advance a) (by simp [l]) rfl
  · exact pin_one g.later c w.step (advance a) (by simp [l]) rfl

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.end_zero
#print axioms PassiveGrid.Rigidity.end_one
#print axioms PassiveGrid.Rigidity.pin_zero
#print axioms PassiveGrid.Rigidity.pin_one
#print axioms PassiveGrid.Rigidity.force_LH
#print axioms PassiveGrid.Rigidity.force_table
