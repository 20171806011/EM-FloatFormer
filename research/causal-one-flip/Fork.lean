import Register
namespace FlipBudget

/-- A local test at any fixed time. Each row may choose completely
different second moves; no canonical encoding or interval is assumed. -/
structure Fork (b d : Nat) where
  root : Reg b
  f : Nat → Nat
  s : Nat → Nat → Nat
  first : Marks (b+1) 4 f
  second : ∀ i, i<4 → Marks (b+1) d (s i)
  split : ∀ i j u v, i<j → j<4 → u<d → v<d →
    flip (flip root (f i)) (s i u) ≠ flip (flip root (f j)) (s j v)

variable {b d i j : Nat}

noncomputable def hit (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem hits {p : Prop} (a : p) : hit p=1 := by
  unfold hit
  exact ite_eq_left a

theorem pair {p q : Prop} (a : p → q → False) : hit p+hit q≤1 := by
  unfold hit
  split <;> split <;> grind

theorem triple {p q t : Prop} (a : p ∨ q ∨ t) : 1≤hit p+hit q+hit t := by
  rcases a with a|a|a
  · have := hits a; omega
  · have := hits a; omega
  · have := hits a; omega

variable (s : Fork b d)
noncomputable def used (i j : Nat) := hit (∃ u, u<d ∧ s.s i u=s.f j)

theorem three (e : b≤d+1) (h : i<4) (j k l : Nat) (a : j<k) (c : k<l) (g : l<4) :
    1≤used s i j+used s i k+used s i l := by
  apply triple
  exact no_three (by omega) (s.second i h) (s.first.1 _ (by omega))
    (s.first.1 _ (by omega)) (s.first.1 _ g) (s.first.2 _ _ a (by omega))
    (s.first.2 _ _ (by omega) g) (s.first.2 _ _ c g)

theorem row (e : b≤d+1) (h : i<4) :
    2≤used s i 0+used s i 1+used s i 2+used s i 3 := by
  have := three s e h 0 1 2 (by decide) (by decide) (by decide)
  have := three s e h 0 1 3 (by decide) (by decide) (by decide)
  have := three s e h 0 2 3 (by decide) (by decide) (by decide)
  have := three s e h 1 2 3 (by decide) (by decide) (by decide)
  omega

theorem swapped (a : i<j) (c : j<4) : used s i j+used s j i≤1 := by
  apply pair
  rintro ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
  apply s.split i j u v a c hu hv
  rw [eu,ev,commute]

theorem looped (a : i<j) (c : j<4) : used s i i+used s j j≤1 := by
  apply pair
  rintro ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
  apply s.split i j u v a c hu hv
  rw [eu,ev,twice,twice]

theorem one_loop : used s 0 0+used s 1 1+used s 2 2+used s 3 3≤1 := by
  have := looped s (i:=0) (j:=1) (by decide) (by decide)
  have := looped s (i:=0) (j:=2) (by decide) (by decide)
  have := looped s (i:=0) (j:=3) (by decide) (by decide)
  have := looped s (i:=1) (j:=2) (by decide) (by decide)
  have := looped s (i:=1) (j:=3) (by decide) (by decide)
  have := looped s (i:=2) (j:=3) (by decide) (by decide)
  omega

/-- If b≤d+1 all four rows need at least eight of the sixteen marked
entries, but commutation and return-to-root leave room for seven. -/
theorem fork_width (s : Fork b d) : d+2≤b := by
  by_cases e : b≤d+1
  · have := row s e (i:=0) (by decide)
    have := row s e (i:=1) (by decide)
    have := row s e (i:=2) (by decide)
    have := row s e (i:=3) (by decide)
    have := swapped s (i:=0) (j:=1) (by decide) (by decide)
    have := swapped s (i:=0) (j:=2) (by decide) (by decide)
    have := swapped s (i:=0) (j:=3) (by decide) (by decide)
    have := swapped s (i:=1) (j:=2) (by decide) (by decide)
    have := swapped s (i:=1) (j:=3) (by decide) (by decide)
    have := swapped s (i:=2) (j:=3) (by decide) (by decide)
    have := one_loop s
    omega
  · omega

end FlipBudget

#print axioms FlipBudget.hits
#print axioms FlipBudget.pair
#print axioms FlipBudget.triple
#print axioms FlipBudget.three
#print axioms FlipBudget.row
#print axioms FlipBudget.swapped
#print axioms FlipBudget.looped
#print axioms FlipBudget.one_loop
#print axioms FlipBudget.fork_width
