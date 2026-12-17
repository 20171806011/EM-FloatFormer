import Split

namespace PassiveGrid.Rigidity

variable {h N k : Nat}

def mirror (a : Chain (2*h+1) N k) : Chain (2*h+1) N k where
  atI i := N - a.atI (2*h+1-i)
  first := by simp [a.last]
  last := by simp [a.first]
  sep i j e b := by
    have := a.sep (2*h+1-j) (2*h+1-i) (by omega) (by omega)
    have := a.bound (2*h+1-i) (by omega)
    omega

/-- Two consecutive parent marks contribute one L landmark and one H
landmark. Endpoints reappear. Gaps at least double in integer units. -/
def next (a : Chain (2*h+1) N k) : Chain (2*h+1) (2*N) (2*k) where
  atI i := if i≤h then a.atI (2*i) else N+a.atI (2*(i-(h+1))+1)
  first := by simp [a.first]
  last := by
    rw [ite_eq_right (show ¬2*h+1≤h by omega), show 2*(2*h+1-(h+1))+1=2*h+1 by omega, a.last]
    omega
  sep i j e b := by
    by_cases il : i≤h
    · rw [ite_eq_left il]
      by_cases jl : j≤h
      · rw [ite_eq_left jl]
        exact a.gap _ _ (by omega) (by omega)
      · rw [ite_eq_right jl]
        have r := a.sep (2*i) (2*h+1) (by omega) (by omega)
        have l := a.sep 0 (2*(j-(h+1))+1) (by omega) (by omega)
        rw [a.last] at r
        rw [a.first] at l
        omega
    · rw [ite_eq_right il, ite_eq_right (show ¬j≤h by omega)]
      have := a.gap (2*(i-(h+1))+1) (2*(j-(h+1))+1) (by omega) (by omega)
      omega

variable (s : Split (2*h+1+1) N k) (a : Chain (2*h+1) N k)

def code (i : Nat) := if i≤h then s.lo (a.atI (2*i)) else s.hi (a.atI (2*(i-(h+1))+1))

theorem next_marks : Marks (2*h+1+1) (2*h+1+1) (code s a) := by
  constructor
  · intro i hi
    unfold code
    split
    · exact s.lc _ (a.bound _ (by omega))
    · exact s.hc _ (a.bound _ (by omega))
  · intro i j ij hj
    have z := (next a).sep i j ij (by omega)
    simp only [next] at z
    unfold code
    by_cases il : i≤h
    · rw [ite_eq_left il] at z ⊢
      by_cases jl : j≤h
      · rw [ite_eq_left jl] at z ⊢
        exact s.ls _ _ z (a.bound _ (by omega))
      · rw [ite_eq_right jl] at z ⊢
        exact s.cross _ _ (a.bound _ (by omega)) (a.bound _ (by omega)) z
    · rw [ite_eq_right il, ite_eq_right (show ¬j≤h by omega)] at z ⊢
      exact s.hs _ _ (by omega) (a.bound _ (by omega))

/-- Backwards propagation: if an odd mark did not merge with its
predecessor under L, its successor pair would already occupy that slot. -/
theorem pair_L (hh : 1≤h) (hk : 0<k) (hn : (2*h+1)*k<N)
    (i : Nat) (b : i≤h) : s.lo (a.atI (2*i+1)) = s.lo (a.atI (2*i)) := by
  suffices all : ∀ d j : Nat, j+d=h → s.lo (a.atI (2*j+1))=s.lo (a.atI (2*j)) from
    all (h-i) i (by omega)
  intro d
  induction d with
  | zero =>
    intro j e
    obtain ⟨u,ub,eq⟩ := complete (next_marks s a) (s.lc (a.atI (2*j+1)) (a.bound _ (by omega)))
    unfold code at eq
    by_cases ul : u≤h
    · rw [ite_eq_left ul] at eq
      by_cases d : u=j
      · subst u; exact eq.symm
      · exact False.elim (s.ls _ _ (a.gap (2*u) (2*j+1) (by omega) (by omega))
          (a.bound _ (by omega)) eq)
    · rw [ite_eq_right ul, show 2*j+1=2*h+1 by omega,a.last] at eq
      have b' := a.sep 0 (2*(u-(h+1))+1) (by omega) (by omega)
      rw [a.first] at b'
      exact False.elim (reverse_barrier s (by omega) hk hn _
        (by omega) (a.bound _ (by omega)) eq.symm)
  | succ d ih =>
    intro j e
    obtain ⟨u,ub,eq⟩ := complete (next_marks s a) (s.lc (a.atI (2*j+1)) (a.bound _ (by omega)))
    unfold code at eq
    by_cases ul : u≤h
    · rw [ite_eq_left ul] at eq
      by_cases d1 : u<j
      · exact False.elim (s.ls _ _ (a.gap (2*u) (2*j+1) (by omega) (by omega))
          (a.bound _ (by omega)) eq)
      by_cases d2 : u=j
      · subst u; exact eq.symm
      have q := ih (j+1) (by omega)
      by_cases d3 : u=j+1
      · subst u
        exact False.elim (s.ls _ _ (a.gap (2*j+1) (2*(j+1)+1) (by omega) (by omega))
          (a.bound _ (by omega)) (q.trans eq).symm)
      · exact False.elim (s.ls _ _ (a.gap (2*j+1) (2*u) (by omega) (by omega))
          (a.bound _ (by omega)) eq.symm)
    · rw [ite_eq_right ul] at eq
      have g := a.gap (2*j+1) (2*h+1) (by omega) (by omega)
      rw [a.last] at g
      exact False.elim (s.cross _ _ (a.bound _ (by omega)) (a.bound _ (by omega))
        (by omega) eq.symm)

theorem pair_H (hh : 1≤h) (hk : 0<k) (hn : (2*h+1)*k<N)
    (i : Nat) (b : i≤h) : s.hi (a.atI (2*i)) = s.hi (a.atI (2*i+1)) := by
  have t := pair_L (flip s) (mirror a) hh hk hn (h-i) (by omega)
  simp only [flip,mirror,show 2*h+1-(2*(h-i)+1)=2*i by omega,
    show 2*h+1-2*(h-i)=2*i+1 by omega,
    show N-(N-a.atI (2*i))=a.atI (2*i) by have := a.bound (2*i) (by omega); omega,
    show N-(N-a.atI (2*i+1))=a.atI (2*i+1) by have := a.bound (2*i+1) (by omega); omega] at t
  exact t

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.next_marks
#print axioms PassiveGrid.Rigidity.pair_L
#print axioms PassiveGrid.Rigidity.pair_H
