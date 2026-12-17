import Bins

namespace PassiveGrid.Rigidity

/-- Two child histories meeting at the midpoint need not have the same
label or report. Their physical indices are N and N+0 respectively. -/
structure Split (q N k : Nat) where
  old : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat
  pc : ∀ i, i≤N → old i<q
  lc : ∀ i, i≤N → lo i<q
  hc : ∀ i, i≤N → hi i<q
  ps : ∀ i j, i+k≤j → j≤N → old i≠old j
  ls : ∀ i j, i+2*k≤j → j≤N → lo i≠lo j
  hs : ∀ i j, i+2*k≤j → j≤N → hi i≠hi j
  cross : ∀ i j, i≤N → j≤N → i+2*k≤N+j → lo i ≠ hi j
  left : ∀ i j, i≤N → j≤N → old i=old j → lo i=lo j
  right : ∀ i j, i≤N → j≤N → old i=old j → hi i=hi j

variable {q m N k h : Nat}

def flip (s : Split q N k) : Split q N k where
  old i := s.old (N-i)
  lo i := s.hi (N-i)
  hi i := s.lo (N-i)
  pc _ _ := s.pc _ (by omega)
  lc _ _ := s.hc _ (by omega)
  hc _ _ := s.lc _ (by omega)
  ps i j a b := (s.ps (N-j) (N-i) (by omega) (by omega)).symm
  ls i j a b := (s.hs (N-j) (N-i) (by omega) (by omega)).symm
  hs i j a b := (s.ls (N-j) (N-i) (by omega) (by omega)).symm
  cross i j a b c := (s.cross (N-j) (N-i) (by omega) (by omega) (by omega)).symm
  left _ _ _ _ := s.right _ _ (by omega) (by omega)
  right _ _ _ _ := s.left _ _ (by omega) (by omega)

/-- Untied version of the earlier last-hit obstruction: forbid a child
on the left with the label of the H arrival from zero. Importantly,
the two midpoint labels are *not* identified. -/
theorem barrier (s : Split (m+1) N k) (hm : 3≤m) (hk : 0<k) (hn : m*k<N)
    (y : Nat) (hy : y+k≤N) : s.lo y ≠ s.hi 0 := by
  intro same
  obtain ⟨a,ay,a0,alast⟩ := last_hit (fun z => s.old z=s.old 0) rfl y
  have hb : s.lo y = s.hi a := same.trans (s.right 0 a (by omega) (by omega) a0.symm)
  have gap : N+a < y+2*k := by
    by_cases g : y+2*k≤N+a
    · exact False.elim (s.cross y a (by omega) (by omega) g hb)
    · omega
  have mk : (m-2)*k+2*k=m*k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2≤m)]
  have ay' : a<y := by omega
  have distinct : s.old y ≠ s.old 0 := by
    intro e
    have := alast y (by omega) e
    omega
  let t (i : Nat) := a+1+i*k
  have limits (i : Nat) (hi : i<m-1) : a<t i ∧ t i<y ∧ t i+2*k≤N+a := by
    have := Nat.mul_le_mul_right k (show i≤m-2 by omega)
    unfold t
    omega
  let f (i : Nat) := s.old (t i)
  have hf : Marks (m+1) (m-1) f := by
    constructor
    · intro i hi
      have := limits i hi
      exact s.pc _ (by omega)
    · intro i j h hj
      have l := limits j hj
      have b : t i+k≤t j := by
        have := spaced k h
        unfold t
        omega
      exact s.ps _ _ b (by omega)
  have h0 := extend hf (s.pc 0 (by omega)) (by
    intro i hi e
    have l := limits i hi
    have := alast (t i) (by omega) e.symm
    omega)
  have h1 := extend h0 (s.pc y (by omega)) (by
    intro i hi
    cases i with
    | zero => exact distinct
    | succ j =>
      have l := limits j (by omega)
      intro e
      have d := s.left (t j) y (by omega) (by omega) e.symm
      exact s.cross (t j) a (by omega) (by omega) l.2.2 (d.trans hb))
  have h2 := extend h1 (s.pc N (by omega)) (by
    intro i hi
    cases i with
    | zero => exact (s.ps y N hy (by omega)).symm
    | succ j =>
      cases j with
      | zero => exact (s.ps 0 N (by omega) (by omega)).symm
      | succ b =>
        have := limits b (by omega)
        exact (s.ps (t b) N (by omega) (by omega)).symm)
  rw [show m-1+1+1+1 = m+1+1 by omega] at h2
  exact pigeon h2

theorem reverse_barrier (s : Split (m+1) N k) (hm : 3≤m) (hk : 0<k) (hn : m*k<N)
    (y : Nat) (lo : k≤y) (hi : y≤N) : s.lo N ≠ s.hi y := by
  have z := (barrier (flip s) hm hk hn (N-y) (by omega)).symm
  simpa only [flip, Nat.sub_zero, show N-(N-y)=y by omega] using z

/-- Any complete sequence of marks will work, not an exact division of N. -/
structure Chain (m N k : Nat) where
  atI : Nat → Nat
  first : atI 0 = 0
  last : atI m = N
  sep : ∀ i j, i<j → j≤m → atI i+k ≤ atI j

theorem Chain.bound (a : Chain m N k) (i : Nat) (hi : i≤m) : a.atI i ≤ N := by
  by_cases h : i=m
  · simp [h,a.last]
  · have := a.sep i m (by omega) (by omega)
    have := a.last
    omega

theorem Chain.gap (a : Chain m N k) (i j : Nat) (hij : i+2≤j) (hj : j≤m) :
    a.atI i+2*k ≤ a.atI j := by
  have := a.sep i (i+1) (by omega) (by omega)
  have := a.sep (i+1) j (by omega) hj
  omega

def grid (hn : m*k < N) (hm : 0<m) : Chain m N k where
  atI i := if i=m then N else i*k
  first := by simp [show 0≠m by omega]
  last := by simp
  sep i j h hj := by
    rw [ite_eq_right (show i≠m by omega : ¬i=m)]
    have b := spaced k h
    split
    · subst j; omega
    · exact b

theorem complete {f : Nat → Nat} (s : Marks q q f) {j : Nat} (hj : j<q) :
    ∃ i, i<q ∧ f i=j := by
  by_cases ex : ∃ i, i<q ∧ f i=j
  · exact ex
  · exact False.elim (pigeon (extend s hj (fun i hi e => ex ⟨i,hi,e.symm⟩)))

theorem ordered_marks (s : Split (m+1) N k) (a : Chain m N k) :
    Marks (m+1) (m+1) (fun i => s.old (a.atI i)) := by
  constructor
  · intro i hi; exact s.pc _ (a.bound i (by omega))
  · intro i j h hj
    exact s.ps _ _ (a.sep i j h (by omega)) (a.bound j (by omega))

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.barrier
#print axioms PassiveGrid.Rigidity.reverse_barrier
#print axioms PassiveGrid.Rigidity.Chain.bound
#print axioms PassiveGrid.Rigidity.Chain.gap
#print axioms PassiveGrid.Rigidity.complete
#print axioms PassiveGrid.Rigidity.ordered_marks
