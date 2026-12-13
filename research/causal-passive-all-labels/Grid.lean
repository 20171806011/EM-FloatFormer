import Init

namespace PassiveGrid

def Marks (q n : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < n → f i < q) ∧ ∀ i j, i < j → j < n → f i ≠ f j

def add (a : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => a
  | i+1 => f i

theorem extend {q n a : Nat} {f : Nat → Nat}
    (h : Marks q n f) (ha : a < q) (hd : ∀ i, i<n → a≠f i) :
    Marks q (n+1) (add a f) := by
  constructor
  · intro i hi
    cases i with
    | zero => exact ha
    | succ k => exact h.1 k (by omega)
  · intro i j hij hj
    cases j with
    | zero => omega
    | succ b =>
      cases i with
      | zero => exact hd b (by omega)
      | succ a => exact h.2 a b (by omega) (by omega)

theorem pigeon {q : Nat} {f : Nat → Nat} (h : Marks q (q+1) f) : False := by
  induction q generalizing f with
  | zero => have := h.1 0 (by decide); omega
  | succ q ih =>
    let g (i : Nat) := if f i = q then f (q+1) else f i
    apply ih (f:=g)
    constructor
    · intro i hi
      have x := h.1 i (by omega)
      have y := h.1 (q+1) (by omega)
      have z := h.2 i (q+1) hi (by omega)
      unfold g
      split <;> omega
    · intro i j hij hj
      have x := h.2 i j hij (by omega)
      have y := h.2 i (q+1) (by omega) (by omega)
      have z := h.2 j (q+1) hj (by omega)
      unfold g
      split <;> split <;> omega

theorem last_hit (P : Nat → Prop) (p : P 0) (y : Nat) :
    ∃ a, a≤y ∧ P a ∧ ∀ i, i≤y → P i → i≤a := by
  induction y with
  | zero => exact ⟨0,Nat.le_refl _,p,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,fun _ l _ => l⟩
    · obtain ⟨a,b,c,d⟩ := ih
      refine ⟨a,by omega,c,fun i hi e => d i ?_ e⟩
      by_cases l : i=n+1
      · exact False.elim (h (l ▸ e))
      · omega

theorem spaced {i j : Nat} (k : Nat) (h : i < j) : i*k+k ≤ j*k := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k (show i+1≤j from h)

/-- Parent and child meshes have spacings 1/N and 1/(2N).
A single child representative at N imposes one common midpoint REPORT,
not one common hidden label. The readout may be many-to-one. -/
structure Layer (R : Type) (q N k : Nat) where
  old : Nat → Nat
  child : Nat → Nat
  read : Nat → R
  pc : ∀ i, i≤N → old i<q
  cc : ∀ i, i≤2*N → child i<q
  ps : ∀ i j, i+k≤j → j≤N → old i≠old j
  cs : ∀ i j, i+2*k≤j → j≤2*N → read (child i)≠read (child j)
  left : ∀ i j, i≤N → j≤N → old i=old j → read (child i)=read (child j)
  right : ∀ i j, i≤N → j≤N → old i=old j →
    read (child (N+i))=read (child (N+j))

variable {R : Type} {q m N k : Nat}

theorem middle_left (s : Layer R (m+1) N k) (hm : 3≤m) (hk : 0<k) (hn : m*k<N)
    (y : Nat) (hy : y+k≤N) : s.read (s.child y) ≠ s.read (s.child N) := by
  intro same
  obtain ⟨a,ay,a0,alast⟩ := last_hit (fun z => s.old z=s.old 0) rfl y
  have hb : s.read (s.child y) = s.read (s.child (N+a)) := by
    have w := s.right 0 a (by omega) (by omega) a0.symm
    simpa only [Nat.add_zero] using same.trans w
  have gap : N+a < y+2*k := by
    by_cases g : y+2*k≤N+a
    · exact False.elim (s.cs y (N+a) g (by omega) hb)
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
      exact s.cs _ _ l.2.2 (by omega) (d.trans hb))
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

def reflect (s : Layer R q N k) : Layer R q N k where
  old := fun i => s.old (N-i)
  child := fun i => s.child (2*N-i)
  read := s.read
  pc := fun _ _ => s.pc _ (by omega)
  cc := fun _ _ => s.cc _ (by omega)
  ps := fun i j g b => (s.ps (N-j) (N-i) (by omega) (by omega)).symm
  cs := fun i j g b => (s.cs (2*N-j) (2*N-i) (by omega) (by omega)).symm
  left := by
    intro i j hi hj e
    rw [show 2*N-i=N+(N-i) by omega,show 2*N-j=N+(N-j) by omega]
    exact s.right _ _ (by omega) (by omega) e
  right := by
    intro i j hi hj e
    rw [show 2*N-(N+i)=N-i by omega,show 2*N-(N+j)=N-j by omega]
    exact s.left _ _ (by omega) (by omega) e

theorem middle_right (s : Layer R (m+1) N k) (hm : 3≤m) (hk : 0<k) (hn : m*k<N)
    (y : Nat) (hy : y+k≤N) : s.read (s.child (2*N-y)) ≠ s.read (s.child N) := by
  have := middle_left (reflect s) hm hk hn y hy
  simpa only [reflect,show 2*N-N=N by omega] using this


/-- With m=2h+1, put h+1 test points to each side of the midpoint. -/
def site (h N k i : Nat) : Nat :=
  if i≤h then 2*(i*k) else 2*N-2*((i-(h+1))*k)

theorem margin {h i : Nat} (hn : (2*h+1)*k<N) (hi : i≤h) : 2*(i*k)+k≤N := by
  have e := Nat.mul_le_mul_right k hi
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hn
  omega

theorem no_layer {h : Nat} (hp : 1≤h) (hk : 0<k) (hn : (2*h+1)*k<N)
    (s : Layer R (2*h+1+1) N k) : False := by
  let f (i : Nat) := s.child (site h N k i)
  have hf : Marks (2*h+1+1) (2*h+1+1) f := by
    constructor
    · intro i hi
      apply s.cc
      unfold site
      split
      · have := margin hn (show i≤h by omega)
        omega
      · omega
    · intro i j hij hj eq
      have he := congrArg s.read eq
      unfold f site at he
      by_cases a : i≤h
      · rw [ite_eq_left a] at he
        have u := margin hn a
        by_cases b : j≤h
        · rw [ite_eq_left b] at he
          have v := margin hn b
          have w := spaced k hij
          exact s.cs (2*(i*k)) (2*(j*k)) (by omega) (by omega) he
        · rw [ite_eq_right b] at he
          have v := margin hn (show j-(h+1)≤h by omega)
          exact s.cs (2*(i*k)) (2*N-2*((j-(h+1))*k)) (by omega) (by omega) he
      · rw [ite_eq_right a,ite_eq_right (show ¬j≤h by omega)] at he
        have v := margin hn (show j-(h+1)≤h by omega)
        have w := spaced k (show i-(h+1)<j-(h+1) by omega)
        exact s.cs (2*N-2*((j-(h+1))*k)) (2*N-2*((i-(h+1))*k)) (by omega) (by omega) he.symm
  have hc := extend hf (s.cc N (by omega)) (by
    intro i hi e
    have he := congrArg s.read e.symm
    unfold f site at he
    by_cases a : i≤h
    · rw [ite_eq_left a] at he
      exact middle_left s (by omega) hk hn _ (margin hn a) he
    · rw [ite_eq_right a] at he
      exact middle_right s (by omega) hk hn _ (margin hn (show i-(h+1)≤h by omega)) he)
  exact pigeon hc

/-- A q-label map on a mesh of size N+1, even with no recursive requirement. -/
theorem baseline {f : Nat → Nat} (cap : ∀ i, i≤N → f i<q)
    (sep : ∀ i j, i+k≤j → j≤N → f i≠f j) (hn : q*k≤N) : False := by
  apply pigeon (f:=fun i => f (i*k)) (q:=q)
  constructor
  · intro i hi
    have := Nat.mul_le_mul_right k (show i≤q by omega)
    exact cap _ (by omega)
  · intro i j hij hj
    have := Nat.mul_le_mul_right k (show j≤q by omega)
    exact sep _ _ (spaced k hij) (by omega)

end PassiveGrid

#print axioms PassiveGrid.extend
#print axioms PassiveGrid.pigeon
#print axioms PassiveGrid.last_hit
#print axioms PassiveGrid.spaced
#print axioms PassiveGrid.middle_left
#print axioms PassiveGrid.middle_right
#print axioms PassiveGrid.margin
#print axioms PassiveGrid.no_layer
#print axioms PassiveGrid.baseline
