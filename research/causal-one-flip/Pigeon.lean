import Init

namespace FlipBudget

/-- Initial elementary pigeonhole utility adapted from the passive q-grid proof. -/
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

theorem count {q n : Nat} {f : Nat → Nat} (h : Marks q n f) : n≤q := by
  by_cases e : q+1≤n
  · exfalso
    exact pigeon (f:=f) (q:=q) ⟨fun i b => h.1 i (by omega),fun i j l b => h.2 i j l (by omega)⟩
  · omega

theorem complete {q : Nat} {f : Nat → Nat} (h : Marks q q f) {z : Nat} (b : z<q) :
    ∃ i, i<q ∧ f i=z := by
  by_cases ex : ∃ i, i<q ∧ f i=z
  · exact ex
  · exact False.elim (pigeon (extend h b (fun i hi e => ex ⟨i,hi,e.symm⟩)))

theorem no_three {q n x y z : Nat} {f : Nat → Nat} (bound : q≤n+2) (h : Marks q n f)
    (bx : x<q) (byy : y<q) (bz : z<q) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (∃ i, i<n ∧ f i=x) ∨ (∃ i, i<n ∧ f i=y) ∨ (∃ i, i<n ∧ f i=z) := by
  by_cases a : ∃ i, i<n ∧ f i=x
  · exact .inl a
  by_cases b : ∃ i, i<n ∧ f i=y
  · exact .inr (.inl b)
  by_cases c : ∃ i, i<n ∧ f i=z
  · exact .inr (.inr c)
  have h1 := extend h bx (fun i hi e => a ⟨i,hi,e.symm⟩)
  have h2 := extend h1 byy (by
    intro i hi
    cases i with
    | zero => exact xy.symm
    | succ j => exact fun e => b ⟨j,by omega,e.symm⟩)
  have h3 := extend h2 bz (by
    intro i hi
    cases i with
    | zero => exact yz.symm
    | succ j => cases j with
      | zero => exact xz.symm
      | succ k => exact fun e => c ⟨k,by omega,e.symm⟩)
  have := count h3
  omega

end FlipBudget

#print axioms FlipBudget.extend
#print axioms FlipBudget.pigeon
#print axioms FlipBudget.count
#print axioms FlipBudget.complete
#print axioms FlipBudget.no_three
