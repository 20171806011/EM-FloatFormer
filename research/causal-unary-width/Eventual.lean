import ClockBoundary
namespace OrbitU
open Rolling Bridge Rotor

variable {α : Type} {x : Nat → α} {t p i j d b : Nat}

/-- Period from tick t onward. Positivity is a separate requirement. -/
def Repeats (x : Nat → α) (t p : Nat) : Prop := ∀ n, t≤n → x (n+p)=x n

structure Canonical (x : Nat → α) (t p : Nat) : Prop where
  pos : 0<p
  runs : Repeats x t p
  start : ∀ i d, 0<d → Repeats x i d → t≤i
  least : ∀ d, 0<d → Repeats x t d → p≤d

def demand (x : Nat → α) : Goal α := fun w z => z=x w.length

def torsion (p : Nat) := if p=1 ∨ p%2=0 then p else 2*p

theorem minimal_nat {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ j, P j → n≤j := by
  obtain ⟨m,hm⟩ := h
  have aux : ∀ k, (∃ j, j≤k ∧ P j) → ∃ n, P n ∧ ∀ j, P j → n≤j := by
    intro k
    induction k with
    | zero =>
      rintro ⟨j,l,hj⟩
      exact ⟨j,hj,fun _ _ => by omega⟩
    | succ k ih =>
      intro w
      by_cases h : ∃ j, j≤k ∧ P j
      · exact ih h
      obtain ⟨n,r,hn⟩ := w
      refine ⟨n,hn,?_⟩
      intro j z
      by_cases g : j≤k
      · exact False.elim (h ⟨j,g,z⟩)
      omega
  exact aux m ⟨m,Nat.le_refl _,hm⟩

theorem canonical_exists (h : ∃ t p, 0<p ∧ Repeats x t p) :
    ∃ t p, Canonical x t p := by
  obtain ⟨m,z,a⟩ := minimal_nat h
  obtain ⟨q,⟨c,u⟩,v⟩ := minimal_nat z
  exact ⟨m,q,c,u,fun i d hd w => a i ⟨d,hd,w⟩,fun d hd w => v d ⟨hd,w⟩⟩

theorem repeat_many (h : Repeats x t p) (k : Nat) : Repeats x t (p*k) := by
  intro n hn
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem retro (h : Canonical x t p) (g : Repeats x i d) : Repeats x t d := by
  intro n hn
  have a := repeat_many h.runs i
  have z := Nat.le_mul_of_pos_left i h.pos
  rw [←a (n+d) (by omega),show n+d+p*i=n+p*i+d by omega,
    g _ (by omega),a n hn]

theorem period_divides (h : Canonical x t p) (g : Repeats x i d) : p ∣ d := by
  have e : Repeats x t (d%p) := by
    intro n hn
    rw [←repeat_many h.runs (d/p) (n+d%p) (by omega),Nat.add_assoc,Nat.mod_add_div]
    exact retro h g n hn
  apply Nat.dvd_iff_mod_eq_zero.mpr
  by_cases a : 0<d%p
  · have := h.least (d%p) a e
    have := Nat.mod_lt d h.pos
    omega
  omega

theorem raw_span (h : Canonical x t p) (g : Repeats x i d) (a : 0<d) :
    t≤i ∧ p≤d := ⟨h.start _ _ a g,h.least _ a (retro h g)⟩

theorem adjusted (h : Canonical x t p) : Repeats x t (torsion p) := by
  unfold torsion
  split
  · exact h.runs
  · rw [Nat.mul_comm]
    exact repeat_many h.runs 2

theorem adjusted_len (a : 0<p) : 0<torsion p ∧ (torsion p=1 ∨ torsion p%2=0) ∧
    p≤torsion p ∧ torsion p≤2*p := by
  unfold torsion; split <;> omega

end OrbitU

#print axioms OrbitU.minimal_nat
#print axioms OrbitU.canonical_exists
#print axioms OrbitU.repeat_many
#print axioms OrbitU.retro
#print axioms OrbitU.period_divides
#print axioms OrbitU.raw_span
#print axioms OrbitU.adjusted
#print axioms OrbitU.adjusted_len
