import FirstReturn
namespace OrbitU
open Rolling Bridge Rotor

variable {α : Type} {x : Nat → α} {t p i j d b : Nat} {E : Writer b}

def pulse (j : Nat) := if j=0 then 0 else 1
def colour (w : Reg b) := (Rolling.read pulse w).testBit 0

theorem must_move (h : Canonical x t p) (big : 1<p)
    (z : Trace x (levels E)) (i : Nat) : E (levels E i) 0 ≠ 0 := by
  intro bad
  have same : levels E i=levels E (i+1) := by
    unfold levels at *
    rw [unary,execute,bad,zero_move]
  have := raw_span h (returnPeriod z same) Nat.zero_lt_one
  omega

theorem flips_colour (h : Canonical x t p) (big : 1<p)
    (l : legalMoves 1 E) (z : Trace x (levels E)) (i : Nat) :
    colour (levels E (i+1)) = !(colour (levels E i)) := by
  have a : E (levels E i) 0≤b := l _ _ (unary_ok i).1 Nat.zero_lt_one
  have c : pulse (E (levels E i) 0)=1 := ite_eq_right (must_move h big z i)
  have link : levels E (i+1)=Rolling.flip (levels E i) (E (levels E i) 0) := rfl
  rw [link,colour,colour,read_update pulse (by rfl) _ a,c,Nat.testBit_xor]
  exact Bool.xor_true _

theorem parity_run (h : Canonical x t p) (big : 1<p)
    (l : legalMoves 1 E) (z : Trace x (levels E)) (i : Nat) :
    (colour (levels E i)).toNat = i%2 := by
  induction i with
  | zero =>
    change (colour (initial b)).toNat=0
    rw [colour,read_initial];rfl
  | succ i ih =>
    rw [flips_colour h big l z]
    cases e : colour (levels E i) <;> rw [e] at ih <;> simp at ih ⊢ <;> omega

/-- No assumption that the physical lasso and the output lasso coincide. -/
theorem any_collision (h : Canonical x t p) (l : legalMoves 1 E)
    (z : Trace x (levels E)) (a : 0<d) (eq : levels E i=levels E (i+d)) :
    t≤i ∧ p ∣ d ∧ (1<p → d%2=0) := by
  have g := returnPeriod z eq
  refine ⟨h.start _ _ a g,period_divides h g,?_⟩
  intro big
  have e := parity_run h big l z i
  rw [eq,parity_run h big l z] at e
  omega

theorem torsion_minimal (u : 0<p) (a : 0<d) (v : p ∣ d) (h : 1<p → d%2=0) :
    torsion p≤d := by
  have := Nat.le_of_dvd a v
  unfold torsion
  split
  · omega
  · have even := h (by omega)
    obtain ⟨k,e⟩ := v
    have kt : 2≤k := by
      by_cases z : k=0
      · simp [z] at e; omega
      by_cases o : k=1
      · simp [o] at e; omega
      omega
    rw [e,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ kt

theorem physical_necessary (h : Canonical x t p) (ok : OneWrite 1 (demand x) b) :
    t+torsion p≤2^b := by
  obtain ⟨E,out,l,w⟩ := ok
  apply Rolling.count (f:=fun i => encode (levels E i))
  refine ⟨fun _ _ => pack_bound _ _,?_⟩
  intro i j hij hj e
  change encode (levels E i)=encode (levels E j) at e
  have u : levels E i=levels E (i+(j-i)) := by
    rw [show i+(j-i)=j by omega,←inverse (levels E i),e,inverse]
  obtain ⟨a,v,k⟩ := any_collision h l (physical_trace w) (by omega) u
  have := torsion_minimal h.pos (by omega) v k
  omega

end OrbitU

#print axioms OrbitU.must_move
#print axioms OrbitU.flips_colour
#print axioms OrbitU.parity_run
#print axioms OrbitU.any_collision
#print axioms OrbitU.torsion_minimal
#print axioms OrbitU.physical_necessary
