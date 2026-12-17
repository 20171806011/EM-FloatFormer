import Toggle
namespace Rotor
open Rolling Bridge

variable {s b c L i v : Nat} {w : Reg b} {h : Bool}

def block (L : Nat) (h : Bool) (i : Nat) := if h then L+i else i
def bank (L z : Nat) := decide (L≤z)
def place (L z : Nat) := if L≤z then z-L else z

theorem room (hi : i<L) (h : Bool) : block L h i<2*L := by unfold block;split <;> omega

theorem decode_block (hi : i<L) (h : Bool) :
    bank L (block L h i)=h ∧ place L (block L h i)=i := by
  cases h <;> simp [bank,place,block,show ¬L≤i by omega]

theorem block_next (L i : Nat) (h : Bool) : block L h (i+1)=block L h i+1 := by
  cases h <;> simp [block,Nat.add_assoc]

def Pattern (s L : Nat) (w : Reg b) (c : Nat) :=
  c<2*L ∧ ∃ z : Bool, ∀ j, j<2*L → parity s w j=if j<c then !z else z

/-- Recover the phase by summing parity disagreements with the last cell. -/
def phase (s L : Nat) (w : Reg b) :=
  total (2*L) (fun j => if parity s w j=parity s w (2*L-1) then 0 else 1)

theorem run_count (c n : Nat) (f : Nat → Nat)
    (a : ∀ j, j<n → f j=if j<c then 1 else 0) :
    total n f = min n c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih (fun j h => a j (by omega)),a n (by omega)]
    split <;> omega

theorem phase_eq (p : Pattern s L w c) : phase s L w=c := by
  obtain ⟨u,z,a⟩ := p
  unfold phase
  rw [run_count c]
  · omega
  intro j h
  rw [a _ h,a _ (by omega : 2*L-1<2*L),ite_eq_right (by omega : ¬2*L-1<c)]
  cases z <;> grind

theorem phase_initial (s b : Nat) (p : 0<L) : Pattern s L (initial b) 0 := by
  refine ⟨by omega,false,?_⟩
  intro j _
  simp [parity,read_initial]

theorem phase_next (p : Pattern s L w c) (x : v<cellSize s) (e : wire s c v≤b)
    (h : c+1<2*L) : Pattern s L (flip w (wire s c v)) (c+1) := by
  obtain ⟨_,z,a⟩ := p
  refine ⟨h,z,?_⟩
  intro j u
  rw [parity_step w x e,a _ u]
  grind

theorem phase_wrap (p : Pattern s L w c) (x : v<cellSize s) (e : wire s c v≤b)
    (h : c+1=2*L) : Pattern s L (flip w (wire s c v)) 0 := by
  obtain ⟨_,z,a⟩ := p
  refine ⟨by omega,!z,?_⟩
  intro j u
  rw [parity_step w x e,a _ u]
  grind

end Rotor

#print axioms Rotor.room
#print axioms Rotor.decode_block
#print axioms Rotor.block_next
#print axioms Rotor.run_count
#print axioms Rotor.phase_eq
#print axioms Rotor.phase_initial
#print axioms Rotor.phase_next
#print axioms Rotor.phase_wrap
