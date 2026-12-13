import PaidCut
namespace Switching
open Rolling Bridge Beacon Window

variable {k b : Nat} {loss : Rat → Bool → Rat} {C : Rat}

def burstTimed (k : Nat) (E : Writer b) (out : Report b) (costFn : Rat → Bool → Rat)
    (n : Nat) (u w : Word) (i : Nat) :=
  let v := seen n u w i
  costFn (out v.length (atW E v)) ((track (hard k) v).testBit 0)

def burstLoss (k : Nat) (E : Writer b) (out : Report b) (costFn : Rat → Bool → Rat) (h : Word)
    (i : Nat) :=
  addRat k (burstTimed k E out costFn k h (pastBlock k i)) +
  addRat (3*k) (burstTimed k E out costFn (3*k) (pastBlock k i++h) (continuation k i))

def fullLoss (k : Nat) (E : Writer b) (out : Report b) (costFn : Rat → Bool → Rat) (h : Word) :=
  addRat (8^(4*k)) (fun i => (actual k h (4*k) i : Rat)*burstLoss k E out costFn h i)

theorem pay_path (E : Writer b) (out : Report b) (p : price C loss) (h : Word) (i : Nat) :
    (bad (signs k E (verdict out) h i) : Rat) ≤ C*burstLoss k E out loss h i := by
  let f := burstTimed k E out loss k h (pastBlock k i)
  let g := burstTimed k E out loss (3*k) (pastBlock k i++h) (continuation k i)
  have a : (total k (fun _ => 0) : Rat) ≤ C*addRat k f := by
    apply pay_sum
    intro j _
    simpa [f,burstTimed] using nonneg_price p
      (out (seen k h (pastBlock k i) j).length (atW E (seen k h (pastBlock k i) j)))
      ((track (hard k) (seen k h (pastBlock k i) j)).testBit 0)
  simp [sum_const] at a
  have t : (bad (signs k E (verdict out) h i) : Rat) ≤ C*addRat (3*k) g := by
    apply pay_sum
    intro j hj
    let x := seen (3*k) (pastBlock k i++h) (continuation k i) j
    have r := p (out x.length (atW E x)) ((track (hard k) x).testBit 0)
    simpa [signs,bit,hj,lossMask,x,burstTimed,seen,g,verdict,apply_ite] using r
  change _≤C*(addRat k f+addRat (3*k) g)
  rw [Rat.mul_add]
  grind

end Switching

#print axioms Switching.pay_path
