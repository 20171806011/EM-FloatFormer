import CostModels
namespace Window
open Rolling Bridge Beacon

variable {k b : Nat} {loss : Rat → Bool → Rat} {C : Rat}

abbrev Report (b : Nat) := Nat → Reg b → Rat
def verdict (out : Report b) : Verdict b := fun j t => judge (out j t)
def addRat : Nat → (Nat → Rat) → Rat
  | 0,_ => 0
  | n+1,f => addRat n f + f n

theorem pay_sum (n : Nat) (f : Nat → Nat) (g : Nat → Rat)
    (h : ∀ i, i<n → (f i : Rat)≤C*g i) :
    (total n f : Rat)≤C*addRat n g := by
  induction n with
  | zero => simp [total,addRat]
  | succ n ih =>
    have a := ih (fun i l => h i (by omega))
    have t := h n (by omega)
    rw [total,Rat.natCast_add,addRat,Rat.mul_add]
    grind

def seen (n : Nat) (u w : Word) (i : Nat) := w.drop (n-i)++u

def timed (k : Nat) (E : Encoder b) (out : Report b) (costFn : Rat → Bool → Rat)
    (n : Nat) (u w : Word) (i : Nat) :=
  let v := seen n u w i
  costFn (out v.length (run E v)) ((track (hard k) v).testBit 0)

def pathLoss (k : Nat) (E : Encoder b) (out : Report b) (costFn : Rat → Bool → Rat) (h : Word)
    (i : Nat) :=
  addRat k (timed k E out costFn k h (pastBlock k i)) +
  addRat (3*k) (timed k E out costFn (3*k) (pastBlock k i++h) (continuation k i))

def weightedLoss (k : Nat) (E : Encoder b) (out : Report b) (costFn : Rat → Bool → Rat) (h : Word) :=
  addRat (8^(4*k)) (fun i => (actual k h (4*k) i : Rat)*pathLoss k E out costFn h i)

theorem nonneg_price (p : price C loss) (r : Rat) (x : Bool) : 0≤C*loss r x := by
  have a := p r x
  split at a
  · exact Rat.le_trans (by decide) a
  · exact a

theorem path_pay (E : Encoder b) (out : Report b) (p : price C loss) (h : Word) (i : Nat) :
    (bad (mask k E (verdict out) h i) : Rat) ≤ C*pathLoss k E out loss h i := by
  let f := timed k E out loss k h (pastBlock k i)
  let g := timed k E out loss (3*k) (pastBlock k i++h) (continuation k i)
  have a : (total k (fun _ => 0) : Rat) ≤ C*addRat k f := by
    apply pay_sum
    intro j _
    simpa [f,timed] using nonneg_price p
      (out (seen k h (pastBlock k i) j).length (run E (seen k h (pastBlock k i) j)))
      ((track (hard k) (seen k h (pastBlock k i) j)).testBit 0)
  simp [sum_const] at a
  have t : (bad (mask k E (verdict out) h i) : Rat) ≤ C*addRat (3*k) g := by
    apply pay_sum
    intro j hj
    let x := seen (3*k) (pastBlock k i++h) (continuation k i) j
    have r := p (out x.length (run E x)) ((track (hard k) x).testBit 0)
    simpa [mask,bit,hj,mistakes,x,timed,seen,g,verdict,apply_ite] using r
  change _≤C*(addRat k f+addRat (3*k) g)
  rw [Rat.mul_add]
  grind

end Window

#print axioms Window.pay_sum
#print axioms Window.nonneg_price
#print axioms Window.path_pay
