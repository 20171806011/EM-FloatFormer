import Geometry

namespace Roles
set_option maxHeartbeats 3000000

def linear (p : Bits n → Bool) :=
  ∀ x y, p (add x y) = (p x ^^ p y)

inductive Tree (n : Nat) (Ans : Type) where
  | leaf : Ans → Tree n Ans
  | read : (Bits n → Bool) → Tree n Ans → Tree n Ans → Tree n Ans

def trace : Tree n Ans → Bits n → List Bool
  | .leaf _, _ => []
  | .read p l r, x => if p x then true::trace r x else false::trace l x

def output : Tree n Ans → Bits n → Ans
  | .leaf a, _ => a
  | .read p l r, x => if p x then output r x else output l x

def onPath : Tree n Ans → Bits n → List (Bits n → Bool)
  | .leaf _, _ => []
  | .read p l r, x => p :: if p x then onPath r x else onPath l x

def legal : Tree n Ans → Prop
  | .leaf _ => True
  | .read p l r => linear p ∧ legal l ∧ legal r

def sameA (ps : List (Bits n → Bool)) (x y : Bits n) :=
  ∀ p ∈ ps, p x=p y

def zeroOn (ps : List (Bits n → Bool)) (u : Bits n) :=
  ∀ p ∈ ps, p u=false

theorem exact_cell (t : Tree n Ans) (x y : Bits n) :
    trace t x = trace t y ↔ sameA (onPath t x) x y := by
  induction t with
  | leaf a => simp [trace,sameA,onPath]
  | read p l r hl hr =>
    cases hx:p x <;> cases hy:p y <;>
      simp [trace,onPath,sameA,hx,hy,List.cons.injEq] at *
    · exact hl
    · exact hr

theorem cell_output (t : Tree n Ans) (x y : Bits n) :
    trace t x = trace t y → output t x = output t y := by
  induction t with
  | leaf a => simp [output]
  | read p l r hl hr =>
    cases hx:p x <;> cases hy:p y <;> simp [trace,output,hx,hy] <;> assumption

theorem path_linear (t : Tree n Ans) (h : legal t) (x : Bits n) :
    ∀ p ∈ onPath t x, linear p := by
  induction t with
  | leaf a => simp [onPath]
  | read p l r hl hr =>
    intro q hq
    simp only [onPath,List.mem_cons] at hq
    rcases hq with rfl|hm
    · exact h.1
    · cases hx:p x
      · exact hl h.2.1 q (by simpa [hx] using hm)
      · exact hr h.2.2 q (by simpa [hx] using hm)

theorem cell_linear (ps : List (Bits n → Bool))
    (hp : ∀ p ∈ ps, linear p) (x u : Bits n) :
      sameA ps x (add x u) ↔ zeroOn ps u := by
  unfold sameA zeroOn
  constructor <;> intro h p pi
  · have eq := h p pi
    rw [hp p pi] at eq
    generalize p x=a at *
    generalize p u=b at *
    cases a <;> cases b <;> grind
  · rw [hp p pi,h p pi]
    simp

theorem translate_cell (t : Tree n Ans) (h : legal t) (x u : Bits n) :
    trace t x = trace t (add x u) ↔ zeroOn (onPath t x) u := by
  rw [exact_cell,cell_linear _ (path_linear t h x)]

theorem closed_directions (ps : List (Bits n → Bool))
    (h : ∀ p ∈ ps, linear p) (x y : Bits n)
    (hx : zeroOn ps x) (hy : zeroOn ps y) : zeroOn ps (add x y) := by
  intro p hp; rw [h p hp,hx p hp,hy p hp]; decide

def depth : Tree n Ans → Nat
  | .leaf _ => 0
  | .read _ l r => 1+max (depth l) (depth r)

theorem path_length (t : Tree n Ans) (x : Bits n) :
    (onPath t x).length ≤ depth t := by
  induction t with
  | leaf a => simp [onPath,depth]
  | read p l r hl hr =>
    unfold onPath depth
    cases hx:p x
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have h:= Nat.le_max_left (depth l) (depth r); omega
    · simp only [ite_true, List.length_cons]
      have h:= Nat.le_max_right (depth l) (depth r); omega

/-- A one-pass public compiled mask emits one bit. -/
def xorAll : List Bool → Bool
  | [] => false
  | b::s => b ^^ xorAll s

def queryForm (mask : List (Fin n)) (x : Bits n) : Bool := xorAll (mask.map x)

theorem mask_linear (mask : List (Fin n)) : linear (queryForm mask) := by
  intro x y
  induction mask with
  | nil => rfl
  | cons a s ih =>
    change ((x a ^^ y a) ^^ queryForm s (add x y)) =
      ((x a ^^ queryForm s x) ^^ (y a ^^ queryForm s y))
    rw [ih]
    generalize x a=b
    generalize y a=c
    generalize queryForm s x=d
    generalize queryForm s y=e
    cases b <;> cases c <;> cases d <;> cases e <;> decide

end Roles

