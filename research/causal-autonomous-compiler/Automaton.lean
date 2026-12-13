import RotorPhase
namespace Rotor
open Rolling Bridge

variable {s b L d i n a : Nat}

structure Device where
  seed : Nat
  step : Nat → Nat → Nat

def path (P : Device) : Word → Nat
  | [] => P.seed
  | a::w => P.step (path P w) a

structure Finite (d L : Nat) (P : Device) : Prop where
  init : P.seed<2^L
  keep : ∀ x a, x<2^L → a<d → P.step x a<2^L

def walk (P : Device) (f : Tape) (z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => P.step (walk P f z i) (f i)

def Allowed (d : Nat) (f : Tape) (L : Nat) := ∀ i, i<L → f i<d

def Pre (d L : Nat) (P : Device) :=
  ∃ z f, z<2^L ∧ Allowed d f L ∧ walk P f z L=P.seed

def payload (d : Nat) (u : Tape) (i : Nat) := u i / 2 % d
def image (d L : Nat) (P : Device) (u : Tape) := walk P (payload d u) (snap L u 0) L

/-- First row = false. A special startup decode is enabled only if
the device has no possible length-L path ending at the seed. -/
def startAt (d L : Nat) (P : Device) (virgin h : Bool) (prev : Tape) :=
  if h=false ∧ virgin=true ∧ snap L prev 0=P.seed then P.seed else image d L P prev

theorem bounded_path {P : Device} (h : Finite d L P) {w : Word} (l : Legal d w) :
    path P w<2^L := by
  induction w with
  | nil => exact h.init
  | cons a w ih => exact h.keep _ _ (ih l.1) l.2

theorem walk_away (P : Device) {f g : Tape} (z : Nat)
    (e : ∀ j, j<i → f j=g j) : walk P f z i=walk P g z i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,walk,ih (fun j h => e _ (by omega)),e _ (by omega)]

theorem payload_bound (p : 0<d) (v : Tape) (m : Nat) : Allowed d (payload d v) m :=
  fun _ _ => Nat.mod_lt _ p

theorem image_pre (p : 0<d) {P : Device} {u : Tape} (e : image d L P u=P.seed) :
    Pre d L P :=
  ⟨snap L u 0,payload d u,pack_bound _ _,payload_bound p _ _,e⟩

def prelude (L z : Nat) (f : Tape) (i : Nat) :=
  if i<L then pair (f i) (z.testBit i) else 0

theorem prelude_snap (f : Tape) {z : Nat} (h : z<2^L) :
    snap L (prelude L z f) 0=z := by
  apply pack_recovers _ _ h
  intro i hi
  rw [Nat.zero_add,prelude,ite_eq_left hi,(pair_read _ _).2]

theorem prelude_data {f : Tape} (a : Allowed d f L) (z : Nat) (h : i<L) :
    payload d (prelude L z f) i=f i := by
  rw [payload,prelude,ite_eq_left h,(pair_read _ _).1,Nat.mod_eq_of_lt (a _ h)]

theorem prelude_image (P : Device) {f : Tape} {z : Nat} (h : z<2^L) (a : Allowed d f L) :
    image d L P (prelude L z f)=walk P f z L := by
  rw [image,prelude_snap _ h]
  exact walk_away _ _ fun _ i => prelude_data a z i

end Rotor

#print axioms Rotor.bounded_path
#print axioms Rotor.walk_away
#print axioms Rotor.payload_bound
#print axioms Rotor.image_pre
#print axioms Rotor.prelude_snap
#print axioms Rotor.prelude_data
#print axioms Rotor.prelude_image
