import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
namespace Revise
open Finset

abbrev Row := Fin 16
abbrev Five := Bool × Row
abbrev Six := Five × Bool

def cost (a b : Bool) : ℕ := if a=b then 0 else 1

def lane (x : Row) (i : Fin 4) : Bool := x.val.testBit i.val

/-- Four physical bits, numbered from the least significant bit 0. -/
def d4 (x y : Row) : ℕ :=
  cost (lane x 0) (lane y 0) + cost (lane x 1) (lane y 1) +
  cost (lane x 2) (lane y 2) + cost (lane x 3) (lane y 3)

def d5 (s t : Five) := cost s.1 t.1+d4 s.2 t.2
def d6 (s t : Six) := d5 s.1 t.1+cost s.2 t.2

def odd (x : Row) := decide (d4 x 0 % 2=1)
def point (p : Bool) (x : Row) : Five := (p ^^ odd x,x)
def near (x y : Row) := decide (d4 x y≤1)

set_option maxHeartbeats 1000000 in
theorem all_lanes : ∀ x y, (∀ i, lane x i=lane y i) → x=y := by decide +kernel

theorem unwind (p : Bool) (x : Row) : point (p ^^ odd x) x=(p,x) := by
  simp [point]

set_option maxHeartbeats 1000000 in
theorem at_most_one : ∀ p q x y, d5 (point p x) (point q y)≤1 ↔
    (if p=q then x=y else near x y=true) := by decide +kernel

def ball (y : Row) := univ.filter fun x => near x y=true

set_option maxHeartbeats 1000000 in
theorem five_points : ∀ y, (ball y).card=5 := by decide +kernel

def shift (a x : Row) : Row := ⟨(a.val ^^^ x.val)%16, Nat.mod_lt _ (by decide)⟩
theorem cancel : ∀ a x, shift a (shift a x)=x := by decide +kernel
theorem self : ∀ a, shift a a=0 := by decide +kernel
theorem origin : ∀ a, shift a 0=a := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem carries : ∀ a x y, near (shift a x) (shift a y)=near x y := by decide +kernel

#print axioms all_lanes
#print axioms unwind
#print axioms at_most_one
#print axioms five_points
#print axioms cancel
#print axioms self
#print axioms origin
#print axioms carries
end Revise
