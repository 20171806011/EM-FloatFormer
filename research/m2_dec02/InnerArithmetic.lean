import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

open Finset

namespace M2Inner

def scale : Nat := 10 ^ 18
def mesh : Nat := 384
def normalization : Nat := 398942280401432677

/-- All rounding of a normalized nonnegative rational is toward zero. -/
def scaledFloor (q : ℚ) : Nat := ⌊(scale : ℚ) * q⌋₊

def polynomial (z : ℚ) : ℚ :=
  ∑ i ∈ range 10, (-1 : ℚ) ^ i * (z ^ i / i.factorial)

def squareDown : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => squareDown n (a * a / scale)

def lowerExp (y : ℚ) : Nat := squareDown 8 (scaledFloor (polynomial (y / 256)))

def baseAt (k : Nat) : Nat := lowerExp ((k : ℚ) ^ 2 / (2 * (mesh : ℚ) ^ 2))

def gaussianBase (start count : Nat) : List Nat :=
  (List.range count).map fun j => baseAt (start + j)

/-- The list contains the positive grid indices; the initial sum already
    contains the left endpoint. The last term has trapezoidal weight one. -/
def accumulate (ratio curr acc : Nat) : List Nat → Nat
  | [] => acc
  | g :: rest =>
    let next := curr * ratio / scale
    let term := 2 * g * next * scale / (scale ^ 2 + next ^ 2)
    accumulate ratio next (acc + (if rest.isEmpty then term else 2 * term)) rest

def twiceTrapezoid (base : List Nat) (r : ℚ) : Nat :=
  accumulate (lowerExp (r / (2 * mesh))) scale scale base

def integrandError (r : ℚ) : ℚ :=
  8 / (12 * (mesh : ℚ) ^ 2) * (1 + r + r ^ 2 / 4)

def correctedSum (base : List Nat) (r : ℚ) : ℚ :=
  (twiceTrapezoid base r : ℚ) / (2 * mesh * scale) - integrandError r

def lowerNode (base : List Nat) (r : ℚ) : Nat :=
  let prefactor := (lowerExp (r ^ 2 / 8) : ℚ) / scale
  scaledFloor (prefactor * ((normalization : ℚ) / scale) * correctedSum base r)

def audit (base : List Nat) (offset : Nat) (eta step : ℚ) (factor : Nat) :
    List Nat → Bool
  | [] => true
  | h :: hs =>
    decide (h * factor ≤ lowerNode base (eta + (offset : ℚ) * step)) &&
      audit base (offset + 1) eta step factor hs

theorem audit_append (base xs ys : List Nat) (offset : Nat) (eta step : ℚ) (factor : Nat) :
    audit base offset eta step factor (xs ++ ys) =
      (audit base offset eta step factor xs &&
        audit base (offset + xs.length) eta step factor ys) := by
  induction xs generalizing offset with
  | nil => simp [audit]
  | cons h rest ih =>
    simp [audit, ih, Bool.and_assoc, Nat.add_left_comm, Nat.add_comm]

theorem join_audits (base xs ys : List Nat) (offset next : Nat) (eta step : ℚ) (factor : Nat)
    (hlen : offset + xs.length = next) (hx : audit base offset eta step factor xs = true)
    (hy : audit base next eta step factor ys = true) :
    audit base offset eta step factor (xs ++ ys) = true := by
  rw [audit_append, hlen, hx, hy]
  rfl

theorem gaussianBase_add (start m n : Nat) :
    gaussianBase start (m + n) = gaussianBase start m ++ gaussianBase (start + m) n := by
  simp only [gaussianBase, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact congrArg baseAt (Nat.add_assoc start m j).symm

#print axioms audit_append
#print axioms join_audits
#print axioms gaussianBase_add

end M2Inner
