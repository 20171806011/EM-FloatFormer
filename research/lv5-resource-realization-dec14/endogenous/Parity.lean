import Cyclic
/- A common proper-subset experiment cannot distinguish the two worlds:
   flip an unmeasured sector to pair witnesses across parity classes. -/
namespace Steering
set_option maxHeartbeats 1200000

def parity : List Bool → Bool
  | [] => false
  | x::xs => Bool.xor x (parity xs)

def flipAt : Nat → List Bool → List Bool
  | _,[] => []
  | 0,x::xs => (!x)::xs
  | i+1,x::xs => x::flipAt i xs

theorem flip_len (xs : List Bool) (i : Nat) :
    (flipAt i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [flipAt]
  | cons x xs ih => cases i <;> simp [flipAt,ih]

theorem flip_twice (xs : List Bool) (i : Nat) :
    flipAt i (flipAt i xs)=xs := by
  induction xs generalizing i with
  | nil => simp [flipAt]
  | cons x xs ih => cases i <;> simp [flipAt,ih]

theorem flip_parity (xs : List Bool) (i : Nat) (hi : i<xs.length) :
    parity (flipAt i xs)= !(parity xs) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [flipAt,parity]
      cases x <;> cases parity xs <;> decide
    | succ i =>
      simp only [parity,flipAt]
      rw [ih i (by simp at hi;omega)]
      cases x <;> cases parity xs <;> decide

theorem flip_other (xs : List Bool) (i j : Nat) (hn : j≠i) :
    (flipAt i xs)[j]?=xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [flipAt]
  | cons x xs ih =>
    cases i <;> cases j
    · contradiction
    · simp [flipAt]
    · simp [flipAt]
    · simpa [flipAt] using ih _ _ (by omega)

theorem parity_fibers (xs : List Bool) (seen : List Nat) (i : Nat)
    (hi : i<xs.length) (hn : i∉seen) :
    ∃ ys : List Bool, ys.length = xs.length ∧ parity ys = !(parity xs) ∧
      flipAt i ys=xs ∧ ∀ j ∈ seen, ys[j]?=xs[j]? := by
  refine ⟨flipAt i xs,flip_len xs i,flip_parity xs i hi,flip_twice xs i,?_⟩
  intro j hj
  exact flip_other xs i j (by intro h;rw [h] at hj;exact hn hj)

theorem all_closed_even (xs : List Bool) (hx : ∀ x ∈ xs, x=false) :
    parity xs=false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity,hx x (by simp),ih (fun y hy => hx y (by simp [hy]))]
    decide

theorem threeSectorStrict : (3:Nat)^3 < 2^8 := by decide +kernel

end Steering
