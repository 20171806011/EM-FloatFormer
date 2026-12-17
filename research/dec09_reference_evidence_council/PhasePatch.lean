import Std
namespace PhasePatch

def relative (m : Int) (x : Nat → Int) (i j : Nat) : Int := (x i - x j) % m

def shift (x : Nat → Int) (c : Int) (i : Nat) : Int := x i + c

def reset (x : Nat → Int) (j : Nat) (c : Int) (i : Nat) : Int :=
  if i = j then c else x i

def increment (x : Nat → Int) (j : Nat) (d : Int) (i : Nat) : Int :=
  x i + (if i = j then d else 0)

theorem shifted_relative (m : Int) (x : Nat → Int) (c : Int) (i j : Nat) :
    relative m (shift x c) i j = relative m x i j := by
  unfold relative shift
  congr 1
  omega

theorem increment_commutes (x : Nat → Int) (target : Nat) (c d : Int) :
    increment (shift x c) target d = shift (increment x target d) c := by
  funext i
  simp only [increment, shift]
  omega

theorem congruent_add (m x y u v : Int)
    (h : x % m = y % m) (k : u % m = v % m) :
    (x+u) % m = (y+v) % m := by
  rw [Int.add_emod, Int.add_emod y v, h, k]

theorem rebase (m a b : Int) : ((a-b)%m + b%m)%m = a%m := by
  rw [← Int.add_emod, Int.sub_add_cancel]

theorem reset_observes_unchanged (m c : Int) (x : Nat → Int) (j k : Nat)
    (hne : k ≠ j) : (relative m (reset x j c) k j + c%m)%m = x k % m := by
  simp [relative, reset, hne, rebase]

theorem relative_and_known_reference (m : Int) (x y : Nat → Int) (k : Nat)
    (href : x k % m = y k % m)
    (hrel : ∀ i, relative m x i k = relative m y i k) :
    ∀ i, x i % m = y i % m := by
  intro i
  have h := hrel i
  unfold relative at h
  rw [← rebase m (x i) (x k), ← rebase m (y i) (y k), h, href]

theorem reset_breaks_gauge (m : Int) (hm : 1 < m) (j k : Nat) (hne : k ≠ j) :
    (∀ i l, relative m (fun _ => 0) i l = relative m (fun _ => 1) i l) ∧
    relative m (reset (fun _ => 0) j 0) k j ≠
      relative m (reset (fun _ => 1) j 0) k j := by
  constructor
  · intro i l
    simp [relative]
  · simp [relative, reset, hne, Int.emod_eq_of_lt (by omega : 0 ≤ (1:Int)) hm,
      Int.emod_eq_of_lt (by omega : 0 ≤ (0:Int)) (by omega : 0 < m)]

def cross (m old fresh delta : Int) : Int := (fresh+delta-old)%m

theorem unknown_clock_offset (m old fresh : Int) (hm : 1 < m) :
    ∃ d₀ d₁, cross m old fresh d₀ ≠ cross m old fresh d₁ := by
  refine ⟨old-fresh, old-fresh+1, ?_⟩
  unfold cross
  have h0 : fresh+(old-fresh)-old = 0 := by omega
  have h1 : fresh+(old-fresh+1)-old = 1 := by omega
  rw [h0,h1,Int.emod_eq_of_lt (by omega : 0 ≤ (0:Int)) (by omega : 0 < m),
    Int.emod_eq_of_lt (by omega : 0 ≤ (1:Int)) hm]
  omega

theorem unknown_same_clock_cancels (m a b d : Int) : (a+d-(b+d))%m = (a-b)%m := by
  congr 1
  omega

theorem bits_example : (256^2 : Nat) = 2^16 ∧ (256^3 : Nat) = 2^24 := by decide

#print axioms shifted_relative
#print axioms increment_commutes
#print axioms congruent_add
#print axioms rebase
#print axioms reset_observes_unchanged
#print axioms relative_and_known_reference
#print axioms reset_breaks_gauge
#print axioms unknown_clock_offset
#print axioms unknown_same_clock_cancels
#print axioms bits_example
end PhasePatch
