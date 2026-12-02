import Std

/-! The discrete Stieltjes calculation underlying (S4), including an
atom at radius zero and an increasing nonnegative weight truncated at the
last radius. The real-variable limit is described in SHELL.md. -/
namespace M2ShellWeight
open Lean.Grind Std

section Algebra
variable {R : Type} [CommRing R]

def shellSum (weight prefixMass : Nat → R) : Nat → R
  | 0 => weight 0 * prefixMass 0
  | n+1 => shellSum weight prefixMass n +
      weight (n+1) * (prefixMass (n+1) - prefixMass n)

def prefixSum (weight prefixMass : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => prefixSum weight prefixMass n +
      (weight (n+1) - weight n) * prefixMass n

theorem summation_by_parts (w p : Nat → R) (n : Nat) :
    shellSum w p n = w n * p n - prefixSum w p n := by
  induction n with
  | zero => simp only [shellSum, prefixSum]; grind
  | succ n ih => simp only [shellSum, prefixSum, ih]; grind
end Algebra

section Order
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Integrated prefix errors, for the increasing part of the test weight. -/
theorem prefix_error (w p q : Nat → R) (e : R) (n : Nat)
    (hw : ∀ i, i < n → w i ≤ w (i+1))
    (hd : ∀ i, i ≤ n → p i - q i ≤ e) :
    prefixSum w p n - prefixSum w q n ≤ (w n - w 0)*e := by
  induction n with
  | zero => simp only [prefixSum]; grind
  | succ n ih =>
    have prior := ih (fun i hi => hw i (by omega)) (fun i hi => hd i (by omega))
    have step : 0 ≤ w (n+1)-w n := by have := hw n (by omega); grind
    have := OrderedRing.mul_le_mul_of_nonneg_left (hd n (by omega)) step
    simp only [prefixSum]
    grind

/-- The radius-zero atom needs no separate regularity assumption.
The coefficient 2*w_n-w_0 also accounts for the terminal cutoff. -/
theorem shell_error_upper (w p q : Nat → R) (e : R) (n : Nat)
    (wn : 0 ≤ w n) (hw : ∀ i, i < n → w i ≤ w (i+1))
    (hd : ∀ i, i ≤ n → p i - q i ≤ e)
    (hd' : ∀ i, i ≤ n → q i - p i ≤ e) :
    shellSum w p n - shellSum w q n ≤ (2*w n - w 0)*e := by
  have hp := prefix_error w q p e n hw hd'
  have he := OrderedRing.mul_le_mul_of_nonneg_left (hd n (by omega)) wn
  rw [summation_by_parts, summation_by_parts]
  grind

theorem shell_error_two_sided (w p q : Nat → R) (e : R) (n : Nat)
    (wn : 0 ≤ w n) (hw : ∀ i, i < n → w i ≤ w (i+1))
    (hd : ∀ i, i ≤ n → p i - q i ≤ e)
    (hd' : ∀ i, i ≤ n → q i - p i ≤ e) :
    -((2*w n - w 0)*e) ≤ shellSum w p n - shellSum w q n ∧
    shellSum w p n - shellSum w q n ≤ (2*w n - w 0)*e := by
  have h := shell_error_upper w q p e n wn hw hd' hd
  constructor
  · grind
  · exact shell_error_upper w p q e n wn hw hd hd'
end Order

/-- Clearing positive denominators in k²d³ > 6J for the exact Python
enclosure, d=171/50 and k=16213/10000.  Kernel numeral evaluation. -/
theorem certified_margin :
    6 * 224317133072661453965919 * 10000^2 * 50^3 <
    16213^2 * 171^3 * 12800000000000000000000 := by decide

#print axioms summation_by_parts
#print axioms prefix_error
#print axioms shell_error_upper
#print axioms shell_error_two_sided
#print axioms certified_margin
end M2ShellWeight
