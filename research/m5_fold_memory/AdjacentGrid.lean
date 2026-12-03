import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact coordinate risk on the original finite mesh. The posterior mean
can be a half tick; decisions range over all real numbers. -/
noncomputable section
namespace M5.AdjacentGrid
open Finset

def S (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range n, f i

theorem split_sum (n a b : ℕ) (h : a+b=n) (f : ℕ → ℝ) :
    S n f = S a f + S b (fun i => f (a+i)) := by
  subst n
  exact sum_range_add f a b

def loss (d : ℕ → ℝ) (y i : ℕ) : ℝ := (d y - (i:ℝ))^2

/-- Four source sums. For each true tick i in a sheet of size n, the two
possible reports differ by l ticks. Loss and estimates use tick units. -/
def raw (n l : ℕ) (d : ℕ → ℝ) : ℝ :=
  S n (fun i => loss d i i) + S n (fun i => loss d (l+i) i) +
  S n (fun i => loss d (n+i) i) + S n (fun i => loss d (n+l+i) i)

def blocks (p l : ℕ) (d : ℕ → ℝ) : ℝ :=
  S l (fun i => loss d i i) +
  S p (fun i => loss d (l+i) (l+i) + loss d (l+i) i) +
  S l (fun i => loss d (p+l+i) (p+i) + loss d (p+l+i) i) +
  S p (fun i => loss d (p+l+l+i) (l+i) + loss d (p+l+l+i) i) +
  S l (fun i => loss d (p+l+p+l+i) (p+i))

theorem source_blocks (p l : ℕ) (d : ℕ → ℝ) : raw (p+l) l d = blocks p l d := by
  unfold raw
  rw [split_sum _ l p (Nat.add_comm l p) (fun i => loss d i i),
      split_sum _ p l rfl (fun i => loss d (l+i) i),
      split_sum _ l p (Nat.add_comm l p) (fun i => loss d (p+l+i) i),
      split_sum _ p l rfl (fun i => loss d (p+l+l+i) i)]
  unfold blocks S
  simp only [sum_add_distrib, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  ac_rfl

def center (p l y : ℕ) : ℝ :=
  if y < l then y
  else if y < p+l then (y:ℝ)-(l:ℝ)/2
  else if y < p+l+l then (y:ℝ)-(p+l : ℕ)+(p:ℝ)/2
  else if y < p+l+p+l then (y:ℝ)-(p+l : ℕ)-(l:ℝ)/2
  else (y:ℝ)-(p+l+l : ℕ)

def floorSum (p l : ℕ) : ℝ := (p:ℝ)*l^2 + (l:ℝ)*p^2/2

theorem pair_floor (d : ℕ → ℝ) (y k i : ℕ) :
    (k:ℝ)^2/2 ≤ loss d y (k+i) + loss d y i := by
  simp only [loss, Nat.cast_add]
  nlinarith [sq_nonneg (2*d y-k-2*i)]

theorem source_lower (p l : ℕ) (d : ℕ → ℝ) : floorSum p l ≤ raw (p+l) l d := by
  rw [source_blocks]
  have nonneg (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
      0 ≤ S n f := sum_nonneg (fun i _ => hf i)
  have lb (n k : ℕ) (y : ℕ → ℕ) :
      (n:ℝ)*k^2/2 ≤ S n (fun i => loss d (y i) (k+i) + loss d (y i) i) := by
    have z := sum_le_sum (s := range n) (fun i _ => pair_floor d (y i) k i)
    simpa [S, ← mul_div_assoc] using z
  have h0 := nonneg l (fun i => loss d i i) (fun i => sq_nonneg _)
  have h1 := lb p l (fun i => l+i)
  have h2 := lb l p (fun i => p+l+i)
  have h3 := lb p l (fun i => p+l+l+i)
  have h4 := nonneg l (fun i => loss d (p+l+p+l+i) (p+i)) (fun i => sq_nonneg _)
  unfold blocks floorSum
  linarith

theorem source_attains (p l : ℕ) : raw (p+l) l (center p l) = floorSum p l := by
  rw [source_blocks]
  have const_sum (n : ℕ) (f : ℕ → ℝ) (v : ℝ) (h : ∀ i, i<n → f i=v) :
      S n f = n*v := by
    unfold S
    calc
      _ = ∑ _i ∈ range n, v := sum_congr rfl (fun i hi => h i (mem_range.mp hi))
      _ = _ := by simp
  have one (i : ℕ) (hi : i<l) : loss (center p l) i i = 0 := by
    simp [loss, center, hi]
  have two (i : ℕ) (hi : i<p) :
      loss (center p l) (l+i) (l+i) + loss (center p l) (l+i) i = (l:ℝ)^2/2 := by
    simp [loss, center, show ¬ l+i<l by omega, show l+i<p+l by omega]
    ring
  have three (i : ℕ) (hi : i<l) :
      loss (center p l) (p+l+i) (p+i) + loss (center p l) (p+l+i) i = (p:ℝ)^2/2 := by
    simp [loss, center, show ¬ p+l+i<l by omega, show ¬ p+l+i<p+l by omega,
      show p+l+i<p+l+l by omega]
    ring
  have four (i : ℕ) (hi : i<p) :
      loss (center p l) (p+l+l+i) (l+i) + loss (center p l) (p+l+l+i) i = (l:ℝ)^2/2 := by
    simp [loss, center, show ¬ p+l+l+i<l by omega, show ¬ p+l+l+i<p+l by omega,
      show ¬ p+l+l+i<p+l+l by omega, show p+l+l+i<p+l+p+l by omega]
    ring
  have five (i : ℕ) (hi : i<l) : loss (center p l) (p+l+p+l+i) (p+i) = 0 := by
    simp [loss, center, show ¬ p+l+p+l+i<l by omega, show ¬ p+l+p+l+i<p+l by omega,
      show ¬ p+l+p+l+i<p+l+l by omega, show ¬ p+l+p+l+i<p+l+p+l by omega]
    ring
  unfold blocks floorSum
  rw [const_sum _ _ _ one, const_sum _ _ _ two, const_sum _ _ _ three,
    const_sum _ _ _ four, const_sum _ _ _ five]
  ring

/-- The probability weight is 1/(4N), and conversion from tick-square loss
to unit-coordinate square loss contributes a further factor N⁻². -/
def mse (N h : ℕ) (d : ℕ → ℝ) : ℝ := raw N (2*h) d / (4*(N:ℝ)^3)

theorem exact_coordinate_mse (N h : ℕ) (hN : 0 < N) (hs : 2*h ≤ N) :
    let s : ℝ := (h:ℝ)/N
    mse N h (center (N-2*h) (2*h)) = (1-2*s)*s^2+s*(1-2*s)^2/4 ∧
      ∀ d, (1-2*s)*s^2+s*(1-2*s)^2/4 ≤ mse N h d := by
  dsimp only
  have splitN : N-2*h+2*h = N := Nat.sub_add_cancel hs
  have hn : (N:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  have calcFloor : floorSum (N-2*h) (2*h) / (4*(N:ℝ)^3) =
      (1-2*((h:ℝ)/N))*((h:ℝ)/N)^2 + ((h:ℝ)/N)*(1-2*((h:ℝ)/N))^2/4 := by
    simp only [floorSum, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [← calcFloor]
  constructor
  · unfold mse
    rw [← source_attains, splitN]
  · intro d
    unfold mse
    have lb := source_lower (N-2*h) (2*h) d
    rw [splitN] at lb
    apply div_le_div_of_nonneg_right lb
    positivity

#print axioms split_sum
#print axioms source_blocks
#print axioms pair_floor
#print axioms source_lower
#print axioms source_attains
#print axioms exact_coordinate_mse
end M5.AdjacentGrid
