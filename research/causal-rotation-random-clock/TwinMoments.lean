import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace RandomClock

/-! A finite sign experiment, using lists so duplicate displacements
still carry independent signs. No limit theorem or RNG is involved. -/
namespace Twins

def cube : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => cube n (fun s => (f (true :: s) + f (false :: s)) / 2)

def signedSum : List ℝ → List Bool → ℝ
  | [], _ => 0
  | _::_, [] => 0
  | a::xs, s::ss => signedSum xs ss + if s then a else -a

def energy : List ℝ → ℝ
  | [] => 0
  | a::xs => energy xs + a^2

def flip (m : ℕ → Bool) : List Bool → List Bool
  | [] => []
  | b::bs => (if m 0 then !b else b) :: flip (fun i => m (i+1)) bs

theorem flip_length (m : ℕ → Bool) (s : List Bool) :
    (flip m s).length = s.length := by
  induction s generalizing m <;> simp [flip, *]

theorem monotone (n : ℕ) (f g : List Bool → ℝ)
    (le : ∀ s, s.length = n → f s ≤ g s) : cube n f ≤ cube n g := by
  induction n generalizing f g with
  | zero => exact le [] rfl
  | succ n ih =>
    apply ih
    intro s hs
    have a := le (true::s) (by simp [hs])
    have b := le (false::s) (by simp [hs])
    linarith

theorem congr (n : ℕ) (f g : List Bool → ℝ)
    (eq : ∀ s, s.length = n → f s = g s) : cube n f = cube n g :=
  le_antisymm (monotone n f g (fun s h => (eq s h).le))
    (monotone n g f (fun s h => (eq s h).ge))

theorem add (n : ℕ) (f g : List Bool → ℝ) :
    cube n (fun s => f s + g s) = cube n f + cube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cube]
    rw [← ih]
    apply congr
    intros
    ring

theorem scale (n : ℕ) (a : ℝ) (f : List Bool → ℝ) :
    cube n (fun s => a * f s) = a * cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [cube]
    rw [← ih]
    apply congr
    intros
    ring

theorem const (n : ℕ) (a : ℝ) : cube n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cube, show (a+a)/2 = a by ring]
    exact ih

theorem flip_law (n : ℕ) (m : ℕ → Bool) (f : List Bool → ℝ) :
    cube n (fun s => f (flip m s)) = cube n f := by
  induction n generalizing m f with
  | zero => rfl
  | succ n ih =>
    simp only [cube, flip]
    rw [← ih (fun i => m (i+1)) (fun s => (f (true::s) + f (false::s))/2)]
    apply congr
    intro s _
    cases h : m 0 <;> simp [add_comm]

def hit (ok : List Bool → Bool) (s : List Bool) : ℝ := if ok s then 1 else 0
def loss (ok : List Bool → Bool) (m : ℕ → Bool) (s : List Bool) : ℝ :=
  if ok s && ok (flip m s) then 0 else 1

theorem loss_bound (n : ℕ) (m : ℕ → Bool) (ok : List Bool → Bool) :
    cube n (loss ok m) + 2 * cube n (hit ok) ≤ 2 := by
  have h := monotone n
      (fun s => loss ok m s + (hit ok s + hit ok (flip m s)))
      (fun _ => 2)
      (by
        intro s _
        unfold loss hit
        cases ok s <;> cases ok (flip m s) <;> norm_num)
  rw [add, add, flip_law, const] at h
  linarith

theorem paired (n : ℕ) (m : ℕ → Bool) (ok : List Bool → Bool)
    (many : 1/2 < cube n (hit ok)) :
    ∃ s, s.length = n ∧ ok s = true ∧ ok (flip m s) = true := by
  by_contra! bad
  have h := congr n (loss ok m) (fun _ => 1) (by
    intro s hlen
    unfold loss
    cases h : ok s
    · rfl
    · simp [bad s hlen h])
  rw [const] at h
  linarith [loss_bound n m ok]

theorem second (x : List ℝ) :
    cube x.length (fun s => signedSum x s ^ 2) = energy x := by
  induction x with
  | nil => simp [cube, signedSum, energy]
  | cons a xs ih =>
    simp only [List.length_cons, cube, signedSum, energy]
    have t : cube xs.length (fun s => signedSum xs s^2 + a^2) =
        energy xs + a^2 := by rw [add, ih, const]
    rw [← t]
    apply congr
    intro s _
    simp
    ring

theorem fourth (x : List ℝ) :
    cube x.length (fun s => signedSum x s ^ 4) ≤ 3 * energy x ^ 2 := by
  induction x with
  | nil => simp [cube, signedSum, energy]
  | cons a xs ih =>
    simp only [List.length_cons, cube, signedSum, energy]
    have t := congr xs.length
      (fun s => ((signedSum xs s + (if True then a else -a))^4 +
        (signedSum xs s + (if false then a else -a))^4)/2)
      (fun s => signedSum xs s^4 + (6*a^2 * signedSum xs s^2 + a^4))
      (by intro s _; simp; ring)
    rw [t, add, add, scale, second, const]
    nlinarith [sq_nonneg (a^2)]

theorem energy_nonneg (x : List ℝ) : 0 ≤ energy x := by
  induction x with
  | nil => exact le_rfl
  | cons a xs ih => exact add_nonneg ih (sq_nonneg _)

/-- The exceptional quarter is allowed arbitrary errors.  This polynomial
version of Cauchy uses the scale 4v, avoiding a square root. -/
theorem cut (v y e b : ℝ) (hv : 0 ≤ v) (exception : y^2 ≤ (2*e)^2 ∧ b = 0 ∨ b = 1) :
    8*v*y^2 ≤ 32*v*e^2 + (y^4 + 16*v^2*b) := by
  rcases exception with ⟨he,rfl⟩|rfl
  · nlinarith [mul_le_mul_of_nonneg_left he hv, sq_nonneg (y^2)]
  · nlinarith [sq_nonneg (y^2 - 4*v), mul_nonneg hv (sq_nonneg e)]

theorem axis (x : List ℝ) (e : ℝ) (ok : List Bool → Bool)
    (many : 7/8 < cube x.length (hit ok))
    (tested : ∀ s, s.length = x.length → ok s = true →
      ok (flip (fun _ => true) s) = true → |signedSum x s| ≤ 2*e) :
    energy x ≤ 32 * e^2 := by
  let m : ℕ → Bool := fun _ => true
  have hv := energy_nonneg x
  have h := monotone x.length
    (fun s => 8 * energy x * signedSum x s^2)
    (fun s => 32 * energy x * e^2 + (signedSum x s^4 + 16 * energy x^2 * loss ok m s))
    (by
      intro s hs
      apply cut _ _ _ _ hv
      unfold loss
      split
      · rename_i both
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
        have t := pow_le_pow_left₀ (abs_nonneg _) (tested s hs a b) 2
        rw [sq_abs] at t
        exact Or.inl ⟨t,rfl⟩
      · exact Or.inr rfl)
  rw [scale, second, add, const, add, scale] at h
  have small : cube x.length (loss ok m) ≤ 1/4 := by
    linarith [loss_bound x.length m ok]
  have a := mul_le_mul_of_nonneg_left small (sq_nonneg (energy x))
  have b := fourth x
  by_contra! big
  nlinarith [mul_lt_mul_of_pos_left big (show 0 < energy x by
    nlinarith [sq_nonneg e])]

theorem planar (x y : List ℝ) (e : ℝ) (ok : List Bool → Bool)
    (len : y.length = x.length) (many : 7/8 < cube x.length (hit ok))
    (tested : ∀ s, s.length = x.length → ok s = true →
      ok (flip (fun _ => true) s) = true →
      |signedSum x s| ≤ 2*e ∧ |signedSum y s| ≤ 2*e) :
    energy x + energy y ≤ 64 * e^2 := by
  have hx := axis x e ok many (fun s h a b => (tested s h a b).1)
  have hy := axis y e ok (len.symm ▸ many) (fun s h a b => (tested s (h.trans len) a b).2)
  linarith

theorem tallies {N k : ℝ} (hk : 0 < k) {e hscale : ℝ}
    (he : 0 < e) (scale_eq : hscale^2*k = 1024^2*e^2)
    (tooFar : N * (hscale/4)^2 ≤ 64*e^2) :
    N ≤ k/1024 := by
  apply le_of_mul_le_mul_right _ (show 0 < e^2 by positivity)
  nlinarith [congrArg (N * ·) scale_eq, mul_le_mul_of_nonneg_right tooFar hk.le]


theorem opposite (x : List ℝ) (s : List Bool) :
    signedSum x (flip (fun _ => true) s) = -signedSum x s := by
  induction x generalizing s with
  | nil => simp [signedSum]
  | cons a xs ih =>
    cases s with
    | nil => simp [flip,signedSum]
    | cons b bs =>
      cases b <;> simp [flip,signedSum,ih] <;> ring

theorem centered_difference (x : List ℝ) (s : List Bool) (a : ℝ) :
    (a + signedSum x s/2) - (a + signedSum x (flip (fun _ => true) s)/2) =
       signedSum x s := by
  rw [opposite]
  ring

/-- Turn closeness for successful pairs in the two centered coordinates
into a total bound for all the squared block magnitudes. -/
theorem twin_budget (x y : List ℝ) (e a b : ℝ) (ok : List Bool → Bool)
    (len : y.length = x.length) (many : 7/8 < cube x.length (hit ok))
    (tested : ∀ s t, s.length = x.length → t.length = x.length →
      ok s = true → ok t = true →
      |(a + signedSum x s/2) - (a + signedSum x t/2)| ≤ 2*e ∧
      |(b + signedSum y s/2) - (b + signedSum y t/2)| ≤ 2*e) :
    energy x + energy y ≤ 64*e^2 := by
  apply planar x y e ok len many
  intro s hs os ot
  have h := tested s (flip (fun _ => true) s) hs ((flip_length _ _).trans hs) os ot
  rwa [centered_difference, centered_difference] at h

theorem usable_fraction {failure cubes narrow removed : ℝ}
    (avg : failure ≤ 8/100) (sign : 1 - cubes ≤ 8*failure)
    (safety : narrow ≤ 1/1000)
    (discard : removed ≤ 8*(2/100000 + 3/10000)) :
    35/100 ≤ cubes - narrow - removed ∧
    3/4 * (cubes - narrow - removed) < (cubes - narrow - removed) - failure := by
  constructor <;> linarith

end Twins
end RandomClock

#print axioms RandomClock.Twins.flip_length
#print axioms RandomClock.Twins.monotone
#print axioms RandomClock.Twins.congr
#print axioms RandomClock.Twins.add
#print axioms RandomClock.Twins.scale
#print axioms RandomClock.Twins.const
#print axioms RandomClock.Twins.flip_law
#print axioms RandomClock.Twins.loss_bound
#print axioms RandomClock.Twins.paired
#print axioms RandomClock.Twins.second
#print axioms RandomClock.Twins.fourth
#print axioms RandomClock.Twins.energy_nonneg
#print axioms RandomClock.Twins.cut
#print axioms RandomClock.Twins.axis
#print axioms RandomClock.Twins.planar
#print axioms RandomClock.Twins.tallies
#print axioms RandomClock.Twins.opposite
#print axioms RandomClock.Twins.centered_difference
#print axioms RandomClock.Twins.twin_budget
#print axioms RandomClock.Twins.usable_fraction
