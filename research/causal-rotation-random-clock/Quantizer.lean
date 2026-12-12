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

/-! Finite martingale rows, simultaneous accuracy and the actual lift.
The filtration may include all previously observed private draws. -/
namespace Quantizer

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem row_eq (x p : ℝ) (b : Bool) :
    (x + bit b - p)^2 = (x-p)^2 + (2*(x-p)+1)*bit b := by
  cases b <;> simp [bit]; ring

theorem row_cost {H : Type} (s : Finset H) (w : H → ℝ) (b : H → Bool)
    (x p : ℝ) (pos : ∀ h, 0 ≤ w h)
    (balance : (∑ h ∈ s, w h * bit (b h)) = (∑ h ∈ s, w h) * p) :
    (∑ h ∈ s, w h * (x + bit (b h) - p)^2) ≤
      (∑ h ∈ s, w h) * (x^2 + 1/4) := by
  calc
    _ = ∑ h ∈ s, (w h * (x-p)^2 + (2*(x-p)+1)*(w h * bit (b h))) := by
      apply sum_congr rfl
      intro h _
      rw [row_eq]
      ring
    _ = (∑ h ∈ s, w h) * (x^2 + p*(1-p)) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,balance]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun h _ => pos h))
      nlinarith [sq_nonneg (p - 1/2)]

variable {H M : Type} [Fintype H] [Fintype M] [DecidableEq M]

theorem step (w : H → ℝ) (b : H → Bool) (label : H → M)
    (prev q : M → ℝ) (x y : H → ℝ)
    (pos : ∀ h, 0 ≤ w h) (law : ∑ h, w h = 1)
    (before : ∀ h, x h = prev (label h))
    (after : ∀ h, y h = x h + bit (b h) - q (label h))
    (balance : ∀ m, (∑ h with label h = m, w h * bit (b h)) =
      (∑ h with label h = m, w h) * q m) :
    (∑ h, w h * (y h)^2) ≤ (∑ h, w h * (x h)^2) + 1/4 := by
  have t : (∑ h, w h * (y h)^2) ≤ ∑ h, w h * ((x h)^2 + 1/4) := by
    rw [← sum_fiberwise univ label,← sum_fiberwise univ label
      (fun h => w h * ((x h)^2 + 1/4))]
    apply sum_le_sum
    intro m _
    have c := row_cost (univ.filter (fun h => label h = m)) w b (prev m) (q m)
      pos (balance m)
    refine le_trans ?_ (c.trans ?_)
    · apply sum_le_sum
      intro h hh
      rw [after,before,(mem_filter.mp hh).2]
    · rw [sum_mul]
      apply sum_le_sum
      intro h hh
      rw [before,(mem_filter.mp hh).2]
  simpa only [mul_add,sum_add_distrib,← sum_mul,law,one_mul] using t

/-- Each conditional row may depend on the full past.  No independence
of the resulting roundoff errors is assumed. -/
theorem predictable (T : ℕ) (w : H → ℝ) (b : ℕ → H → Bool) (label : ℕ → H → M)
    (prev q : ℕ → M → ℝ) (x : ℕ → H → ℝ)
    (pos : ∀ h, 0 ≤ w h) (law : ∑ h, w h = 1) (start : ∀ h, x 0 h = 0)
    (before : ∀ t < T, ∀ h, x t h = prev t (label t h))
    (after : ∀ t < T, ∀ h, x (t+1) h = x t h + bit (b t h) - q t (label t h))
    (balance : ∀ t < T, ∀ m, (∑ h with label t h = m, w h * bit (b t h)) =
      (∑ h with label t h = m, w h) * q t m) :
    (∑ h, w h * x T h^2) ≤ (T:ℝ)/4 := by
  induction T with
  | zero => simp [start]
  | succ t ih =>
    have a := ih (fun i hi => before i (by omega)) (fun i hi => after i (by omega))
      (fun i hi => balance i (by omega))
    have h := step w (b t) (label t) (prev t) (q t) (x t) (x (t+1))
      pos law (before t (by omega)) (after t (by omega)) (balance t (by omega))
    push_cast
    linarith

/-- Simultaneous accuracy, allowing a deterministic bias of at most
one mesh per coordinate over the entire load. -/
theorem both (w x y : H → ℝ) (fail : Finset H) {T : ℝ}
    (pos : ∀ h, 0 ≤ w h) (ht : 0 < T)
    (ex : ∑ h, w h * (x h)^2 ≤ T/4) (ey : ∑ h, w h * (y h)^2 ≤ T/4)
    (bad : ∀ h ∈ fail, 81*T ≤ (x h)^2 + (y h)^2) :
    (∑ h ∈ fail, w h) < 1/100 := by
  have h1 : (∑ h ∈ fail, w h) * (81*T) ≤ T/2 := by
    rw [sum_mul]
    calc
      _ ≤ ∑ h ∈ fail, w h * ((x h)^2 + (y h)^2) :=
        sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (bad h hh) (pos h))
      _ ≤ ∑ h, w h * ((x h)^2 + (y h)^2) := sum_le_univ_sum_of_nonneg
        (fun h => mul_nonneg (pos h) (by positivity))
      _ ≤ _ := by simp only [mul_add,sum_add_distrib]; linarith
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith

/-- Bernoulli probabilities on a finite seed grid. -/
theorem finite_coin {f D : ℝ} (lo : 0 ≤ f) (hi : f ≤ 1) (hd : 0 < D) :
    0 ≤ (⌊D*f⌋:ℝ)/D ∧ (⌊D*f⌋:ℝ)/D ≤ 1 ∧
    |(⌊D*f⌋:ℝ)/D - f| ≤ 1/D := by
  have a := Int.floor_le (D*f)
  have b := Int.lt_floor_add_one (D*f)
  have n : 0 ≤ (⌊D*f⌋:ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hd.le lo)
  refine ⟨div_nonneg n hd.le,(div_le_iff₀ hd).mpr (by nlinarith),?_⟩
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

def register (P : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => (register P xs + x) % P

theorem residue (P : ℤ) (xs : List ℤ) :
    register P xs = xs.sum % P := by
  induction xs with
  | nil => simp [register]
  | cons x xs ih =>
    rw [register,ih,Int.emod_add_emod,List.sum_cons,add_comm]

def phase (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (phase T n + 1) % T

theorem charged_index (T n : ℕ) : phase T n = n % T := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [phase,ih,Nat.mod_add_mod]

theorem address {T n : ℕ} (h : n < T) : phase T n + 1 = n+1 := by
  rw [charged_index,Nat.mod_eq_of_lt h]

def lift (h : ℝ) (P r : ℤ) (t : ℝ) : ℝ :=
  h * ((r:ℝ) + P * (⌊(t-h*r)/(h*P)+1/2⌋:ℝ))

theorem strict_period {σ ε h : ℝ} (hh : 0 < h) :
    2*(σ+ε) < h*((⌊2*(σ+ε)/h⌋:ℝ)+1) := by
  rw [mul_comm h]
  exact (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)

/-- The actual nearest-lift rule uses a strict period even for closed endpoints. -/
theorem decode {h σ ε z ξ : ℝ} (P r : ℤ)
    (positive : 0 < h*(P:ℝ)) (sep : 2*(σ+ε) < h*P)
    (noise : |ξ| ≤ σ) (ok : |h*r-z| ≤ ε) :
    lift h P (r%P) (z+ξ) = h*r := by
  have div : ((r%P:ℤ):ℝ) + (P:ℝ)*((r/P:ℤ):ℝ) = r := by
    exact_mod_cast Int.emod_add_mul_ediv r P
  have m := congrArg (h * ·) div
  have e : ⌊((z+ξ)-h*(r%P:ℤ))/(h*P)+1/2⌋ = r/P := by
    apply Int.floor_eq_iff.mpr
    constructor
    · rw [← sub_le_iff_le_add,le_div_iff₀ positive]
      nlinarith only [m,sep,(abs_le.mp noise).1,(abs_le.mp ok).2]
    · rw [← lt_sub_iff_add_lt,div_lt_iff₀ positive]
      nlinarith only [m,sep,(abs_le.mp noise).2,(abs_le.mp ok).1]
  unfold lift
  rw [e,div]

end Quantizer
end RandomClock

#print axioms RandomClock.Quantizer.row_eq
#print axioms RandomClock.Quantizer.row_cost
#print axioms RandomClock.Quantizer.step
#print axioms RandomClock.Quantizer.predictable
#print axioms RandomClock.Quantizer.both
#print axioms RandomClock.Quantizer.finite_coin
#print axioms RandomClock.Quantizer.residue
#print axioms RandomClock.Quantizer.charged_index
#print axioms RandomClock.Quantizer.address
#print axioms RandomClock.Quantizer.strict_period
#print axioms RandomClock.Quantizer.decode
