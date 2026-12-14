import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The density of a completed tape, and the quadratic-forecast identity.
Each internal score may depend arbitrarily on all earlier signs. -/
noncomputable section
namespace Packet
open Finset
open scoped Classical
variable {Ω Q : Type} [Fintype Ω] [Fintype Q]

def density (z : Ω → Q → ℝ) (c : Q → ℝ) (ω : Ω) :=
  1 + ∑ i, c i * z ω i

theorem marginal (z : Ω → Q → ℝ) (c : Q → ℝ) (w : Ω → ℝ)
    (hw : ∑ ω, w ω = 1) (hz : ∀ i, ∑ ω, w ω * z ω i = 0) :
    ∑ ω, w ω * density z c ω = 1 := by
  simp only [density, mul_add, mul_one, sum_add_distrib, hw, mul_sum]
  rw [sum_comm]
  suffices ∀ i, (∑ ω, w ω * (c i * z ω i)) = 0 by simp [this]
  intro i
  calc
    _ = c i * ∑ ω, w ω * z ω i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
    _ = 0 := by rw [hz,mul_zero]

theorem posterior (z : Ω → Q → ℝ) (c : Q → ℝ) (w : Ω → ℝ) (q : Q)
    (hz : ∑ ω, w ω * z ω q = 0)
    (hzz : ∀ i, ∑ ω, w ω * z ω q * z ω i = if i = q then 1 else 0) :
    ∑ ω, w ω * z ω q * density z c ω = c q := by
  simp only [density, mul_add, mul_one, sum_add_distrib, hz, zero_add, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i, c i * ∑ ω, w ω * z ω q * z ω i := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
    _ = c q := by simp [hzz]

theorem forecast (z : Ω → Q → ℝ) (c : Q → ℝ) (w : Ω → ℝ) (q : Q) (f : ℝ)
    (hw : ∑ ω, w ω = 1) (hz : ∀ i, ∑ ω, w ω * z ω i = 0)
    (hzz : ∀ i, ∑ ω, w ω * z ω q * z ω i = if i = q then 1 else 0)
    (hunit : ∀ ω, z ω q ^ 2 = 1) :
    ∑ ω, w ω * density z c ω * (f - z ω q)^2 =
      1 - (c q)^2 + (f - c q)^2 := by
  calc
    _ = ∑ ω, ((f^2+1) * (w ω * density z c ω) -
               (2*f) * (w ω * z ω q * density z c ω)) := by
      apply sum_congr rfl
      intro ω _
      rw [sub_sq, hunit]
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, marginal z c w hw hz,
        posterior z c w q (hz q) hzz]
      ring

/-! Lockstep pair of predictable signed coefficient trees.  The left and right
predictors' state histories need not be equal on a common sign tape. -/
inductive Tape where
  | leaf (f : ℝ)
  | step (b d : ℝ) (neg pos : Tape)

namespace Tape

def risk (c : ℝ) : Tape → ℝ
  | .leaf f => 1 - c^2 + (f-c)^2
  | .step b _ l r => (risk (c-b) l + risk (c+b) r)/2

def estimateError (c : ℝ) : Tape → ℝ
  | .leaf f => (f-c)^2
  | .step b _ l r => (estimateError (c-b) l + estimateError (c+b) r)/2

def idealError (c : ℝ) : Tape → ℝ
  | .leaf f => (f-c)^2
  | .step _ d l r => (idealError (c-d) l + idealError (c+d) r)/2

def energy (f : ℝ → ℝ → ℝ) : Tape → ℝ
  | .leaf _ => 0
  | .step b d l r => f b d + (energy f l + energy f r)/2

theorem risk_identity (t : Tape) (c : ℝ) :
    risk c t = 1 - c^2 - energy (fun b _ => b^2) t + estimateError c t := by
  induction t generalizing c with
  | leaf f => simp [risk, energy, estimateError]
  | step b d l r hl hr =>
    rw [risk, hl, hr, energy, estimateError]; ring

def delta (c : ℝ) : Tape → ℝ
  | .leaf _ => c^2
  | .step b d l r => (delta (c-(b-d)) l + delta (c+(b-d)) r)/2

theorem isometry (t : Tape) (c : ℝ) :
    delta c t = c^2 + energy (fun b d => (b-d)^2) t := by
  induction t generalizing c with
  | leaf f => simp [delta,energy]
  | step b d l r hl hr => rw [delta, hl, hr, energy]; ring

theorem completion_square (u v : ℝ) :
    (u+v)^2 ≤ (25/8:ℝ)*u^2 + (25/17:ℝ)*v^2 := by
  nlinarith [sq_nonneg (17*u - 8*v)]

theorem decoder_stability (t : Tape) (x y : ℝ) :
    idealError y t ≤ 25/8 * estimateError x t + 25/17 * delta (x-y) t := by
  induction t generalizing x y with
  | leaf f =>
    simp only [idealError, estimateError, delta]
    have hh := completion_square (f-x) (x-y)
    rw [show f-x+(x-y) = f-y by ring] at hh
    exact hh
  | step b d l r hl hr =>
    rw [idealError, estimateError, delta,
      show x-y-(b-d) = x-b-(y-d) by ring, show x-y+(b-d) = x+b-(y+d) by ring]
    linarith [hl (x-b) (y-d),hr (x+b) (y+d)]

theorem regret (t : Tape)
    (h : energy (fun b d => (b-d)^2) t ≤
          17/8 * (energy (fun _ d => d^2) t - energy (fun b _ => b^2) t)) :
    idealError 0 t ≤ 25/8 * (risk 0 t - (1 - energy (fun _ d => d^2) t)) := by
  have hh := decoder_stability t 0 0
  rw [isometry,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh
  rw [risk_identity, zero_pow (by decide : (2:ℕ) ≠ 0)]
  linarith

end Tape
end Packet
