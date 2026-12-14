import Cut
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Every coordinate toggled in a comparison may contribute a likelihood
   penalty, but no more than the number of times read along the fixed path. -/
noncomputable section
namespace LateEvidence

open Finset

variable {X M Y I : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype Y]

theorem toggle_trace (l : X → ℝ) (x : X) (cost : I → ℝ) (flip : Finset I ≃ X)
    (h : ∀ S, l x * (∏ i ∈ S, cost i) ≤ l (flip S)) :
    l x * ∏ i, (1 + cost i) ≤ ∑ y, l y := by
  rw [prod_one_add,powerset_univ,mul_sum,← Equiv.sum_comp flip l]
  exact sum_le_sum fun S _ => h S

theorem spatial_budget [Nonempty X] [DecidableEq X]
    (h : Test X) (g : M → Y → Table X) (m : X → M)
    (L : M → X → Y → ℝ) (K s : ℝ)
    (hn : ∀ a x y, 0 ≤ L a x y) (hm : ∀ a x, ∑ y, L a x y = 1)
    (hk : 0 < K)
    (hoverlap : ∀ a x y, L a x y * K ≤ ∑ u, L a u y)
    (hs : 0 ≤ s)
    (hb : size X * s ≤ ∑ x, ∑ y, L (m x) x y * corr h (g (m x) y) x) :
    K * s^2 ≤ size M := by
  let F (x : X) (y : Y) := L (m x) x y
  let p (a : M) (y : Y) := (∑ u, L a u y) / K
  have hq : ∀ a y, 0 ≤ p a y :=
    fun _ _ => div_nonneg (sum_nonneg fun _ _ => hn _ _ _) hk.le
  have hL : ∀ x y, F x y ≤ p (m x) y :=
    fun _ _ => (le_div_iff₀ hk).mpr (hoverlap _ _ _)
  have hsum : ∑ a, ∑ y, p a y = size M * size X / K := by
    have gsum (a : M) : ∑ y, p a y = size X / K := by
      unfold p
      simp only [div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
      simp [size,hm]
    simp only [gsum,sum_const,card_univ,nsmul_eq_mul]
    exact (mul_div_assoc _ _ _).symm
  have hl := low_budget h g m F p (fun _ _ => hn _ _ _) (fun _ => (hm _ _).le) hq hL
  rw [hsum] at hl
  have hu := le_trans (pow_le_pow_left₀ (mul_nonneg (positive_size X).le hs) hb 2) hl
  rw [mul_pow, ←mul_div_assoc, le_div_iff₀ hk] at hu
  apply le_of_mul_le_mul_left _ (pow_pos (positive_size X) 2)
  linarith only [hu]

theorem likelihood_step (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1/2) (a b : Bool) :
    (if a then p else 1-p) * (p/(1-p)) ≤ (if b then p else 1-p) := by
  have ht : 0 < 1-p := by linarith
  rw [←mul_div_assoc, div_le_iff₀ ht]
  have ha : (if a then p else 1-p) ≤ 1-p := by split <;> linarith
  have hb : p ≤ (if b then p else 1-p) := by split <;> linarith
  exact (mul_le_mul_of_nonneg_right ha h0.le).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb ht.le)

theorem row_power (q u v : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hu : 0 ≤ u) (h : u*q ≤ v) (t : ℕ) (ht : 1 ≤ t) :
    u*q^t ≤ v := by
  have hc : q^t ≤ q := by
    simpa using pow_le_pow_of_le_one hq hq' ht
  exact (mul_le_mul_of_nonneg_left hc hu).trans h

/- Symmetrization: given any fixed nonzero decoding difference e,
   the private multiplier runs it through all nonzero symbols once. -/
theorem multiplier_cancellation {A : Type} [Fintype A] [DecidableEq X]
    (v : X) (w : A ≃ {x : X // x ≠ v}) (f : X → ℝ)
    (h : ∑ x, f x = 0) (hz : f v = 1) :
    ∑ a : A, f (w a) = -1 := by
  have hs : (∑ a : A, f (w a)) = ∑ x : {x : X // x ≠ v}, f x :=
    Equiv.sum_comp w (fun x => f x)
  rw [hs]
  rw [Fintype.sum_eq_add_sum_subtype_ne f v,hz] at h
  linarith only [h]

end LateEvidence

