import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Query-pair transport for weighted source mass. In the geometric input
below b is the probability of the joint central noise event, w is the
distance divided by the noise-normalized action mismatch, and x=h². -/
open MeasureTheory
namespace M2Mass

noncomputable def weight (L σ : ℝ) (a : ℝ → ℝ) (t u : ℝ) : ℝ :=
  |t-u| / (4 + L*|a t-a u|/σ)

/-- From two output windows, the allowed F-coordinate has small diameter.
The four signed errors refer to two states and the very same observed pair. -/
theorem horizontal_width (t u w w' z z' f g h : ℝ)
    (e₁ : |z-t*w-f| ≤ h) (e₂ : |z-u*w-g| ≤ h)
    (e₃ : |z'-t*w'-f| ≤ h) (e₄ : |z'-u*w'-g| ≤ h) :
    |t-u| * |w-w'| ≤ 4*h := by
  rw [← abs_mul]
  rcases abs_le.mp e₁ with ⟨ha, hb⟩
  rcases abs_le.mp e₂ with ⟨hc, hd⟩
  rcases abs_le.mp e₃ with ⟨he, hf⟩
  rcases abs_le.mp e₄ with ⟨hg, hh⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- Optimize the geometric good/bad split including zero masses/zero gaps.
The input is the finite-resolution split for all positive squared windows. -/
theorem local_pair {b p w c R : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hc : 0 < c) (hr : 0 ≤ R)
    (split : ∀ x : ℝ, 0 < x → b*p*w*x ≤ R*w+c*x^2) :
    (b*p)^2*w ≤ 4*c*R := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]; positivity
  rcases hw.eq_or_lt with h' | h'
  · simp [← h']; positivity
  let x := b*p*w/(2*c)
  have hx : 0 < x := by dsimp [x]; positivity
  have opt := split x hx
  have eq : (2*c)*x = b*p*w := by dsimp [x]; field_simp
  have bound : (b*p)^2*w^2 ≤ (4*c*R)*w := by
    calc
      _ = 4*c * (b*p*w*x - c*x^2) := by
        linear_combination (2*c*x-b*p*w)*eq
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ 4*c) (sub_nonneg.mpr opt)]
  apply (mul_le_mul_iff_left₀ h').mp
  nlinarith only [bound]

/-- Actual measure integral over any message-specific (possibly singular)
query-pair measure. q is allowed to depend on the pair. -/
theorem transport_integral {X : Type*} [MeasurableSpace X] (π : Measure X)
    (q w e : X → ℝ) (b c : ℝ)
    (hq : Integrable (fun x => (b*q x)^2*w x) π) (he : Integrable e π)
    (pair : ∀ x, (b*q x)^2*w x ≤ 4*c*e x) :
    (∫ x, (b*q x)^2*w x ∂π) ≤ 4*c*(∫ x, e x ∂π) := by
  rw [← integral_const_mul]
  exact integral_mono hq (he.const_mul _) pair

/-- One marginal of an adaptive query pairing. Both marginals may be
dominated by the same test law even when their joint law depends on m. -/
theorem marginal_budget {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    (π : Measure X) (ν : Measure T) (t : X → T) (e : T → ℝ)
    (ht : Measurable t) (he : Measurable e) (hn : ∀ x, 0 ≤ e x)
    (hi : Integrable e ν) (dom : π.map t ≤ ν) :
    (∫ x, e (t x) ∂π) ≤ ∫ u, e u ∂ν := by
  rw [← integral_map ht.aemeasurable he.aestronglyMeasurable]
  exact integral_mono_measure dom (ae_of_all _ hn) hi

/-- Aggregate the local source-mass energy under a *different pair measure
for each label*. Only the two marginals are compared with the common query
law. e(m,t) is the unnormalized (source-cell) query risk. -/
theorem all_messages {N : ℕ} {T : Type*} [MeasurableSpace T]
    (ν : Measure T) (π : Fin N → Measure (T × T))
    (q w : Fin N → T × T → ℝ) (e : Fin N → T → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (qint : ∀ m, Integrable (fun x => (q m x)^2*w m x) (π m))
    (ei : ∀ m, Integrable (e m) ν) (em : ∀ m, Measurable (e m))
    (en : ∀ m x, 0 ≤ e m x)
    (d₁ : ∀ m, (π m).map Prod.fst ≤ ν) (d₂ : ∀ m, (π m).map Prod.snd ≤ ν)
    (localBound : ∀ m (x : T × T), (q m x)^2*w m x ≤ C*(e m x.1 + e m x.2)) :
    (∑ m, ∫ x, (q m x)^2*w m x ∂π m) ≤
      (2*C)*(∫ t, ∑ m, e m t ∂ν) := by
  have one (m : Fin N) : (∫ x, (q m x)^2*w m x ∂π m) ≤ (2*C)*(∫ t, e m t ∂ν) := by
    have a : Integrable (fun x : T × T => e m x.1) (π m) :=
      ((ei m).mono_measure (d₁ m)).comp_measurable measurable_fst
    have b : Integrable (fun x : T × T => e m x.2) (π m) :=
      ((ei m).mono_measure (d₂ m)).comp_measurable measurable_snd
    have h := integral_mono (qint m) ((a.add b).const_mul C) (localBound m)
    have h₁ := marginal_budget (π m) ν Prod.fst (e m) measurable_fst (em m) (en m) (ei m) (d₁ m)
    have h₂ := marginal_budget (π m) ν Prod.snd (e m) measurable_snd (em m) (en m) (ei m) (d₂ m)
    calc
      _ ≤ C*((∫ x, e m x.1 ∂π m)+(∫ x, e m x.2 ∂π m)) := by
        simpa only [Pi.add_apply, integral_const_mul, integral_add a b] using h
      _ ≤ C*((∫ t, e m t ∂ν)+(∫ t, e m t ∂ν)) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC
      _ = _ := by ring
  rw [integral_finsetSum _ (fun m _ => ei m), Finset.mul_sum]
  exact Finset.sum_le_sum (fun m _ => one m)

theorem fold_pair (c t₀ L σ x : ℝ) (hx : 0 ≤ x) :
    weight L σ (fun t => c*|t-t₀|) (t₀+x) (t₀-x) = x/2 := by
  unfold weight
  have e₁ : t₀+x-t₀=x := by ring
  have e₂ : t₀-x-t₀= -x := by ring
  have e₃ : t₀+x-(t₀-x) = 2*x := by ring
  dsimp only
  rw [e₁,e₂,e₃,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hx)]
  simp
  ring

/-- Every center gives the same positive-cost reflection coupling on a
fixed positive-length interval, integrated against actual Lebesgue measure. -/
theorem fold_cost (c t₀ L σ : ℝ) :
    1/128 ≤ ∫ x in Set.Icc (1/8 : ℝ) (1/4),
      weight L σ (fun t => c*|t-t₀|) (t₀+x) (t₀-x) ∂volume := by
  have hfun : Set.EqOn
      (fun x => weight L σ (fun t => c*|t-t₀|) (t₀+x) (t₀-x))
      (fun x => x/2) (Set.Icc (1/8 : ℝ) (1/4)) :=
    fun x hx => fold_pair _ _ _ _ _ (by linarith [hx.1])
  rw [setIntegral_congr_fun measurableSet_Icc hfun]
  have hi : IntegrableOn (fun x : ℝ => x/2) (Set.Icc (1/8 : ℝ) (1/4)) volume :=
    (by fun_prop : Continuous (fun x : ℝ => x/2)).continuousOn.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ : ℝ => (1/16:ℝ)) (Set.Icc (1/8 : ℝ) (1/4)) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  calc
    (1/128:ℝ) = ∫ _ in Set.Icc (1/8 : ℝ) (1/4), (1/16:ℝ) ∂volume := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    _ ≤ _ := setIntegral_mono_on hc hi measurableSet_Icc (fun x hx => by linarith [hx.1])

/-- The entire pairing family has small cost for the injective schedule. -/
theorem identity_cost (L σ t u : ℝ) (hL : 0 < L) (hσ : 0 < σ) :
    weight L σ id t u ≤ σ/L := by
  unfold weight
  simp only [id_eq]
  have h : 0 < 4 + L*|t-u|/σ := by positivity
  apply (div_le_div_iff₀ h hL).mpr
  field_simp
  nlinarith

theorem pooled_square {N : ℕ} (p : Fin N → ℝ) :
    (∑ m, p m)^2 ≤ (N : ℝ) * ∑ m, (p m)^2 := by
  simpa [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ)) p)

#print axioms horizontal_width
#print axioms local_pair
#print axioms transport_integral
#print axioms marginal_budget
#print axioms all_messages
#print axioms fold_pair
#print axioms fold_cost
#print axioms identity_cost
#print axioms pooled_square
end M2Mass
