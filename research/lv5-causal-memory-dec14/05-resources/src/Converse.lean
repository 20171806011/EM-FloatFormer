import Late

/- Finite converse: the noise-profile budget and a dual threshold certificate.
   A fixed tape induces one table for each possible message/receipt pair. -/
noncomputable section
namespace LateEvidence

open Finset

variable {X M Y : Type} [Fintype X] [Fintype M] [Fintype Y]
  [Nonempty X] [DecidableEq X]

def response (h : Test X) (g : M → Y → Table X) (m : X → M) (path : X → (Y ≃ Y))
    (x : X) (z : Y) := corr h (g (m x) (path x z)) x

def profile (h : Test X) (g : M → Y → Table X) (m : X → M) (path : X → (Y ≃ Y))
    (z : Y) := (∑ x, response h g m path x z) / size X

theorem mass_budget (h : Test X) (g : M → Y → Table X) (m : X → M)
    (path : X → (Y ≃ Y)) :
    ∑ z, ∑ x, response h g m path x z ^ 2 ≤ size M * size Y := by
  have fixed (x : X) : (∑ z, response h g m path x z ^ 2) =
      ∑ y, corr h (g (m x) y) x ^ 2 := by
    exact Equiv.sum_comp (path x) (fun y => corr h (g (m x) y) x ^ 2)
  rw [sum_comm]
  calc
    _ = ∑ x, ∑ y, corr h (g (m x) y) x ^ 2 := sum_congr rfl fun x _ => fixed x
    _ ≤ ∑ x : X, ∑ a : M, ∑ y, corr h (g a y) x ^ 2 := by
      exact sum_le_sum fun x _ => single_le_sum
        (f := fun a => ∑ y, corr h (g a y) x ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ (m x))
    _ = ∑ a : M, ∑ y, ∑ x, corr h (g a y) x ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [parseval,size]

omit [Fintype M] [Fintype Y] in
theorem profile_le_one (h : Test X) (g : M → Y → Table X) (m : X → M)
    (path : X → (Y ≃ Y)) (z : Y) : profile h g m path z ≤ 1 := by
  rw [profile, div_le_iff₀ (positive_size X),one_mul]
  calc
    _ ≤ ∑ _ : X, (1 : ℝ) := sum_le_sum fun _ _ => corr_le _ _ _
    _ = _ := by simp [size]

theorem profile_budget (h : Test X) (g : M → Y → Table X) (m : X → M)
    (path : X → (Y ≃ Y)) :
    size X * ∑ z, profile h g m path z ^ 2 ≤ size M * size Y := by
  refine le_trans ?_ (mass_budget h g m path)
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have hx := positive_size X
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun _x : X => (1 : ℝ)) (fun x => response h g m path x z)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  change (∑ x, response h g m path x z)^2 ≤ size X * ∑ x, response h g m path x z ^ 2 at hcs
  rw [profile,div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos hx 2)]
  nlinarith only [mul_le_mul_of_nonneg_left hcs (le_of_lt hx)]

omit [Fintype M] [Nonempty X] in
theorem bias_as_profile (h : Test X) (g : M → Y → Table X) (m : X → M)
    (path : X → (Y ≃ Y)) (p : Y → ℝ) :
    (∑ x, ∑ z, p z * response h g m path x z) / size X =
    ∑ z, p z * profile h g m path z := by
  rw [sum_comm]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro z _
  rw [profile,div_eq_mul_inv,←mul_assoc,mul_sum]

/- A positive dual multiplier has the same optimizer as the primal
   least-squared-mass program at the corresponding target bias. -/
def cap (a p : ℝ) := min 1 (a*p)

theorem tangent (a p f : ℝ) (hf : f ≤ 1) :
    cap a p ^ 2 + 2*a*p*(f-cap a p) ≤ f^2 := by
  unfold cap
  rcases le_total 1 (a*p) with h|h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg (1-f),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hf)]
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (f-a*p)]

theorem waterfill {Z : Type} [Fintype Z] (a : ℝ) (ha : 0 ≤ a) (p f : Z → ℝ)
    (hf : ∀ z, f z ≤ 1) (hs : ∑ z, p z * cap a (p z) ≤ ∑ z, p z * f z) :
    ∑ z, cap a (p z)^2 ≤ ∑ z, f z^2 := by
  have ht : (∑ z, cap a (p z)^2) +
      (2*a) * ((∑ z, p z * f z) - ∑ z, p z * cap a (p z)) ≤ ∑ z, f z^2 := by
    rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [←mul_sub, ←mul_assoc]
    exact tangent _ _ _ (hf z)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sub_nonneg.mpr hs))) ht

theorem adaptive_threshold (h : Test X) (g : M → Y → Table X) (m : X → M)
    (path : X → (Y ≃ Y)) (p : Y → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (meets : ∑ z, p z * cap a (p z) ≤
      (∑ x, ∑ z, p z * response h g m path x z) / size X) :
    size X * ∑ z, cap a (p z)^2 ≤ size M * size Y := by
  rw [bias_as_profile] at meets
  exact le_trans (mul_le_mul_of_nonneg_left
    (waterfill a ha p _ (profile_le_one h g m path) meets)
    (positive_size X).le) (profile_budget h g m path)

theorem shell_lower {Z : Type} [Fintype Z] [DecidableEq Z] (p f : Z → ℝ) (u : Finset Z)
    (hp : ∀ z, 0 ≤ p z) (hf : ∀ z, f z ≤ 1) (gap : ℝ)
    (hgap : 0 ≤ gap) (hs : gap + (∑ z ∈ uᶜ, p z) ≤ ∑ z, p z * f z) :
    gap ^ 2 ≤ (∑ z ∈ u, p z ^ 2) * ∑ z, f z ^ 2 := by
  classical
  rw [←sum_add_sum_compl u] at hs
  have hm : (∑ z ∈ uᶜ, p z * f z) ≤ ∑ z ∈ uᶜ, p z :=
    sum_le_sum fun z _ => mul_le_of_le_one_right (hp z) (hf z)
  have hh : gap ≤ ∑ z ∈ u, p z * f z := by linarith only [hm,hs]
  refine le_trans (pow_le_pow_left₀ hgap hh 2) ?_
  refine le_trans (sum_mul_sq_le_sq_mul_sq _ _ _) ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ u) (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

end LateEvidence

