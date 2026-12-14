import Packing
import Cut

/- One finite construction and its null-measure converse. In a symmetric
   additive design the ratio of a proposed competitor depends on the
   nonzero word difference and the noise, not on the true word. -/
noncomputable section
namespace LateEvidence

open Finset

variable {X Y D Z W M : Type} [Fintype X] [Fintype D] [Fintype Y]
  [Fintype Z] [Fintype W] [Fintype M]

theorem null_mass [Nonempty X] (P : X → Y → ℝ) (hm : ∀ x, ∑ y, P x y = 1) :
    ∑ y, (∑ x, P x y) / size X = 1 := by
  simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
  simp only [hm,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact mul_inv_cancel₀ (positive_size X).ne'

theorem ratio_sum [Nonempty X] (p : X → ℝ) (h : 0 < ∑ x, p x) :
    ∑ x, p x / ((∑ x, p x) / size X) = size X := by
  let b := (∑ x, p x)/size X
  have hb : 0 < b := div_pos h (positive_size X)
  change ∑ x, p x / b = size X
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv,div_eq_iff hb.ne']
  unfold b
  exact (mul_div_cancel₀ _ (positive_size X).ne').symm

theorem remove_true [Nonempty X] (p : X → ℝ) (h : 0 < ∑ x, p x)
    (hn : ∀ x, 0 ≤ p x) (others : D ↪ X) :
    ∑ d, p (others d) / ((∑ x, p x)/size X) ≤ size X := by
  let f := fun x => p x / ((∑ x, p x)/size X)
  have hmass : ∑ x, f x = size X := ratio_sum p h
  calc
    _ = ∑ x ∈ univ.map others, f x := by rw [sum_map]
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => div_nonneg (hn x) (div_nonneg h.le (positive_size X).le))
    _ = _ := hmass

theorem syndrome_confidence [Nonempty W] (P : Z → ℝ) (ratio : Z → D → ℝ)
    (hit : W → D → ℝ) (T N δ : ℝ) (ht : 0 < T) (hd : 0 ≤ δ)
    (hp : ∀ z, 0 ≤ P z) (hm : ∑ z, P z = 1)
    (hn : ∀ z d, 0 ≤ ratio z d)
    (hsum : ∀ z, ∑ d, ratio z d ≤ N)
    (hc : ∀ d, ∑ w, hit w d ≤ size W * δ) :
    ∃ w, ∑ z, P z * (∑ d, if T ≤ ratio z d then hit w d else 0) ≤ δ * N / T := by
  apply weighted_selection P (fun w z => ∑ d, if T ≤ ratio z d then hit w d else 0)
    (δ*N/T) hp hm
  intro z
  rw [sum_comm,←mul_div_assoc,le_div_iff₀ ht,sum_mul]
  have h0 : 0 ≤ size W * δ := mul_nonneg (positive_size W).le hd
  calc
    _ ≤ ∑ d, (size W * δ) * ratio z d := by
      apply sum_le_sum
      intro d _
      by_cases e : T ≤ ratio z d
      · simp only [ite_eq_left e]
        exact mul_le_mul (hc d) e ht.le h0
      · simp only [ite_eq_right e,sum_const_zero,zero_mul]
        exact mul_nonneg h0 (hn z d)
    _ ≤ _ := by
      rw [←mul_sum,←mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsum z) h0

theorem one_null [Nonempty X] [DecidableEq X]
    (h : Test X) (g : M → Y → Table X) (m : X → M)
    (L H : X → Y → ℝ) (Q : M → Y → ℝ) (T s top : ℝ)
    (hn : ∀ x y, 0 ≤ L x y) (hm : ∀ x, ∑ y, L x y ≤ 1)
    (ht : 0 ≤ T) (hq : ∀ a y, 0 ≤ Q a y) (hnorm : ∀ a, ∑ y, Q a y = 1)
    (henv : ∀ x y, L x y ≤ T * Q (m x) y)
    (hH : ∀ x y, 0 ≤ H x y) (htop : ∑ x, ∑ y, H x y ≤ size X * top)
    (hb : size X * s ≤ ∑ x, ∑ y, (L x y + H x y) * corr h (g (m x) y) x)
    (hg : top ≤ s) : size X * (s-top)^2 ≤ size M * T := by
  have H0 := joint_converse h g m L H (fun _ : Unit => fun a y => T * Q a y)
    T s top hn hm (fun _ a y => mul_nonneg ht (hq a y))
    (fun _ a => by rw [←mul_sum,hnorm,mul_one])
    (fun x y => ⟨(),henv x y⟩) hH htop hb hg
  simpa [size] using H0

/- Algebra of posterior projection-null envelopes. -/
theorem projection_envelope (p q r cap : ℝ) (hr : 0 < r)
    (low : r * p ≤ cap * q) :
    p ≤ cap * (q / r) := by
  rw [←mul_div_assoc,le_div_iff₀ hr,mul_comm]
  exact low

theorem product_flip (p r : ℝ) :
    (1-p)*(1-r)+p*r = 1-(p+r-2*p*r) := by ring

theorem side_pilot_marginal (p : ℝ) : (1/2)*(1-p)+(1/2)*p=1/2 := by ring

theorem independent_rescan (p : ℝ) : p+1/2-2*p*(1/2)=1/2 := by ring

theorem four_bit_pilot :
    (1:ℝ)-(1-63/2048)^4 < 1/8 ∧ (1-2*(1:ℝ)/8)^2 > 1/2 := by norm_num

end LateEvidence

