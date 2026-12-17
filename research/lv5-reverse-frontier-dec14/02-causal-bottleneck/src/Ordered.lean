import NullTree

/-! The structural scalar-envelope reduction for finite priors.
Applications provide attainable affine lower supports. Distinct identical-slope
lines may be merged after retaining only their largest intercept. -/
noncomputable section
namespace Packet
open Finset
open scoped Classical
variable {I L : Type} [Fintype I] [Fintype L]

theorem perspective_gap (p b t : ℝ) (hp : 0 < p) :
    b^2/p - (2*t*b - t^2*p) = (b-t*p)^2/p := by
  field_simp
  ring

theorem perspective_support (p b t : ℝ) (hp : 0 < p) :
    2*t*b - t^2*p ≤ b^2 / p := by
  have h := div_nonneg (sq_nonneg (b-t*p)) hp.le
  rw [← perspective_gap p b t hp] at h
  linarith

theorem perspective_hit (p b : ℝ) (hp : 0 < p) :
    2*(b/p)*b - (b/p)^2*p = b^2 / p := by
  field_simp; ring

def line (a b : L → ℝ) (j : L) (x : ℝ) := a j*x + b j

theorem encoding_value (x : I → ℝ) (w : I → L → ℝ) (c : L → ℝ) (F : ℝ → ℝ)
    (a b : L → ℝ) (hμ : ∀ j, (∑ i, w i j * x i) = (∑ i, w i j) * c j)
    (hc : ∀ j, line a b j (c j) = F (c j)) :
    (∑ j, (∑ i, w i j) * F (c j)) =
      ∑ i, ∑ j, w i j * line a b j (x i) := by
  rw [sum_comm (f := fun (i : I) (j : L) => w i j * line a b j (x i))]
  apply sum_congr rfl
  intro j _
  rw [← hc]
  unfold line
  simp only [mul_add,sum_add_distrib,← sum_mul]
  have hm : ∑ i, w i j * (a j * x i) = a j * ((∑ i, w i j)*c j) := by
    rw [← hμ, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hm]
  ring

theorem envelope_upper (x : I → ℝ) (w : I → L → ℝ) (c : L → ℝ) (F : ℝ → ℝ)
    (a b : L → ℝ) (hμ : ∀ j, (∑ i, w i j * x i) = (∑ i, w i j) * c j)
    (hc : ∀ j, line a b j (c j) = F (c j)) (hw : ∀ i j, 0 ≤ w i j)
    (k : I → L) (hk : ∀ i j, line a b j (x i) ≤ line a b (k i) (x i)) :
    (∑ j, (∑ i, w i j) * F (c j)) ≤
      ∑ i, (∑ j, w i j) * line a b (k i) (x i) := by
  rw [encoding_value x w c F a b hμ hc]
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hk i j) (hw i j))

theorem recenter (x : I → ℝ) (w : I → ℝ) (c a b : ℝ) (F : ℝ → ℝ)
    (hμ : (∑ i, w i * x i) = (∑ i, w i) * c)
    (hl : a*c+b ≤ F c) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (a*x i+b) ≤ (∑ i, w i) * F c := by
  calc
    _ = (∑ i, w i) * (a*c+b) := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      have hm : ∑ i, w i * (a*x i) = a * ((∑ i, w i)*c) := by
        rw [← hμ, mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [hm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (sum_nonneg (fun i _ => hw i))

omit [Fintype L] in
theorem ordered_slopes (a b : L → ℝ) (x y : ℝ) (i j : L)
    (hxy : x < y) (hi : line a b j x ≤ line a b i x)
    (hj : line a b i y ≤ line a b j y) : a i ≤ a j := by
  unfold line at hi hj
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr hxy)]

omit [Fintype I] in
theorem maximizing_line [Nonempty L] (a b : L → ℝ) (x : I → ℝ) :
    ∃ k : I → L, ∀ i j, line a b j (x i) ≤ line a b (k i) (x i) := by
  have ex : ∀ i, ∃ k, ∀ j, line a b j (x i) ≤ line a b k (x i) := by
    intro i
    obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => line a b j (x i)) univ_nonempty
    exact ⟨k,fun j => hk j (mem_univ _)⟩
  exact ⟨fun i => Classical.choose (ex i),fun i => Classical.choose_spec (ex i)⟩

end Packet
