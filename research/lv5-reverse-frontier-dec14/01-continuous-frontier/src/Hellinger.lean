import Entropy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

noncomputable section
namespace QueryFrontier
open Finset Real
variable {A : Type} [Fintype A]

theorem mass_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    (sqrt p - sqrt q)^2 ≤ massTerm p q + q - p := by
  rcases hp.eq_or_lt with h0|hp1
  · rw [← h0,sqrt_zero,massTerm,zero_mul,zero_add,sub_zero,zero_sub,neg_sq,sq_sqrt hq]
  have hq1 := hs hp1
  have hrp := sqrt_pos_of_pos hp1
  have hrq := sqrt_pos_of_pos hq1
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hrq hrp))
    (show 0 ≤ 2*p by positivity)
  rw [log_div hrq.ne' hrp.ne',log_sqrt hq,log_sqrt hp] at h
  have he : p*(sqrt q/sqrt p) = sqrt p*sqrt q := by
    rw [← mul_div_assoc,div_eq_iff hrp.ne']
    calc
      p*sqrt q = (sqrt p)^2*sqrt q := by rw [sq_sqrt hp]
      _ = _ := by ring
  have h₂ : 2*p*(sqrt q/sqrt p - 1)=2*(sqrt p*sqrt q)-2*p := by
    rw [mul_sub,mul_assoc,he,mul_one]
  rw [h₂] at h
  unfold massTerm
  nlinarith only [h,sq_sqrt hp,sq_sqrt hq]

def TV1 (p q : A → ℝ) := ∑ x, |p x-q x|

theorem weak_pinsker {p q : A → ℝ} (hp : Dist p) (hq : Dist q) (h : Cover p q) :
    (TV1 p q)^2 ≤ 4*KL p q := by
  let a := fun x => sqrt (p x) - sqrt (q x)
  let b := fun x => sqrt (p x) + sqrt (q x)
  have id : ∀ x, |p x-q x| = |a x| * b x := by
    intro x
    have hb := add_nonneg (sqrt_nonneg (p x)) (sqrt_nonneg (q x))
    have he : p x-q x = a x*b x := by
      dsimp only [a,b]
      nlinarith only [sq_sqrt (hp.1 x),sq_sqrt (hq.1 x)]
    rw [he,abs_mul,abs_of_nonneg hb]
  have hh : (∑ x, (a x)^2) ≤ KL p q := by
    have hh := sum_le_sum (s := univ) (fun x _ => mass_hellinger (hp.1 x) (hq.1 x) (h x))
    rw [sum_sub_distrib,sum_add_distrib,hp.2,hq.2,add_sub_cancel_right] at hh
    exact hh
  have hb : (∑ x, (b x)^2) ≤ 4 := by
    have hsum : (∑ x, (b x)^2) ≤ ∑ x, (2*p x+2*q x) := by
      apply sum_le_sum
      intro x _
      dsimp only [a,b]
      nlinarith only [sq_nonneg (sqrt (p x)-sqrt (q x)),sq_sqrt (hp.1 x),sq_sqrt (hq.1 x)]
    simp only [sum_add_distrib,←mul_sum,hp.2,hq.2,mul_one] at hsum
    linarith only [hsum]
  have hb' : 0 ≤ (∑ x, (b x)^2) := sum_nonneg (fun x _ => sq_nonneg _)
  have hK := kl_nonneg hp hq h
  unfold TV1
  simp only [id]
  calc
    _ ≤ (∑ x, (|a x|)^2) * ∑ x, (b x)^2 := sum_mul_sq_le_sq_mul_sq univ _ _
    _ = (∑ x, (a x)^2) * ∑ x, (b x)^2 := by simp only [sq_abs]
    _ ≤ KL p q*4 := mul_le_mul hh hb hb' hK
    _ = _ := mul_comm _ _

theorem laplace_collision {m a b μ K₁ K₂ : ℝ}
    (hm : 0 < m) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : μ/2 ≤ a+b) (haD : a^2 ≤ 4*K₁) (hbD : b^2 ≤ 4*K₂) :
    m*μ^2/32 ≤ m*K₁ + m*K₂ := by
  have hsq : (μ/2)^2 ≤ (a+b)^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr ht
  have hh : μ^2/32 ≤ K₁+K₂ := by nlinarith only [hsq,sq_nonneg (a-b),haD,hbD]
  have hh' := mul_le_mul_of_nonneg_left hh hm.le
  nlinarith only [hh']

end QueryFrontier

