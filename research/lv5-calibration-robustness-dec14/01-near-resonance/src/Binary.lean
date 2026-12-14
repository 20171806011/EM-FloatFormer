import Hellinger

noncomputable section
namespace Near
open Real QueryFrontier

def fair (a : ℝ) : ℝ := KL (bin a) (bin (1/2))
def J (a b : ℝ) : ℝ := fair (a / (a+b))
def weight (a b : ℝ) : ℝ := (a+b)*J a b

theorem fair_expand (a : ℝ) :
    fair a = massTerm a (1/2) + massTerm (1-a) (1/2) := by
  rw [fair, KL, Fintype.sum_bool]
  simp only [bin, ite_true, Bool.false_eq_true, ite_false]
  norm_num

theorem lo_fair {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (a-1/2)^2 ≤ fair a := by
  have H := weak_pinsker (bin_dist ha ha')
    (bin_dist (p := 1/2) (by norm_num) (by norm_num))
    (by intro b _; cases b <;> norm_num [bin])
  have H₀ : TV1 (bin a) (bin (1/2)) = 2*|a-1/2| := by
    rw [TV1, Fintype.sum_bool]
    simp only [bin, ite_true, Bool.false_eq_true, ite_false]
    rw [show (1-a)-(1-1/2 : ℝ) = -(a-1/2) by ring, abs_neg]
    ring
  rw [H₀, mul_pow, sq_abs] at H
  unfold fair
  linarith only [H]

theorem hi_fair {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    fair a ≤ 4*(a-1/2)^2 := by
  have aux : ∀ z : ℝ, 0 < z → massTerm z (1/2) ≤ z*(2*z-1) := by
    intro z hz
    have h := log_le_sub_one_of_pos (div_pos hz (by norm_num : (0:ℝ)<1/2))
    rw [log_div hz.ne' (by norm_num), show z/(1/2:ℝ) = 2*z by ring] at h
    exact mul_le_mul_of_nonneg_left h hz.le
  rw [fair_expand]
  nlinarith only [aux _ ha, aux (1-a) (by linarith)]

theorem pair_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a-b)/(2*(a+b)))^2 ≤ J a b ∧ J a b ≤ ((a-b)/(a+b))^2 := by
  have hsum := add_pos ha hb
  have h₁ := div_pos ha hsum
  have h₂ : a / (a+b) < 1 := (div_lt_one hsum).mpr (by linarith)
  have eq : a / (a+b) - 1/2 = (a-b)/(2*(a+b)) := by field_simp; ring
  have e : 4*((a-b)/(2*(a+b)))^2 = ((a-b)/(a+b))^2 := by field_simp; ring
  exact ⟨by rw [← eq]; exact lo_fair h₁.le h₂.le,
    by rw [← e, ← eq]; exact hi_fair h₁ h₂⟩

theorem pair_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ J a b := le_trans (sq_nonneg _) (pair_bounds ha hb).1

theorem weight_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ weight a b := mul_nonneg (add_pos ha hb).le (pair_nonneg ha hb)

theorem J_symm (a b : ℝ) (hab : 0 < a+b) : J a b = J b a := by
  have h : 1-a/(a+b) = b/(a+b) := by field_simp; ring
  have k : 1-b/(a+b) = a/(a+b) := by field_simp; ring
  rw [J, J, add_comm b a, fair_expand, fair_expand, h, k, add_comm]

theorem J_factor {a b z : ℝ} (hz : 0 < z) : J (a*z) (b*z) = J a b := by
  unfold J
  rw [← add_mul,mul_div_mul_right _ _ hz.ne']

theorem far_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 2*a ≤ b ∨ 2*b ≤ a) : (a+b)/36 ≤ weight a b := by
  have hs := add_pos ha hb
  have h : (1/6:ℝ)^2 ≤ ((a-b)/(2*(a+b)))^2 := by
    rcases hd with h|h
    · have he : (a-b)/(2*(a+b)) ≤ -(1/6) :=
        (div_le_iff₀ (by positivity : 0 < 2*(a+b))).mpr (by linarith)
      rw [← neg_sq ((a-b)/(2*(a+b)))]
      exact (sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)
    · have he : 1/6 ≤ (a-b)/(2*(a+b)) :=
        (le_div_iff₀ (by positivity : 0 < 2*(a+b))).mpr (by linarith)
      exact (sq_le_sq₀ (by norm_num) (by linarith)).mpr he
  have h' := mul_le_mul_of_nonneg_left (h.trans (pair_bounds ha hb).1) hs.le
  unfold weight
  linarith

theorem pair_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    weight a b = a*log a + b*log b - (a+b)*log (a+b) + (a+b)*log 2 := by
  have hs := add_pos ha hb
  have h : 1-a/(a+b) = b/(a+b) := by field_simp; ring
  rw [weight, J, fair_expand, h]
  simp only [massTerm,log_div ha.ne' hs.ne',log_div hb.ne' hs.ne',
    log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), log_one]
  field_simp
  ring

theorem pair_floor {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hk : 0 ≤ k) (hd : k ≤ |a-b|) :
    k^2/4 ≤ weight a b := by
  have hsum := add_pos ha hb
  have h := mul_le_mul_of_nonneg_left (pair_bounds ha hb).1 hsum.le
  have h' : (a+b)*((a-b)/(2*(a+b)))^2=(a-b)^2/(4*(a+b)) := by field_simp; ring
  rw [h'] at h
  have hsq := (sq_le_sq₀ hk (abs_nonneg _)).mpr hd
  rw [sq_abs] at hsq
  apply le_trans _ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hsq,mul_le_mul_of_nonneg_left hs (sq_nonneg k)]

end Near

