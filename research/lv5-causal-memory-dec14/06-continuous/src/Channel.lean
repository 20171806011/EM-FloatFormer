import Price

noncomputable section
namespace Cst
open Real MeasureTheory

def phaseNoise (x : ℝ) := 1/9 + 16/45*(1+cos x)^3

theorem noise_positive (x : ℝ) : 1/9 ≤ phaseNoise x := by
  have h : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  exact le_add_of_nonneg_right (by positivity)

theorem period_recurrence (n : ℕ) :
    ((n:ℝ)+2)*mu (fun x => cos x^(n+2)) = ((n:ℝ)+1)*mu (fun x => cos x^n) := by
  let f := fun x : ℝ => cos x^(n+1)*sin x
  let g := fun x : ℝ => ((n:ℝ)+2)*cos x^(n+2) - ((n:ℝ)+1)*cos x^n
  have hd : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    convert (((hasDerivAt_cos x).pow (n+1)).mul (hasDerivAt_sin x)) using 1
    simp only [g, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, Pi.pow_apply]
    linear_combination ((n:ℝ)+1)*cos x ^ n * sin_sq_add_cos_sq x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by unfold g; fun_prop : Continuous g).intervalIntegrable (-π) π)
  have hz : mu g = 0 := by
    rw [mu, h]; simp [f]
  unfold g at hz
  rw [mu_sub (f:=fun x => ((n:ℝ)+2)*cos x^(n+2)) (g:=fun x => ((n:ℝ)+1)*cos x^n)
      ((continuous_const.mul (continuous_cos.pow _)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_cos.pow _)).intervalIntegrable _ _),
      mu_cmul _ (fun x => cos x^(n+2)), mu_cmul _ (fun x => cos x^n)] at hz
  exact sub_eq_zero.mp hz

theorem first_four :
    mu cos = 0 ∧ mu (fun x => cos x^2) = 1/2 ∧ mu (fun x => cos x^3) = 0 ∧
      mu (fun x => cos x^4) = 3/8 := by
  have h0 : mu cos = 0 := by simp [mu,no_cos_bias]
  have h2 := period_recurrence 0
  have h3 := period_recurrence 1
  have h4 := period_recurrence 2
  norm_num [mu_const, h0] at h2 h3 h4
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem four_terms (f g h j : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hj : Continuous j) :
    mu (fun x => f x + g x + h x + j x) = mu f + mu g + mu h + mu j := by
  rw [mu_add (f:=fun x => f x + g x + h x) (g:=j) (((hf.add hg).add hh).intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    mu_add (f:=fun x => f x + g x) (g:=h) ((hf.add hg).intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    mu_add (f:=f) (g:=g) (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

theorem normalize_K : mu phaseNoise = 1 := by
  have he : phaseNoise = fun x => 7/15 + (16/15)*cos x +
      (16/15)*cos x^2 + 16/45*cos x^3 := by
    funext x; unfold phaseNoise; ring
  rcases first_four with ⟨h1,h2,h3,_⟩
  rw [he, four_terms (fun _ => 7/15) (fun x => (16/15)*cos x)
    (fun x => (16/15)*cos x^2) (fun x => (16/45)*cos x^3)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
    mu_cmul _ cos, mu_cmul _ (fun x => cos x^2), mu_cmul _ (fun x => cos x^3),
    mu_const, h1,h2,h3]
  norm_num

theorem noise_real : mu (fun x => phaseNoise x * cos x) = 2/3 := by
  have he : (fun x => phaseNoise x*cos x) = fun x =>
      7/15*cos x + 16/15*cos x^2 + 16/15*cos x^3 + 16/45*cos x^4 := by
    funext x; unfold phaseNoise; ring
  rcases first_four with ⟨h1,h2,h3,h4⟩
  rw [he, four_terms (fun x => 7/15*cos x) (fun x => 16/15*cos x^2)
    (fun x => 16/15*cos x^3) (fun x => 16/45*cos x^4)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
    mu_cmul _ cos, mu_cmul _ (fun x => cos x^2), mu_cmul _ (fun x => cos x^3),
    mu_cmul _ (fun x => cos x^4), h1,h2,h3,h4]
  norm_num

theorem noise_imag : mu (fun x => phaseNoise x * sin x) = 0 := by
  let f := fun x => phaseNoise x * sin x
  have h := intervalIntegral.integral_comp_neg (a:= -π) (b:= π) f
  have he : (fun x => f (-x)) = fun x => -f x := by
    funext x; simp [f,phaseNoise]
  rw [he, intervalIntegral.integral_neg, neg_neg] at h
  change (∫ x in (-π)..π, f x)/(2*π) = 0
  rw [show (∫ x in (-π)..π, f x)=0 by linarith, zero_div]

theorem phase_once (x : ℝ) :
    mu (fun y => phaseNoise y * cos (x-y)) = (2/3)*cos x := by
  have he : (fun y => phaseNoise y * cos (x-y)) = fun y =>
      phaseNoise y*cos y*cos x + phaseNoise y*sin y*sin x := by
    funext y; rw [cos_sub]; ring
  have hk : Continuous phaseNoise := by unfold phaseNoise; fun_prop
  rw [he, mu_add (f:=fun y => phaseNoise y*cos y*cos x) (g:=fun y => phaseNoise y*sin y*sin x)
    (((hk.mul continuous_cos).mul continuous_const).intervalIntegrable _ _)
    (((hk.mul continuous_sin).mul continuous_const).intervalIntegrable _ _),
    mu_mulc (fun y => phaseNoise y*cos y), mu_mulc (fun y => phaseNoise y*sin y),
    noise_real, noise_imag, zero_mul, add_zero]

theorem phase_twice (x : ℝ) :
    mu (fun y => phaseNoise y * mu (fun z => phaseNoise z*cos ((x-y)-z))) = (4/9)*cos x := by
  simp_rw [phase_once]
  have he : (fun y => phaseNoise y * (2/3*cos (x-y))) =
      fun y => 2/3*(phaseNoise y*cos (x-y)) := by funext y; ring
  rw [he, mu_cmul _ (fun y => phaseNoise y*cos (x-y)), phase_once]
  ring

theorem terminal_rate (q : ℝ) :
    (∫ x in (0:ℝ)..1, (1+q*x)/2) = 1/2+q/4 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x/2 + q/4*x^2) ((1+q*x)/2) x := by
    intro x
    convert ((hasDerivAt_id' x).div_const 2).add ((hasDerivAt_pow 2 x).const_mul (q/4)) using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => (1+q*x)/2)).intervalIntegrable 0 1)]
  ring

theorem upper_lower_sensor {g : ℝ} (hg : |g| ≤ 1) :
    1/8 ≤ 1/2 + (3/8)*g ∧ 1/2 + (3/8)*g ≤ 7/8 := by
  constructor <;> linarith [abs_le.mp hg |>.1, abs_le.mp hg |>.2]

theorem E_post (c : ℝ) :
    ((1-2*(1/8))^2*(8/(9*π))*(1+(4/9*c)/2)) = 1/4*(2/π)*(1+2/9*c) := by ring

theorem H_post (c : ℝ) :
    ((1-2*(1/8))^2*(4/9*c)) = 1/4*c := by ring

theorem action_gain (a z : ℝ) :
    1/2+(1/2+3/8*(a*(1/4*z)))/4 = 5/8 + 3/128 * a*z := by ring

theorem oracle_equality :
    5/8 + (3/128:ℝ)*(2/π) = 1/2 + (1/2 + 3/(16*π))/4 := by ring

theorem crossed_optics (a b c d : ℝ) :
    (a*c+b*d)^2 - (a*d-b*c)^2 = (a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d) := by ring

theorem optical_E (a b c d : ℝ) (h : a^2+b^2=1) (k : c^2+d^2=1) :
    (3*(a*c+b*d)^2+(a*d-b*c)^2)/2 =
      1 + ((a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d))/2 := by
  linear_combination (c^2+d^2)*h+k

theorem pilot_bridge (x y w z : ℝ) :
    (x*w + y*z + (-x)*(-w) + (-y)*(-z))/2 = x*w+y*z := by ring

end Cst

