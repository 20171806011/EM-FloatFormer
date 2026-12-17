import Price

/-!
Equal normalized targets. At accuracy f(n), all n ≥ 3 need 2n shared
names, without any requirement to preserve E exactly.
-/
noncomputable section
namespace Cst
open Real MeasureTheory

theorem cos_t4 (x : ℝ) (h : 0 ≤ x) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t^2 / 2 - t^4 / 24) (y - y^3/6) y := by
    intro y
    convert ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_pow 4 y).div_const 24) using 1
    norm_num; ring
  have hc : Continuous (fun y : ℝ => y-y^3/6) := by fun_prop
  have hz := intervalIntegral.integral_mono_on (μ:=volume) h
    (hc.intervalIntegrable _ _) (continuous_sin.intervalIntegrable _ _) (fun _ hr => sin_ge_sub_cube hr.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable 0 x), no_sin_bias, cos_zero] at hz
  linarith

theorem sin_t5 (x : ℝ) (h : 0 ≤ x) : sin x ≤ x - x^3/6 + x^5/120 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t - t^3/6 + t^5/120)
      (1-y^2/2+y^4/24) y := by
    intro y
    convert ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120) using 1
    norm_num; ring
  have hc : Continuous (fun y : ℝ => 1-y^2/2+y^4/24) := by fun_prop
  have hz := intervalIntegral.integral_mono_on (μ:=volume) h
    (continuous_cos.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun y hr => cos_t4 y hr.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable 0 x), no_cos_bias, sin_zero] at hz
  linarith

theorem cos_t2 (x : ℝ) : 1-cos x ≤ x^2/2 := by
  have h := sin_sq_le_sq (x:=x/2)
  rw [sin_sq_eq_half_sub, show 2*(x/2)=x by ring] at h
  linarith

theorem small_cap (t : ℝ) (ht : 0 < t) (hu : t ≤ 4/5) : 3/70*t^3 < cap t/2 := by
  have hpow : t^2 ≤ (4/5:ℝ)^2 := pow_le_pow_left₀ ht.le hu 2
  have hs := sin_ge_sub_cube ht.le
  have hc := mul_le_mul_of_nonneg_left (cos_t4 _ ht.le) ht.le
  have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ t^3 by positivity)
  have hp := mul_lt_mul_of_pos_right pi_lt_d4 (show 0 < t^3 by positivity)
  rw [cap]
  field_simp
  linarith [show 0 < t^3 by positivity]

theorem penalty_small (t : ℝ) (ht : 0 < t) (hu : t ≤ 4/5) (e : ℝ) (he : 1-e ≤ t^2/6) :
    (1-cos t)*(9/14)*(1-e) < cap t/2 := by
  have h := mul_le_mul_of_nonneg_left he
    (mul_nonneg (sub_nonneg.mpr (cos_le_one t)) (show (0:ℝ) ≤ 9/14 by norm_num))
  have hc := mul_le_mul_of_nonneg_right (cos_t2 t) (show 0 ≤ t^2 by positivity)
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ t^3 by positivity)
  linarith [small_cap t ht hu]

theorem diagonal_large {m n : ℕ} (C : Code m) (hn : 4 ≤ n)
    (he : sectorScore n ≤ eScore C) (hh : sectorScore n ≤ hScore C) : n+n ≤ m := by
  by_contra h
  have hnp : 0 < n := by omega
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : π/n ≤ 4/5 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith [pi_lt_d4]
  have h₂ : 1-eScore C ≤ (π/n)^2/6 := by
    rw [show (π/n)^2/6 = π^2/(6*(n:ℝ)^2) by ring]
    exact (sub_le_sub_left he 1).trans (h_quadratic_defect n hnp)
  linarith [penalty_small _ (by positivity) h₁ _ h₂, price_certificate C hnp (by omega)]

theorem three_lower : (0.8269:ℝ) < sectorScore 3 := by
  have hs : (1.732:ℝ) < √3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]
  norm_num [sectorScore, sin_pi_div_three]
  field_simp
  linarith [pi_lt_d4]

theorem diagonal_three {m : ℕ} (C : Code m) (he : sectorScore 3 ≤ eScore C)
    (hh : sectorScore 3 ≤ hScore C) : 6 ≤ m := by
  by_contra h
  let t : ℝ := 1.1169
  have hl : 0 ≤ t := by unfold t; norm_num
  have hu : t ≤ π := by unfold t; linarith [pi_gt_three]
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc (by
    unfold t; constructor <;> linarith [pi_gt_three])
  have hg : minority C ≤ 0.11128 := by linarith [easy_bound C,three_lower]
  have hm5 : (m:ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
  have hcap := mul_le_mul_of_nonneg_right hm5
    (div_nonneg (cap_nonneg t hl hu) (show (0:ℝ) ≤ 2 by norm_num))
  have hk := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (cos_le_one t))
  have ha : hScore C ≤ cos t + 5*(cap t/2) + (1-cos t)*0.11128 := by
    linarith [shared_bound C t hl hu]
  have hi : 0.8269 < cos t + 5*(cap t/2) + (1-cos t)*0.11128 :=
    (three_lower.trans_le hh).trans_le ha
  have hb := mul_le_mul_of_nonneg_right pi_lt_d4.le hc
  have hs := sin_t5 _ hl
  rw [cap] at hi
  field_simp at hi
  unfold t at *
  linarith [pi_gt_d4]

theorem diagonal_at_least_three (n : ℕ) (hn : 3 ≤ n) :
    (∃ C : Code (n+n), sectorScore n ≤ eScore C ∧ sectorScore n ≤ hScore C) ∧
    (∀ (m : ℕ) (C : Code m), sectorScore n ≤ eScore C → sectorScore n ≤ hScore C → n+n ≤ m) := by
  have hn0 : 0 < n := by omega
  refine ⟨⟨marked n hn0, ?_, marked_hard _ _⟩, ?_⟩
  · rw [marked_easy]
    exact (folded_attains n hn0).symm.le.trans (no_finite_exact _ hn0).le
  · intro m C he hh
    rcases eq_or_lt_of_le hn with h | h
    · subst n; exact diagonal_three C he hh
    · exact diagonal_large C h he hh


def bias (p n : Cell) := (wt p-wt n)/2

theorem both_projections (p : Cell) (b : ℝ) : |pr p b| ≤ 1/π := by
  have h := soft_sector p b (π/2) (by positivity) (by linarith [pi_pos])
  have k := soft_sector p (b+π) (π/2) (by positivity) (by linarith [pi_pos])
  have hp : pr p (b+π) = -pr p b := by
    rw [pr_expand, pr_expand, cos_add_pi, sin_add_pi]; ring
  rw [hp] at k
  simp only [cos_pi_div_two, sin_pi_div_two, cap, zero_mul, mul_zero, sub_zero, zero_add] at h k
  exact abs_le.mpr ⟨by linarith, h⟩

theorem easy_cap (p n : Cell) : easy p n ≤ max |bias p n| (2/(9*π)) := by
  let f := fun x => |(eOne p x - eOne n x)/2|
  let b := max |bias p n| (2/(9*π))
  have hf : Continuous f := ((eOne_cont p).sub (eOne_cont n) |>.div_const _).abs
  have ht : Function.Periodic f (2*π) := by
    intro x
    simp only [f, eOne, pr_expand, cos_periodic x, sin_periodic x]
  have hc : Continuous (fun x => f (x-π)) := hf.comp (continuous_id.sub continuous_const)
  have bound : ∀ x, f x + f (x-π) ≤ 2*b := by
    intro x
    have hj : ∀ w, pr w (x-π) = -pr w x := by
      intro w; rw [pr_expand,pr_expand,cos_sub_pi,sin_sub_pi]; ring
    have h0 : |bias p n| ≤ b := le_max_left _ _
    have h1 : 2/9 * (1/π) ≤ b := by
      rw [show (2:ℝ)/9*(1/π)=2/(9*π) by ring]
      exact le_max_right _ _
    have hp := abs_le.mp (both_projections p x)
    have hn := abs_le.mp (both_projections n x)
    have hb := abs_le.mp h0
    unfold bias at hb
    simp only [f,eOne,hj]
    rcases le_total 0 ((wt p+2/9*pr p x - (wt n+2/9*pr n x))/2) with hu|hu
    · rw [abs_of_nonneg hu]
      rw [← le_sub_iff_add_le']
      exact abs_le.mpr ⟨by linarith [hb.2,hb.1,hp.1,hp.2,hn.1,hn.2],by linarith [hb.2,hb.1,hp.1,hp.2,hn.1,hn.2]⟩
    · rw [abs_of_nonpos hu]
      rw [← le_sub_iff_add_le']
      exact abs_le.mpr ⟨by linarith [hb.2,hb.1,hp.1,hp.2,hn.1,hn.2],by linarith [hb.2,hb.1,hp.1,hp.2,hn.1,hn.2]⟩
  have H := mu_mono ((hf.intervalIntegrable _ _).add (hc.intervalIntegrable _ _))
    (continuous_const.intervalIntegrable _ _) bound
  rw [mu_add (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _), shift_mu f hf ht,
    mu_const] at H
  change mu f ≤ b
  linarith

theorem h_split (p n : Cell) (a b : ℝ) (ha : 0 ≤ a) (hua : a ≤ π)
    (hb : 0 ≤ b) (hub : b ≤ π) :
    2*hard p n ≤ cos a*wt p+cos b*wt n+cap a+cap b := by
  obtain ⟨x,h⟩ := radial p n
  rw [h]
  linarith [soft_sector p x a ha hua, soft_sector n (x+π) b hb hub]

theorem heavy_positive (p n r s t u : Cell)
    (hp : wt p + wt r + wt t = 1) (_hn : wt n + wt s + wt u = 1)
    (hd : 2/π ≤ wt p - wt n) :
    hard p n + hard r s + hard t u < 2/π := by
  have h := h_split p n 2 0 (by norm_num) (by linarith [pi_gt_three])
    (by norm_num) pi_pos.le
  have hr := h_split r s (π/2-1) (π/2)
    (by linarith [pi_gt_three]) (by linarith [pi_pos]) (by positivity) (by linarith [pi_pos])
  have ht := h_split t u (π/2-1) (π/2)
    (by linarith [pi_gt_three]) (by linarith [pi_pos]) (by positivity) (by linarith [pi_pos])
  simp only [cap, sin_pi_div_two, cos_pi_div_two, sin_pi_div_two_sub,
    cos_pi_div_two_sub, sin_zero, cos_zero, zero_mul, mul_zero, sub_zero,zero_div, one_mul] at h hr ht
  have hsin : sin 1 ≤ 101/120 := by linarith [sin_t5 1 (by norm_num)]
  have hsin' : 5/6 ≤ sin 1 := by linarith [sin_ge_sub_cube (show (0:ℝ) ≤ 1 by norm_num)]
  have hcos : cos 1 ≤ 13/24 := by linarith [cos_t4 1 (by norm_num)]
  have hco : 0 ≤ cos 1 := cos_nonneg_of_mem_Icc (by constructor <;> linarith [pi_gt_three])
  have h2 : cos 2 - sin 1 + 1 < 0 := by
    rw [show (2:ℝ) = 2 * (1:ℝ) by norm_num, cos_two_mul]
    nlinarith
  have h3 : sin 2 + 2*cos 1 < 2 := by
    rw [show (2:ℝ) = 2 * (1:ℝ) by norm_num, sin_two_mul]
    have hq := mul_le_mul_of_nonneg_right hsin hco
    linarith
  have ha := mul_le_mul_of_nonpos_left hd (by linarith : cos 2-sin 1 ≤ 0)
  have hb := mul_nonpos_of_nonpos_of_nonneg h2.le (all_square n)
  have hk : (sin 2+2*cos 1+2)/π < 4/π :=
    (div_lt_div_iff_of_pos_right pi_pos).mpr (by linarith)
  have he : 2*hard p n + 2*hard r s + 2*hard t u ≤ (sin 2 + 2*cos 1 + 2)/π := by
    have hy : (cos 2-sin 1)*(2/π) + sin 1 + (sin 2-2*cos 2)/π +
        2*((cos 1-(π/2-1)*sin 1)/π) + 2*(1/π) = (sin 2+2*cos 1+2)/π := by
      field_simp; ring
    have hz := congrArg (fun x => sin 1*x) hp
    linarith
  have := he.trans_lt hk
  rw [show (4:ℝ)/π=2*(2/π) by ring] at this
  linarith

theorem heavy (p n r s t u : Cell)
    (hp : wt p + wt r + wt t = 1) (hn : wt n + wt s + wt u = 1)
    (hd : 1/π ≤ |bias p n|) :
    hard p n + hard r s + hard t u < 2/π := by
  have he : (2:ℝ)/π = 2*(1/π) := by ring
  rcases le_total 0 (bias p n) with h|h
  · rw [abs_of_nonneg h,bias] at hd
    exact heavy_positive p n r s t u hp hn (by linarith)
  rw [abs_of_nonpos h,bias] at hd
  rw [h_symm p n,h_symm r s,h_symm t u]
  exact heavy_positive n p s r u t hn hp (by linarith)

theorem upper_polarity (p n : Cell) :
    hard p n ≤ 0.362*total p n - 0.638*bias p n + 0.236 := by
  let x : ℝ := 0.28
  let t := x+π/2
  have hl : 0 ≤ t := by unfold t x; positivity
  have hu : t ≤ π := by unfold t x; linarith [pi_gt_three]
  have hc : cos t ≤ -0.276 := by
    rw [show t=x+π/2 by rfl, cos_add_pi_div_two]
    unfold x
    linarith [sin_ge_sub_cube (show (0:ℝ) ≤ 0.28 by norm_num)]
  have hcap : cap t ≤ 0.472 := by
    rw [cap, div_le_iff₀ pi_pos]
    have ha : -x ≤ cos t := by
      rw [show t=x+π/2 by rfl, cos_add_pi_div_two]
      exact neg_le_neg (sin_lt (by unfold x; norm_num : 0 < x)).le
    have hb : sin t ≤ 1-x^2/2+x^4/24 := by
      rw [show t=x+π/2 by rfl, sin_add_pi_div_two]
      exact cos_t4 x (by unfold x; norm_num)
    have h := mul_le_mul_of_nonneg_left ha hl
    unfold t x at *
    linarith [pi_gt_d4]
  have h := h_split p n t 0 hl hu le_rfl pi_pos.le
  rw [cos_zero, show cap 0=0 by simp [cap]] at h
  rw [total,bias]
  linarith [mul_le_mul_of_nonneg_right hc (all_square p)]

theorem upper_abs (p n : Cell) :
    hard p n ≤ 0.362*total p n - 0.638*|bias p n| + 0.236 := by
  rcases le_total 0 (bias p n) with h|h
  · rw [abs_of_nonneg h]
    exact upper_polarity _ _
  rw [abs_of_nonpos h, h_symm p n]
  have he : total p n = total n p := by unfold total; ring
  have hf : -bias p n = bias n p := by unfold bias; ring
  rw [he,hf]
  exact upper_polarity _ _

theorem upper_tail (p n : Cell) : hard p n ≤ 0.362*total p n + 0.159 := by
  let t : ℝ := π/2-0.37
  have hl : 0 ≤ t := by unfold t; linarith [pi_gt_three]
  have hu : t ≤ π := by unfold t; linarith [pi_gt_three]
  have hc : cos t ≤ 0.362 := by
    unfold t
    rw [cos_pi_div_two_sub]
    linarith [sin_t5 0.37 (by norm_num)]
  have hcap : cap t ≤ 0.159 := by
    rw [cap, div_le_iff₀ pi_pos]
    have ha : 0.3615 ≤ cos t := by
      unfold t
      rw [cos_pi_div_two_sub]
      linarith [sin_ge_sub_cube (show (0:ℝ) ≤ 0.37 by norm_num)]
    have hb : sin t ≤ 1-(0.37:ℝ)^2/2+0.37^4/24 := by
      unfold t
      rw [sin_pi_div_two_sub]
      exact cos_t4 _ (by norm_num)
    have h := mul_le_mul_of_nonneg_left ha hl
    unfold t at *
    linarith [pi_gt_d4]
  have h := hard_decision_bound p n t hl hu
  have ht : 0 ≤ total p n := by unfold total; linarith [all_square p,all_square n]
  linarith [mul_le_mul_of_nonneg_right hc ht]

theorem sec_two : sectorScore 2 = 2/π := by simp [sectorScore]

theorem two_lower : (0.6365:ℝ) < 2/π := by
  rw [lt_div_iff₀ pi_pos]
  linarith [pi_lt_d4]

theorem abs_three_bound (p n r s t u : Cell) (ht : total p n + total r s + total t u = 1)
    (hh : 2/π ≤ hard p n + hard r s + hard t u) :
    |bias p n| + |bias r s| < 0.565 := by
  linarith [upper_abs p n, upper_abs r s, upper_tail t u, two_lower]

theorem three_sum_obstruction (a b c : ℝ) (h : a+b+c=0)
    (ha : |a| < 1/π) (hb : |b| < 1/π) (hc : |c| < 1/π) :
    |a| + |b| + |c| < 2/π := by
  have h2 : (2:ℝ)/π = 2*(1/π) := by ring
  have hp : (0:ℝ)<1/π := by positivity
  rcases le_total 0 a with a0|a0 <;> rcases le_total 0 b with b0|b0 <;>
    rcases le_total 0 c with c0|c0 <;>
    first | rw [abs_of_nonneg a0] | rw [abs_of_nonpos a0]
  all_goals first | rw [abs_of_nonneg b0] | rw [abs_of_nonpos b0]
  all_goals first | rw [abs_of_nonneg c0] | rw [abs_of_nonpos c0]
  all_goals linarith [abs_lt.mp ha, abs_lt.mp hb, abs_lt.mp hc]

theorem three_max_obstruction (a b c : ℝ) (h : a+b+c=0)
    (ha : |a| < 1/π) (hb : |b| < 1/π) (hc : |c| < 1/π)
    (hab : |a|+|b| < 0.565) (hbc : |b|+|c| < 0.565) (hac : |a|+|c| < 0.565) :
    max |a| (2/(9*π)) + max |b| (2/(9*π)) + max |c| (2/(9*π)) < 2/π := by
  have ht : (2:ℝ)/(9*π) < 0.071 := by rw [div_lt_iff₀ (by positivity)]; linarith [pi_gt_d4]
  have hd : (1:ℝ)/π < 0.32 := by rw [div_lt_iff₀ pi_pos]; linarith [pi_gt_d4]
  have hl := three_sum_obstruction a b c h ha hb hc
  simp only [max_def]
  split_ifs <;> linarith [two_lower]

theorem impossible_three (C : Code 3) (he : 2/π ≤ eScore C) (hh : 2/π ≤ hScore C) :
    False := by
  have hp := sum_weights _ C.pp
  have hn := sum_weights _ C.nn
  have ht := sum_total C
  rw [Fin.sum_univ_three] at hp hn ht
  rw [eScore, Fin.sum_univ_three] at he
  rw [hScore, Fin.sum_univ_three] at hh
  let a := C.p 0
  let b := C.n 0
  let c := C.p 1
  let d := C.n 1
  let e := C.p 2
  let f := C.n 2
  change wt a+wt c+wt e=1 at hp
  change wt b+wt d+wt f=1 at hn
  change total a b+total c d+total e f=1 at ht
  change 2/π ≤ easy a b+easy c d+easy e f at he
  change 2/π ≤ hard a b+hard c d+hard e f at hh
  have h1 : |bias a b| < 1/π :=
    lt_of_not_ge (fun h => (heavy a b c d e f hp hn h).not_ge hh)
  have h2 : |bias c d| < 1/π := by
    by_contra! h
    linarith [heavy c d a b e f (by linarith) (by linarith) h]
  have h3 : |bias e f| < 1/π := by
    by_contra! h
    linarith [heavy e f a b c d (by linarith) (by linarith) h]
  have h0 : bias a b + bias c d + bias e f=0 := by unfold bias; linarith
  have hA := abs_three_bound a b c d e f ht hh
  have hB := abs_three_bound c d e f a b (by linarith) (by linarith)
  have hC := abs_three_bound a b e f c d (by linarith) (by linarith)
  have hmax := three_max_obstruction _ _ _ h0 h1 h2 h3 hA hB hC
  linarith [easy_cap a b,easy_cap c d,easy_cap e f]

theorem diagonal_two {m : ℕ} (C : Code m) (he : sectorScore 2 ≤ eScore C)
    (hh : sectorScore 2 ≤ hScore C) : 4 ≤ m := by
  rw [sec_two] at he hh
  by_contra h
  by_cases h3 : m=3
  · subst m; exact impossible_three C he hh
  have hm : (m:ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
  have hs := shared_bound C (π/2) (by positivity) (by linarith [pi_pos])
  have hx := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ cap (π/2)/2 from div_nonneg
      (cap_nonneg _ (by positivity) (by linarith [pi_pos])) (by norm_num))
  simp only [cap, cos_pi_div_two, sin_pi_div_two, mul_zero, sub_zero, zero_add, one_mul] at hs hx
  have h2 : (2:ℝ)/π = 2*(1/π) := by ring
  linarith [easy_bound C,two_lower]

theorem delayed_equal_price (n : ℕ) (hn : 2 ≤ n) :
    (∃ C : Code (n+n), sectorScore n ≤ eScore C ∧ sectorScore n ≤ hScore C) ∧
    (∀ (m : ℕ) (C : Code m), sectorScore n ≤ eScore C → sectorScore n ≤ hScore C → n+n ≤ m) := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    refine ⟨⟨marked 2 (by decide), ?_, marked_hard _ _⟩, fun _ C => diagonal_two C⟩
    rw [marked_easy]
    exact (folded_attains 2 (by decide)).symm.le.trans (no_finite_exact _ (by decide)).le
  exact diagonal_at_least_three n h

end Cst

