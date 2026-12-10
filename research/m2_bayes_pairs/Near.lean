import Complementary

/-! Stability of the *centered* Fourier projection on a single anchor.
Frequencies are normalized per microcell; p is the true source position
in those same units. The estimate retains the cancellation of every Golay
prefix and is uniform up to either end of the physical anchor. -/
open Finset M2Complementary
namespace M2PairNear

theorem wave_one (t x : ℝ) : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_freq_add (t u x : ℝ) : wave (t+u) x = wave t x * wave u x := by
  unfold wave
  rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem short_chord (t x : ℝ) (h : |t*x| ≤ 1) : ‖wave t x - 1‖ ≤ 2*|t*x| := by
  have hi : ‖((t*x:ℝ):ℂ)*Complex.I‖ = |t*x| := by simp
  simpa only [wave, hi] using
    (Complex.norm_exp_sub_one_le (x:=((t*x:ℝ):ℂ)*Complex.I) (hi.trans_le h))

noncomputable def centered (t p : ℝ) (l : List ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, ∑ j ∈ range l.length, l.getD j 0 * wave t ((j:ℝ)+x-p)

private theorem cont (t p : ℝ) (l : List ℂ) :
    Continuous (fun x : ℝ => ∑ j ∈ range l.length, l.getD j 0 * wave t ((j:ℝ)+x-p)) := by
  unfold wave
  fun_prop

/-- Relates the centered integral to the predecessor's unweighted physical projection. -/
theorem centered_eq (t p : ℝ) (l : List ℂ) :
    centered t p l = wave t (-p) * microMoment t l := by
  unfold centered microMoment
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have hw (x:ℝ) : l.getD j 0 * wave t ((j:ℝ)+x-p) =
        (wave t (-p)*l.getD j 0) * wave t ((j:ℝ)+x) := by
      rw [sub_eq_add_neg, wave_add t ((j:ℝ)+x)]
      ring
    simp_rw [hw, intervalIntegral.integral_const_mul]
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop

/-- Difference-envelope of the phase weight in summation by parts. -/
theorem phase_variation (n : ℕ) (hn : 0 < n) {p x ω : ℝ}
    (hp : 0 ≤ p) (hpn : p ≤ n) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (how : |ω| *n ≤ 1) :
    let w := fun i : ℕ => wave ω ((i:ℝ)+x-p)-1
    ‖w (n-1)‖ + ∑ j ∈ range (n-1), ‖w (j+1)-w j‖ ≤ 4*(|ω| *n) := by
  dsimp only
  have hn' : 1 ≤ n := hn
  have hcast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn']; simp
  have hnreal : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hd : |((n-1:ℕ):ℝ)+x-p| ≤ n := by
    rw [hcast]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : |ω*(((n-1:ℕ):ℝ)+x-p)| ≤ |ω| *n := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg ω)
  have he := (short_chord _ _ (hs.trans how)).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2))
  have ho1 : |ω| ≤ 1 := by nlinarith [mul_nonneg (abs_nonneg ω) (sub_nonneg.mpr hnreal)]
  have step (j : ℕ) : ‖wave ω (((j+1:ℕ):ℝ)+x-p)-1-(wave ω ((j:ℝ)+x-p)-1)‖ ≤ 2*|ω| := by
    have ew : (((j+1:ℕ):ℝ)+x-p) = ((j:ℝ)+x-p)+1 := by push_cast; ring
    rw [ew, wave_add]
    rw [show wave ω ((j:ℝ)+x-p)*wave ω 1-1-(wave ω ((j:ℝ)+x-p)-1) =
      wave ω ((j:ℝ)+x-p)*(wave ω 1-1) by ring, norm_mul, wave_one, one_mul]
    simpa using short_chord ω 1 (by simpa using ho1)
  have hsum := sum_le_sum (s := range (n-1)) (fun j _ => step j)
  simp only [sum_const, card_range, nsmul_eq_mul, hcast] at hsum
  nlinarith [abs_nonneg ω]

/-- True microcell-integrated centered Fourier change. Divide by n for the
anchor's normalized coefficient; |u-t|n is the query separation times H/σ. -/
theorem near_projection (k : ℕ) (b : Bool) (t u p : ℝ)
    (hp : 0 ≤ p) (hpn : p ≤ (2:ℝ)^k)
    (hd : |u-t| *(2:ℝ)^k ≤ 1) :
    ‖centered u p (row k b) - centered t p (row k b)‖ ≤
      16*(Real.sqrt 2)^k*(|u-t| *(2:ℝ)^k) := by
  let l := row k b
  let n := 2^k
  have hlen : l.length=n := row_length k b
  have hnr : (n:ℝ)=(2:ℝ)^k := by dsimp [n]; norm_cast
  have hsum (x : ℝ) (hx : x ∈ Set.uIoc (0:ℝ) 1) :
      ‖(∑ j ∈ range l.length, l.getD j 0 * wave u ((j:ℝ)+x-p)) -
        (∑ j ∈ range l.length, l.getD j 0 * wave t ((j:ℝ)+x-p))‖ ≤
      16*(Real.sqrt 2)^k*(|u-t| *(2:ℝ)^k) := by
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    let w := fun j : ℕ => wave (u-t) ((j:ℝ)+x-p)-1
    let z := wave t 1
    have hpref (j : ℕ) (_ : j ≤ n) : ‖∑ i ∈ range j, z^i*l.getD i 0‖ ≤
        4*(Real.sqrt 2)^k := by
      rw [←eval_take_sum]
      exact prefix_bound k b (wave_one t 1) _
    have eq (j : ℕ) : l.getD j 0 * wave u ((j:ℝ)+x-p) -
        l.getD j 0 * wave t ((j:ℝ)+x-p) =
        wave t (x-p)*(w j*(z^j*l.getD j 0)) := by
      rw [show u=t+(u-t) by ring, wave_freq_add]

      dsimp [w,z]
      rw [show (j:ℝ)+x-p=(j:ℝ)+(x-p) by ring, wave_add t, wave_nat]
      ring
    rw [←sum_sub_distrib]
    simp_rw [eq]
    rw [←mul_sum, norm_mul, wave_one, one_mul, hlen]
    have hw := phase_variation n (by dsimp [n]; positivity) (ω:=u-t)
      hp (hpn.trans_eq hnr.symm) hx.1.le hx.2 (by simpa only [hnr] using hd)
    have hab := weighted_sum n w (fun j => z^j*l.getD j 0) _ hpref
    have ht := mul_le_mul_of_nonneg_right hw (show 0 ≤ 4*(Real.sqrt 2)^k by positivity)
    dsimp only at ht
    change (‖w (n-1)‖ + ∑ i ∈ range (n-1), ‖w (i+1)-w i‖)*_ ≤ _ at ht
    rw [hnr] at ht
    exact (hab.trans ht).trans_eq (by ring)
  unfold centered
  rw [←intervalIntegral.integral_sub ((cont u p l).intervalIntegrable 0 1)
    ((cont t p l).intervalIntegrable 0 1)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) hsum

/-- Multiplication by a unit label and sensor phase does not change the
error budget in a favorable real part. -/
theorem transport_real {A B phase : ℂ} {e c : ℝ} (hφ : ‖phase‖=1)
    (h : ‖B-A‖ ≤ e) (hA : c ≤ (phase*A).re) : c-e ≤ (phase*B).re := by
  have hr := (Complex.abs_re_le_norm (phase*(B-A)))
  rw [norm_mul, hφ, one_mul, mul_sub, Complex.sub_re] at hr
  exact by linarith [(abs_le.mp (hr.trans h)).1]

noncomputable def amplitude (k : ℕ) : ℝ := (Real.sqrt 2)^k/(2:ℝ)^k

noncomputable def coefficient (k : ℕ) (b : Bool) (t p : ℝ) : ℂ :=
  centered t p (row k b) / (2:ℂ)^k

noncomputable def combined (k : ℕ) (η : ℂ) (t p : ℝ) : ℂ :=
  (coefficient k false t p + η*coefficient k true t p)/2

theorem coefficient_change (k : ℕ) (b : Bool) (t u p : ℝ)
    (hp : 0 ≤ p) (hpn : p ≤ (2:ℝ)^k) (hd : |u-t| * (2:ℝ)^k ≤ 1) :
    ‖coefficient k b u p - coefficient k b t p‖ ≤
      16*amplitude k*(|u-t| * (2:ℝ)^k) := by
  have h := near_projection k b t u p hp hpn hd
  unfold coefficient amplitude
  rw [← sub_div, norm_div, norm_pow, (by norm_num : ‖(2:ℂ)‖=(2:ℝ))]
  apply (div_le_div_of_nonneg_right h (by positivity)).trans_eq
  ring

theorem combo_change (k : ℕ) (η : ℂ) (hη : ‖η‖=1) (t u p : ℝ)
    (hp : 0 ≤ p) (hpn : p ≤ (2:ℝ)^k) (hd : |u-t| * (2:ℝ)^k ≤ 1) :
    ‖combined k η u p-combined k η t p‖ ≤
      16*amplitude k*(|u-t| * (2:ℝ)^k) := by
  have h₁ := coefficient_change k false t u p hp hpn hd
  have h₂ := coefficient_change k true t u p hp hpn hd
  have e : combined k η u p-combined k η t p =
    ((coefficient k false u p-coefficient k false t p) +
      η*(coefficient k true u p-coefficient k true t p))/2 := by unfold combined; ring
  rw [e, norm_div, (by norm_num : ‖(2:ℂ)‖=(2:ℝ))]
  have h := norm_add_le (coefficient k false u p-coefficient k false t p)
    (η*(coefficient k true u p-coefficient k true t p))
  rw [norm_mul,hη,one_mul] at h
  linarith

/-- One common phase (chosen by v) and one fixed row work for both queries.
The premise asks for only 1/8 of the single-query unit scale. -/
theorem positive_at_both (k : ℕ) (η χ : ℂ) (hη : ‖η‖=1) (hχ : ‖χ‖=1) (t u p : ℝ)
    (hp : 0 ≤ p) (hpn : p ≤ (2:ℝ)^k) (hd : |u-t| * (2:ℝ)^k ≤ 1/4096)
    (ht : amplitude k/8 ≤ (χ*combined k η t p).re) :
    amplitude k/16 ≤ (χ*combined k η t p).re ∧
    amplitude k/16 ≤ (χ*combined k η u p).re := by
  have ha : 0 ≤ amplitude k := by unfold amplitude; positivity
  have h := combo_change k η hη t u p hp hpn (hd.trans (by norm_num))
  have cap := mul_le_mul_of_nonneg_left hd (show 0 ≤ 16*amplitude k by positivity)
  have move := transport_real hχ h ht
  constructor <;> linarith

#print axioms wave_one
#print axioms coefficient_change
#print axioms combo_change
#print axioms positive_at_both
#print axioms wave_freq_add
#print axioms short_chord
#print axioms centered_eq
#print axioms phase_variation
#print axioms near_projection
#print axioms transport_real
end M2PairNear
