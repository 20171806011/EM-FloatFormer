import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Midrange two-query phase overlap, in the normalized longitudinal
coordinate z∈[0,1] and transverse coordinate y=v/σ. -/
open MeasureTheory Set Real
namespace M2MidPhase

/-- Whatever the starting angle, one of two samples sees a nonzero
half-angle cosine, quantitatively on the entire range used below. -/
theorem two_samples (b e : ℝ) (he : 0 ≤ e) (hu : e ≤ 1) :
    e/4 ≤ |cos b| ∨ e/4 ≤ |cos (b+e)| := by
  have low := Real.mul_le_sin he (by linarith [Real.two_le_pi] : e ≤ π/2)
  have coeff : (1/2:ℝ) ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [Real.pi_le_four])
  have h := mul_le_mul_of_nonneg_right coeff he
  have hs : sin e = sin (b+e)*cos b - cos (b+e)*sin b := by
    simpa using Real.sin_sub (b+e) b
  have bd₁ := mul_le_mul_of_nonneg_right (abs_sin_le_one (b+e)) (abs_nonneg (cos b))
  have bd₂ := mul_le_mul_of_nonneg_left (abs_sin_le_one b) (abs_nonneg (cos (b+e)))
  have hab := abs_sub (sin (b+e)*cos b) (cos (b+e)*sin b)
  rw [← hs, abs_mul, abs_mul] at hab
  by_contra! hn
  linarith [le_abs_self (sin e)]

/-- For half-phase slope q between 2e and 2π, the relative phase
stays away from opposition on a subinterval of length e/64. -/
theorem longitudinal_block {e q : ℝ} (he : 0 < e) (hu : e ≤ 1) (hlo : 2*e ≤ q)
    (hhi : q ≤ 2*π) (b : ℝ) :
    ∃ z₀, 0 ≤ z₀ ∧ z₀+e/64 ≤ 1 ∧
      ∀ z ∈ Icc z₀ (z₀+e/64), e/8 ≤ |cos (b+q*z)| := by
  have hq : 0 < q := by linarith
  have hcenter : ∃ z₀ : ℝ, 0 ≤ z₀ ∧ z₀ ≤ 1/2 ∧ e/4 ≤ |cos (b+q*z₀)| := by
    rcases two_samples b e he.le hu with h | h
    · exact ⟨0, le_rfl, by norm_num, by simpa using h⟩
    · refine ⟨e/q, by positivity, (div_le_iff₀ hq).mpr (by linarith), ?_⟩
      simpa [mul_div_cancel₀ _ hq.ne', mul_div_cancel_left₀] using h
  obtain ⟨z₀,hz₀,hz₁,hcos⟩ := hcenter
  refine ⟨z₀,hz₀,by linarith,?_⟩
  intro z hz
  have hs : 0 ≤ z-z₀ := sub_nonneg.mpr hz.1
  have hh : z-z₀ ≤ e/64 := by linarith [hz.2]
  have hm : q*(z-z₀) ≤ 8*(e/64) := mul_le_mul (by linarith [pi_le_four]) hh hs (by norm_num)
  have hd := Real.abs_cos_sub_cos_le (b+q*z) (b+q*z₀)
  rw [show b+q*z-(b+q*z₀)=q*(z-z₀) by ring, abs_of_nonneg (mul_nonneg hq.le hs)] at hd
  have hv := abs_sub_abs_le_abs_sub (cos (b+q*z₀)) (cos (b+q*z))
  rw [abs_sub_comm] at hv
  linarith

/-- A common rotation attaining positive cosine for both unit vectors. -/
theorem middle_direction (w : ℝ) :
    ∃ θ : ℝ, cos (θ+w) = |cos w| ∧ cos (θ-w) = |cos w| := by
  by_cases hp : 0 ≤ cos w
  · exact ⟨0, by simp [abs_of_nonneg hp], by simp [abs_of_nonneg hp]⟩
  · refine ⟨π, ?_, ?_⟩
    · rw [add_comm, Real.cos_add_pi, abs_of_neg (lt_of_not_ge hp)]
    · rw [Real.cos_pi_sub, abs_of_neg (lt_of_not_ge hp)]

/-- Inside every full transverse block of length 4π there is an interval
of length a on which BOTH true phases pass the same threshold. -/
theorem transverse_block {a : ℝ} (_ha : 0 < a) (ha₁ : a ≤ 1)
    (l m w : ℝ) (hw : a ≤ |cos w|) :
    ∃ c : ℝ, l ≤ c-a/2 ∧ c+a/2 ≤ l+4*π ∧
      ∀ y ∈ Icc (c-a/2) (c+a/2),
        a/2 ≤ cos (y+m+w) ∧ a/2 ≤ cos (y+m-w) := by
  obtain ⟨θ, h₁, h₂⟩ := middle_direction w
  let k : ℤ := ⌈(l+π-θ+m)/(2*π)⌉
  let c := θ-m+(k:ℝ)*(2*π)
  have ht : 0 < 2*π := by positivity
  have hl : l+π-θ+m ≤ (k:ℝ)*(2*π) :=
    (div_le_iff₀ ht).mp (Int.le_ceil _)
  have hh : (k:ℝ)*(2*π) < l+π-θ+m+2*π := by
    have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((l+π-θ+m)/(2*π))) ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at h
    exact h
  refine ⟨c,by dsimp [c]; linarith [two_le_pi],by dsimp [c]; linarith [two_le_pi],?_⟩
  intro y hy
  have dist : |y-c| ≤ a/2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcommon (z : ℝ) (hz : cos (θ+z) = |cos w|) :
      a/2 ≤ cos (y+m+z) := by
    have h := Real.abs_cos_sub_cos_le (c+m+z) (y+m+z)
    rw [show c+m+z-(y+m+z)=c-y by ring, abs_sub_comm c y,
        show c+m+z=(θ+z)+(k:ℝ)*(2*π) by dsimp [c]; ring,
        Real.cos_add_int_mul_two_pi, hz] at h
    linarith [le_abs_self (|cos w|-cos (y+m+z))]
  exact ⟨hcommon w h₁, by simpa [sub_eq_add_neg] using hcommon (-w) (by simpa [sub_eq_add_neg] using h₂)⟩

noncomputable def hit (a m w y : ℝ) : ℝ :=
  if a/2 ≤ cos (y+m+w) ∧ a/2 ≤ cos (y+m-w) then 1 else 0

theorem hit_nonneg (a m w y : ℝ) : 0 ≤ hit a m w y := by
  unfold hit; split <;> norm_num

theorem hit_integrable (a m w l r : ℝ) : IntervalIntegrable (hit a m w) volume l r := by
  unfold hit
  apply (intervalIntegrable_const (b := r) (a := l) (c := (1:ℝ))).mono_fun
  · apply Measurable.aestronglyMeasurable
    apply Measurable.ite _ measurable_const measurable_const
    have h1 : MeasurableSet {y : ℝ | a/2 ≤ cos (y+m+w)} := measurableSet_le measurable_const (by fun_prop)
    have h2 : MeasurableSet {y : ℝ | a/2 ≤ cos (y+m-w)} := measurableSet_le measurable_const (by fun_prop)
    exact h1.inter h2
  · filter_upwards with y
    split <;> simp

theorem transverse_integral {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (l m w : ℝ) (hw : a ≤ |cos w|) :
    a ≤ ∫ y in l..(l+4*π), hit a m w y := by
  obtain ⟨c,hlo,hhi,good⟩ := transverse_block ha ha₁ l m w hw
  have ord : c-a/2 ≤ c+a/2 := by linarith
  have val : (∫ y in (c-a/2)..(c+a/2), hit a m w y) = a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · intro y hy
      rw [uIcc_of_le ord] at hy
      simp [hit, good y hy]
  apply le_trans (le_of_eq val.symm)
  exact intervalIntegral.integral_mono_interval hlo ord hhi
    (Filter.Eventually.of_forall fun y => hit_nonneg a m w y) (hit_integrable ..)

theorem transverse_periods {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (l m w : ℝ) (hw : a ≤ |cos w|) (N : ℕ) :
    N*a ≤ ∫ y in l..(l+N*(4*π)), hit a m w y := by
  let pt (k : ℕ) : ℝ := l+(k:ℝ)*(4*π)
  have hi := intervalIntegral.sum_integral_adjacent_intervals
    (f := hit a m w) (a := pt) (n := N) (fun k _ => hit_integrable a m w _ _)
  have hf (k:ℕ) : pt (k+1)=pt k+4*π := by simp [pt]; ring
  have bound (k:ℕ) : a ≤ ∫ y in pt k..pt (k+1), hit a m w y := by
    rw [hf]; exact transverse_integral ha ha₁ _ m w hw
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun k _ => bound k)
  rw [hi] at hsum
  simpa [pt] using hsum

/-- The positive transverse fraction persists for an arbitrary location
and width, including intervals that contain incomplete periods. -/
theorem transverse_fraction {a W : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hW : 8*π ≤ W) (l m w : ℝ) (hw : a ≤ |cos w|) :
    W/(8*π)*a ≤ ∫ y in l..(l+W), hit a m w y := by
  let N : ℕ := ⌊W/(4*π)⌋₊
  have hπ : 0 < 4*π := by positivity
  have fw : 0 < W := by linarith [pi_pos]
  have f0 : 0 ≤ W/(4*π) := by positivity
  have n₁ : (1:ℕ) ≤ N := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hπ).mpr (by linarith [pi_pos]))
  have f₁ : (1:ℝ) ≤ N := by exact_mod_cast n₁
  have f₂ : W/(4*π) < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have f₃ : (N:ℝ)*(4*π) ≤ W := (le_div_iff₀ hπ).mp (Nat.floor_le f0)
  have f₄ : W/(8*π) ≤ N := by
    apply (div_le_iff₀ (by positivity)).mpr
    have bd : W/(4*π) ≤ 2*(N:ℝ) := by linarith
    nlinarith [(div_le_iff₀ hπ).mp bd]
  exact (mul_le_mul_of_nonneg_right f₄ ha.le).trans ((transverse_periods ha ha₁ l m w hw N).trans
      (intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right (by positivity))
        (by linarith) (Filter.Eventually.of_forall (hit_nonneg a m w)) (hit_integrable ..)))

/-- Lower bound on actual two-dimensional Lebesgue overlap (iterated
integral of its zero-one indicator). m can be ANY measurable mid-angle
function, so the two physical query phases are covered in particular. -/
theorem mid_area {e q W : ℝ} (he : 0 < e) (hu : e ≤ 1)
    (hlo : 2*e ≤ q) (hhi : q ≤ 2*π) (hW : 8*π ≤ W) (l b : ℝ)
    (m : ℝ → ℝ) (hm : Measurable m) :
    (e/64)*(W/(8*π)*(e/8)) ≤
    ∫ z in (0:ℝ)..1, ∫ y in l..(l+W), hit (e/8) (m z) (b+q*z) y := by
  let F := fun z : ℝ => ∫ y in l..(l+W), hit (e/8) (m z) (b+q*z) y
  have hW₀ : 0 ≤ W := by linarith [pi_pos]
  have hW' : l ≤ l+W := by linarith
  have hn (z : ℝ) : 0 ≤ F z :=
    intervalIntegral.integral_nonneg_of_forall hW' (hit_nonneg (e/8) (m z) (b+q*z))
  have hb (z : ℝ) : F z ≤ W := by
    have h := intervalIntegral.integral_mono_on hW' (hit_integrable ..)
       (intervalIntegrable_const (c:=(1:ℝ))) (f:=hit (e/8) (m z) (b+q*z))
       (fun y _ => by unfold hit; split <;> norm_num)
    simpa [F, intervalIntegral.integral_const] using h
  have hj : Measurable (fun p : ℝ × ℝ => hit (e/8) (m p.1) (b+q*p.1) p.2) := by
    unfold hit
    apply Measurable.ite _ measurable_const measurable_const
    have h1 : MeasurableSet {p : ℝ × ℝ | (e/8)/2 ≤ cos (p.2+m p.1+(b+q*p.1))} :=
      measurableSet_le measurable_const (by fun_prop)
    have h2 : MeasurableSet {p : ℝ × ℝ | (e/8)/2 ≤ cos (p.2+m p.1-(b+q*p.1))} :=
      measurableSet_le measurable_const (by fun_prop)
    exact h1.inter h2
  have hFm : Measurable F := by
    dsimp [F]
    simp_rw [intervalIntegral.integral_of_le hW']
    exact (hj.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc l (l+W)))).measurable
  have hint (x y : ℝ) : IntervalIntegrable F volume x y := by
    apply (intervalIntegrable_const (c:=W)).mono_fun hFm.aestronglyMeasurable
    filter_upwards with z
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn z), abs_of_nonneg hW₀] using hb z
  obtain ⟨z₀,hz₀,hz₁,hgood⟩ := longitudinal_block he hu hlo hhi b
  have hz : z₀≤z₀+e/64 := by linarith
  have hc := intervalIntegral.integral_mono_on hz (intervalIntegrable_const (c := W/(8*π)*(e/8)))
    (hint _ _) (fun z hz' => transverse_fraction (a := e/8) (by positivity) (by linarith) hW l (m z)
      (b+q*z) (hgood z hz'))
  have hd := intervalIntegral.integral_mono_interval (f:=F) hz₀ hz hz₁
    (Filter.Eventually.of_forall hn) (hint 0 1)
  have heq : (z₀+e/64)-z₀=e/64 := by ring
  simpa only [intervalIntegral.integral_const, heq, smul_eq_mul] using hc.trans hd

#print axioms transverse_fraction
#print axioms mid_area
#print axioms two_samples
#print axioms longitudinal_block
#print axioms middle_direction
#print axioms transverse_block
#print axioms hit_nonneg
#print axioms hit_integrable
#print axioms transverse_integral
#print axioms transverse_periods
end M2MidPhase
