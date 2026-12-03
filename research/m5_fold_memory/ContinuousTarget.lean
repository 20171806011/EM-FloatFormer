import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Equal sheet priors, a unit-uniform local coordinate and independent equiprobable
noise ±s. Translating the observation by s leaves the two possibilities y=x and
y=x+2s, with the packed latent coordinate x uniform on [0,2). -/
noncomputable section
namespace M5.ContinuousTarget
open MeasureTheory Set
open scoped ENNReal

def cell (l r y v : ℝ) : ℝ := if l ≤ y ∧ y < r then v else 0

def density (s : ℝ) (f : ℝ → ℝ) (y z : ℝ) : ℝ :=
  cell 0 2 y ((z-f y)^2/4) + cell (2*s) (2+2*s) y ((z-f (y-2*s))^2/4)

def decoder (s : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y < 2*s then f y else if y < 2 then (f y+f (y-2*s))/2 else f (y-2*s)

def risk (s : ℝ) (f d : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal (density s f y (d y))

/-- Weighted posterior variance identity. In the Gaussian adjacent-sheet
calculation p,q are the two likelihood masses and u,v are the conditional
target means given the individual labels. The final term is precisely the
additional integrated loss density incurred by hiding the label. -/
theorem hidden_label_variance (p q u v z : ℝ) (h : 0 < p+q) :
    p*(z-u)^2+q*(z-v)^2 =
      (p+q)*(z-(p*u+q*v)/(p+q))^2 + (p*q/(p+q))*(u-v)^2 := by
  have hn : p+q ≠ 0 := ne_of_gt h
  field_simp
  ring

theorem decoder_measurable (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (decoder s f) := by
  have h : Measurable (fun y : ℝ => f (y-2*s)) := hf.comp (measurable_id.sub measurable_const)
  exact Measurable.ite measurableSet_Iio hf
    (Measurable.ite measurableSet_Iio ((hf.add h).div_const _) h)

/-- A uniform interval of width w, with the two noise reports translated
to start at 0 and 2s. The same geometry serves the packed and revealed models. -/
def widthDensity (w s : ℝ) (f : ℝ → ℝ) (y z : ℝ) : ℝ :=
  cell 0 w y ((z-f y)^2/4) + cell (2*s) (w+2*s) y ((z-f (y-2*s))^2/4)

def widthDecoder (w s : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y < 2*s then f y else if y < w then (f y+f (y-2*s))/2 else f (y-2*s)

theorem width_fiber (w s y z : ℝ) (hs : 0 ≤ s) (f : ℝ → ℝ) :
    widthDensity w s f y (widthDecoder w s f y) = cell (2*s) w y ((f y-f (y-2*s))^2/8) ∧
    widthDensity w s f y (widthDecoder w s f y) ≤ widthDensity w s f y z := by
  by_cases A : 0 ≤ y ∧ y < w
  · by_cases B : 2*s ≤ y ∧ y < w+2*s
    · have C : 2*s ≤ y ∧ y < w := ⟨B.1,A.2⟩
      simp only [widthDensity, widthDecoder, cell, ite_eq_left A, ite_eq_left B,
        ite_eq_left C, ite_eq_right (not_lt.mpr B.1), ite_eq_left A.2]
      constructor <;> nlinarith only [sq_nonneg (2*z-f y-f (y-2*s))]
    · have lt : y < 2*s := by
        by_contra! h
        exact B ⟨h,by linarith [A.2]⟩
      have C : ¬ (2*s ≤ y ∧ y < w) := fun t => (not_le.mpr lt) t.1
      simp only [widthDensity, widthDecoder, cell, ite_eq_left A, ite_eq_right B,
        ite_eq_right C, ite_eq_left lt]
      constructor <;> nlinarith only [sq_nonneg (z-f y)]
  · have C : ¬ (2*s ≤ y ∧ y < w) := fun t => A ⟨by linarith [t.1], t.2⟩
    by_cases B : 2*s ≤ y ∧ y < w+2*s
    · have out : ¬ y < w := fun t => A ⟨by linarith [B.1],t⟩
      simp only [widthDensity, widthDecoder, cell, ite_eq_right A, ite_eq_left B,
        ite_eq_right C, ite_eq_right (not_lt.mpr B.1), ite_eq_right out]
      constructor <;> nlinarith only [sq_nonneg (z-f (y-2*s))]
    · simp [widthDensity, cell, A,B,C]

theorem fiber_optimal (s y z : ℝ) (hs : 0 ≤ s) (_hsmall : 2*s ≤ 1) (f : ℝ → ℝ) :
    density s f y (decoder s f y) = cell (2*s) 2 y ((f y-f (y-2*s))^2/8) ∧
    density s f y (decoder s f y) ≤ density s f y z := width_fiber 2 s y z hs f

theorem bayes_optimal (s : ℝ) (hs : 0 ≤ s) (hsmall : 2*s ≤ 1) (f d : ℝ → ℝ) :
    risk s f (decoder s f) ≤ risk s f d := by
  exact lintegral_mono (fun y => ENNReal.ofReal_le_ofReal
    (fiber_optimal s y (d y) hs hsmall f).2)

/-- Direct source-coordinate risk for any measurable decision rule,
integrated separately for the two possible translated reports. -/
theorem source_risk (s : ℝ) (f d : ℝ → ℝ) (hf : Measurable f) (hd : Measurable d) :
    risk s f d = (∫⁻ x in Ico (0:ℝ) 2, ENNReal.ofReal ((d x-f x)^2/4)) +
      ∫⁻ x in Ico (0:ℝ) 2, ENNReal.ofReal ((d (x+2*s)-f x)^2/4) := by
  let g := fun y : ℝ => ENNReal.ofReal ((d y-f (y-2*s))^2/4)
  let k := fun y : ℝ => ENNReal.ofReal ((d y-f y)^2/4)
  have hk : Measurable k := (((hd.sub hf).pow_const 2).div_const _).ennreal_ofReal
  have eq : ∀ y, ENNReal.ofReal (density s f y (d y)) =
      (Ico 0 2).indicator k y + (Ico (2*s) (2+2*s)).indicator g y := by
    intro y
    unfold density cell
    by_cases l : 0 ≤ y ∧ y < 2 <;> by_cases r : 2*s ≤ y ∧ y < 2+2*s <;>
      simp [mem_Ico, l, r, k, g,
        ENNReal.ofReal_add (by positivity : 0 ≤ (d y - f y)^2/4) (by positivity : 0 ≤ (d y - f (y-2*s))^2/4)]
  unfold risk
  simp_rw [eq]
  rw [lintegral_add_left (hk.indicator measurableSet_Ico), lintegral_indicator measurableSet_Ico,
    lintegral_indicator measurableSet_Ico]
  congr 1
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_add_right_eq_self
    (μ := volume) ((Ico (2*s) (2+2*s)).indicator g) (2*s),
    ← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ico (0:ℝ) 2
  · have h : x+2*s ∈ Ico (2*s) (2+2*s) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [indicator_of_mem h, indicator_of_mem hx, g]
  · have h : x+2*s ∉ Ico (2*s) (2+2*s) := fun b => hx ⟨by linarith [b.1], by linarith [b.2]⟩
    simp [indicator_of_notMem h, indicator_of_notMem hx]

/-- Left and right slopes a,b. The left trace at 1 is zero and the right trace
is j; a common shift of both traces cancels from every posterior variance. -/
def target (a b j x : ℝ) : ℝ := if x < 1 then a*(x-1) else j+b*(x-1)

theorem target_measurable (a b j : ℝ) : Measurable (target a b j) := by
  exact Measurable.ite measurableSet_Iio (measurable_const.mul (measurable_id.sub measurable_const))
    (measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const)))

theorem affine_density (s a b j y : ℝ) (hs : 0 ≤ s) (hsmall : 2*s ≤ 1) :
    cell (2*s) 2 y ((target a b j y-target a b j (y-2*s))^2/8) =
      cell (2*s) 1 y (a^2*s^2/2) +
      cell 1 (1+2*s) y ((j+2*a*s+(b-a)*(y-1))^2/8) +
      cell (1+2*s) 2 y (b^2*s^2/2) := by
  by_cases A : 2*s ≤ y ∧ y < 2
  · by_cases B : y < 1
    · have C : 2*s ≤ y ∧ y < 1 := ⟨A.1,B⟩
      have D : ¬ (1 ≤ y ∧ y < 1+2*s) := fun t => (not_le.mpr B) t.1
      have E : ¬ (1+2*s ≤ y ∧ y < 2) := by intro t; linarith [t.1]
      have F : y-2*s < 1 := by linarith
      simp only [cell, target, ite_eq_left A, ite_eq_left B, ite_eq_left C, ite_eq_right D,
        ite_eq_right E, ite_eq_left F]
      ring
    · have C : ¬ (2*s ≤ y ∧ y < 1) := fun t => B t.2
      by_cases G : y < 1+2*s
      · have D : 1 ≤ y ∧ y < 1+2*s := ⟨le_of_not_gt B,G⟩
        have E : ¬ (1+2*s ≤ y ∧ y < 2) := fun t => (not_le.mpr G) t.1
        have F : y-2*s < 1 := by linarith
        simp only [cell, target, ite_eq_left A, ite_eq_right B, ite_eq_right C,
          ite_eq_left D, ite_eq_right E, ite_eq_left F]
        ring
      · have D : ¬ (1 ≤ y ∧ y < 1+2*s) := fun t => G t.2
        have E : 1+2*s ≤ y ∧ y < 2 := ⟨le_of_not_gt G,A.2⟩
        have F : ¬ y-2*s < 1 := by linarith
        simp only [cell, target, ite_eq_left A, ite_eq_right B, ite_eq_right C,
          ite_eq_right D, ite_eq_left E, ite_eq_right F]
        ring
  · have C : ¬ (2*s ≤ y ∧ y < 1) := fun t => A ⟨t.1,by linarith [t.2]⟩
    have D : ¬ (1 ≤ y ∧ y < 1+2*s) := fun t => A ⟨by linarith [t.1],by linarith [t.2]⟩
    have E : ¬ (1+2*s ≤ y ∧ y < 2) := fun t => A ⟨by linarith [t.1],t.2⟩
    simp [cell, A,C,D,E]

theorem integrate_cell (l r : ℝ) (hlr : l ≤ r) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ x, 0 ≤ f x) :
    (∫⁻ y : ℝ, ENNReal.ofReal (cell l r y (f y))) = ENNReal.ofReal (∫ x in l..r, f x) := by
  calc
    _ = ∫⁻ y, (Ico l r).indicator (fun x => ENNReal.ofReal (f x)) y := by
      apply lintegral_congr
      intro y
      by_cases h : l ≤ y ∧ y < r <;> simp [cell, mem_Ico, h]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hlr,
        ← integral_Ico_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
      · exact hf.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
      · exact Filter.Eventually.of_forall hp

theorem integrate_crossing (p q l : ℝ) :
    (∫ y in (1:ℝ)..1+l, (p+q*(y-1))^2/8) =
      l*(p^2 + p*(q*l) + (q*l)^2/3)/8 := by
  let F := fun x : ℝ => (p^2*(x-1) + p*q*(x-1)^2 + q^2/3*(x-1)^3)/8
  have der (x : ℝ) : HasDerivAt F ((p+q*(x-1))^2/8) x := by
    have h := (hasDerivAt_id x).sub_const 1
    convert (((h.const_mul (p^2)).add ((h.pow 2).const_mul (p*q))).add
      ((h.pow 3).const_mul (q^2/3))).div_const 8 using 1 <;> simp [F]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)]
  · dsimp [F]; ring
  · exact (by fun_prop : Continuous (fun y : ℝ => (p+q*(y-1))^2/8)).intervalIntegrable _ _

/-- Bayes risk for an affine target on each of two adjacent sheets with
arbitrary slope and jump. The center integral is the full price of hiding
the branch. -/
theorem affine_risk (s a b j : ℝ) (hs : 0 ≤ s) (hsmall : 2*s ≤ 1) :
    risk s (target a b j) (decoder s (target a b j)) =
      ENNReal.ofReal ((1-2*s)*(a^2+b^2)*s^2/2 +
        s*j^2/4 + s^2*j*(a+b)/2 + s^3*(a^2+a*b+b^2)/3) := by
  let p := j+2*a*s
  let q := b-a
  let v := fun y : ℝ => (p+q*(y-1))^2/8
  let ca := a^2*s^2/2
  let cb := b^2*s^2/2
  have lv (l r : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun y => ENNReal.ofReal (cell l r y (g y))) :=
    (Measurable.ite measurableSet_Ico hg measurable_const).ennreal_ofReal
  have nn (l r y x : ℝ) (hx : 0 ≤ x) : 0 ≤ cell l r y x := by
    unfold cell; split <;> positivity
  have ha : 0 ≤ ca := by dsimp [ca]; positivity
  have hb : 0 ≤ cb := by dsimp [cb]; positivity
  have hv : ∀ y, 0 ≤ v y := by intro y; dsimp [v]; positivity
  unfold risk
  simp_rw [(fiber_optimal s _ 0 hs hsmall _).1, affine_density s a b j _ hs hsmall]
  change (∫⁻ y : ℝ, ENNReal.ofReal (cell (2*s) 1 y ca + cell 1 (1+2*s) y (v y) +
    cell (1+2*s) 2 y cb)) = _
  simp_rw [ENNReal.ofReal_add (add_nonneg (nn _ _ _ _ ha) (nn _ _ _ _ (hv _))) (nn _ _ _ _ hb),
    ENNReal.ofReal_add (nn _ _ _ _ ha) (nn _ _ _ _ (hv _))]
  have mA := lv (2*s) 1 (fun _ => ca) measurable_const
  have mV := lv 1 (1+2*s) v (by dsimp [v]; fun_prop)
  have mAV : Measurable (fun y => ENNReal.ofReal (cell (2*s) 1 y ca) +
      ENNReal.ofReal (cell 1 (1+2*s) y (v y))) := mA.add mV
  rw [lintegral_add_left mAV, lintegral_add_left mA,
    integrate_cell (2*s) 1 hsmall (fun _ => ca) continuous_const (fun _ => ha),
    integrate_cell 1 (1+2*s) (by linarith) v (by dsimp [v]; fun_prop) hv,
    integrate_cell (1+2*s) 2 (by linarith) (fun _ => cb) continuous_const (fun _ => hb)]
  have ic := integrate_crossing p q (2*s)
  change (∫ y in (1:ℝ)..1+2*s, v y) = _ at ic
  rw [ic, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have hcross : 0 ≤ 2*s*(p^2+p*(q*(2*s))+(q*(2*s))^2/3)/8 := by
    have aux : 0 ≤ p^2+p*(q*(2*s))+(q*(2*s))^2/3 := by
      nlinarith [sq_nonneg (p+q*(2*s)/2), sq_nonneg (q*(2*s))]
    positivity
  rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) ha) hcross,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by linarith) ha) hcross)
        (mul_nonneg (by linarith) hb)]
  congr 1
  dsimp [ca,cb,p,q]
  ring

theorem continuous_risk (s a b : ℝ) (hs : 0 ≤ s) (hsmall : 2*s ≤ 1) :
    risk s (target a b 0) (decoder s (target a b 0)) =
      ENNReal.ofReal ((1-2*s)*(a^2+b^2)*s^2/2 +
        s^3*(((a+b)/2)^2+(a-b)^2/12)) := by
  rw [affine_risk s a b 0 hs hsmall]
  congr 1; ring

/-- With the label available, subtract its origin and the target intercept.
Each of the two signed reports has density 1/4, including the sheet prior. -/
def revealedDensity (s a y z : ℝ) : ℝ :=
  cell 0 1 y ((z-a*y)^2/4) + cell (2*s) (1+2*s) y ((z-a*(y-2*s))^2/4)

def revealedDecoder (s a y : ℝ) : ℝ :=
  if y < 2*s then a*y else if y < 1 then a*(y-s) else a*(y-2*s)

theorem revealed_decoder_measurable (s a : ℝ) : Measurable (revealedDecoder s a) :=
  Measurable.ite measurableSet_Iio (measurable_const.mul measurable_id)
    (Measurable.ite measurableSet_Iio (measurable_const.mul (measurable_id.sub measurable_const))
      (measurable_const.mul (measurable_id.sub measurable_const)))

theorem revealed_fiber (s a y z : ℝ) (hs : 0 ≤ s) (_hl : 2*s ≤ 1) :
    revealedDensity s a y (revealedDecoder s a y) = cell (2*s) 1 y (a^2*s^2/2) ∧
    revealedDensity s a y (revealedDecoder s a y) ≤ revealedDensity s a y z := by
  let f := fun x : ℝ => a*x
  have est : widthDecoder 1 s f y = revealedDecoder s a y := by
    unfold widthDecoder revealedDecoder
    split_ifs <;> dsimp [f] <;> ring
  have gap : cell (2*s) 1 y ((f y-f (y-2*s))^2/8) = cell (2*s) 1 y (a^2*s^2/2) := by
    unfold cell
    split
    · dsimp [f]; ring
    · rfl
  have h := width_fiber 1 s y z hs f
  rw [est,gap] at h
  exact h

def revealedRisk (s a b : ℝ) (d₀ d₁ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (revealedDensity s a y (d₀ y) + revealedDensity s b y (d₁ y))

theorem revealed_risk (s a b : ℝ) (hs : 0 ≤ s) (hl : 2*s ≤ 1) :
    revealedRisk s a b (revealedDecoder s a) (revealedDecoder s b) =
      ENNReal.ofReal ((1-2*s)*(a^2+b^2)*s^2/2) ∧
    ∀ d₀ d₁, revealedRisk s a b (revealedDecoder s a) (revealedDecoder s b) ≤
      revealedRisk s a b d₀ d₁ := by
  constructor
  · unfold revealedRisk
    calc
      _ = ∫⁻ y : ℝ, ENNReal.ofReal (cell (2*s) 1 y ((a^2+b^2)*s^2/2)) := by
        apply lintegral_congr
        intro y
        rw [(revealed_fiber s a y 0 hs hl).1, (revealed_fiber s b y 0 hs hl).1]
        by_cases h : 2*s ≤ y ∧ y < 1
        · simp only [cell, ite_eq_left h]
          congr 1
          ring
        · simp [cell, h]
      _ = _ := by
        rw [integrate_cell (2*s) 1 hl (fun _ => (a^2+b^2)*s^2/2) continuous_const
          (fun _ => by positivity), intervalIntegral.integral_const, smul_eq_mul]
        congr 1
        ring
  · intro d₀ d₁
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (add_le_add (revealed_fiber s a y (d₀ y) hs hl).2 (revealed_fiber s b y (d₁ y) hs hl).2)

/-- Subtracting 1 from the local coordinate gives slope 1 on both sheets
and downward jump −1. Translation does not affect squared error. -/
theorem adjacent_coordinate_risk (s : ℝ) (hs : 0 ≤ s) (hsmall : 2*s ≤ 1) :
    risk s (target 1 1 (-1)) (decoder s (target 1 1 (-1))) =
      ENNReal.ofReal ((1-2*s)*s^2+s*(1-2*s)^2/4) := by
  rw [affine_risk s 1 1 (-1) hs hsmall]; congr 1; ring

#print axioms decoder_measurable
#print axioms hidden_label_variance
#print axioms width_fiber
#print axioms fiber_optimal
#print axioms bayes_optimal
#print axioms source_risk
#print axioms target_measurable
#print axioms affine_density
#print axioms integrate_cell
#print axioms integrate_crossing
#print axioms affine_risk
#print axioms continuous_risk
#print axioms revealed_fiber
#print axioms revealed_decoder_measurable
#print axioms revealed_risk
#print axioms adjacent_coordinate_risk
end M5.ContinuousTarget
