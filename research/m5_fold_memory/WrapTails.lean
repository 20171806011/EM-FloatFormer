module
public import ModuloExact
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

def noisePair : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
instance : IsProbabilityMeasure noisePair := by unfold noisePair; infer_instance

def clipPenalty (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal ((max 0 (|g.2|-D))^2) ∂noisePair

def guardMoment (D : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal ((|g.2|+D)^2) ∂noisePair

def noisePenalty (h s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/s^2) * noisePair {g | ¬ (|s*g.1| ≤ h/8 ∧ |s*g.2| ≤ h/8)}

theorem marginal_moments :
    (∫⁻ g, ENNReal.ofReal (g.1^2) ∂noisePair) = 1 ∧
    (∫⁻ g, ENNReal.ofReal (g.2^2) ∂noisePair) = 1 := by
  constructor <;> unfold noisePair <;> rw [lintegral_prod _ (by fun_prop)] <;>
    simp [normal_second_moment]

theorem clipPenalty_limit : Tendsto clipPenalty atTop (𝓝 0) := by
  let F := fun (D : ℝ) (g : ℝ × ℝ) => ENNReal.ofReal ((max 0 (|g.2|-D))^2)
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := noisePair) (F := F)
    (f := fun _ => 0) (l := atTop) (fun g => ENNReal.ofReal (g.2^2))
  have hm : ∀ᶠ D in atTop, Measurable (F D) :=
    .of_forall (fun D => by dsimp [F]; fun_prop)
  change Tendsto (fun D => ∫⁻ g, F D g ∂noisePair) atTop (𝓝 0)
  simp only [lintegral_zero] at h
  refine h hm ?_ (by rw [marginal_moments.2]; simp) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with D hd
    exact ae_of_all _ fun (g : ℝ × ℝ) => ENNReal.ofReal_le_ofReal (by
      have hu : max 0 (|g.2|-D) ≤ |g.2| := max_le (abs_nonneg _) (by linarith)
      simpa using pow_le_pow_left₀ (le_max_left _ _) hu 2)
  · exact ae_of_all _ fun (g : ℝ × ℝ) => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop |g.2|] with D hD
      simp only [F, max_eq_left (sub_nonpos.mpr hD), zero_pow (by decide : 2 ≠ 0),
        ENNReal.ofReal_zero])

theorem guardMoment_ne_top (D : ℝ) : guardMoment D ≠ ∞ := by
  let c := ENNReal.ofReal (2*D^2)
  have h : guardMoment D ≤
      ∫⁻ g, 2*ENNReal.ofReal (g.2^2) + c ∂noisePair := by
    apply lintegral_mono
    intro g
    change ENNReal.ofReal _ ≤ 2*ENNReal.ofReal _ + c
    dsimp only [c]
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (|g.2|-D), sq_abs g.2]
  apply ne_top_of_le_ne_top _ h
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
    marginal_moments.2]
  simp only [lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.ofReal_ne_top⟩

theorem noisePenalty_limit {h : ℝ} (hh : 0 < h) :
    Tendsto (noisePenalty h) (𝓝[>] 0) (𝓝 0) := by
  let E := fun s : ℝ => {g : ℝ × ℝ | ¬ (|s*g.1| ≤ h/8 ∧ |s*g.2| ≤ h/8)}
  let F := fun s : ℝ => (E s).indicator (fun _ => ENNReal.ofReal (1/s^2))
  let K := (8/h)^2
  let B := fun g : ℝ × ℝ => ENNReal.ofReal K *
    (ENNReal.ofReal (g.1^2) + ENNReal.ofReal (g.2^2))
  have mE (s : ℝ) : MeasurableSet (E s) := by
    exact ((measurableSet_le (by fun_prop : Measurable fun g : ℝ × ℝ => |s*g.1|) measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun g : ℝ × ℝ => |s*g.2|) measurable_const)).compl
  have hF (s : ℝ) : noisePenalty h s = ∫⁻ g, F s g ∂noisePair := by
    dsimp only [F]
    rw [lintegral_indicator_const (mE s)]
    rfl
  have fin : (∫⁻ g, B g ∂noisePair) ≠ ∞ := by
    unfold B
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
      marginal_moments.1, marginal_moments.2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hb {s x : ℝ} (hs : 0 < s) (bad : h/8 < |s*x|) : 1/s^2 ≤ K*x^2 := by
    rw [abs_mul, abs_of_pos hs] at bad
    have hb' : 1 ≤ (8/h)*(s*|x|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hh]
      linarith
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    calc
      1 = (1:ℝ)^2 := by norm_num
      _ ≤ ((8/h)*(s*|x|))^2 := pow_le_pow_left₀ zero_le_one hb' 2
      _ = K*x^2*s^2 := by rw [mul_pow, mul_pow, sq_abs]; dsimp [K]; ring
  have dom : ∀ᶠ s in 𝓝[>] 0, ∀ᵐ g ∂noisePair, F s g ≤ B g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ fun g => by
      by_cases he : g ∈ E s
      · dsimp only [F, B]
        rw [indicator_of_mem he, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        change ¬ (_ ∧ _) at he
        push Not at he
        by_cases left : |s*g.1| ≤ h/8
        · have := hb hs (he left)
          nlinarith only [this, mul_nonneg (show 0 ≤ K from sq_nonneg _) (sq_nonneg g.1)]
        · have := hb hs (lt_of_not_ge left)
          nlinarith only [this, mul_nonneg (show 0 ≤ K from sq_nonneg _) (sq_nonneg g.2)]
      · simp [F, indicator_of_notMem he]
  have point (g : ℝ × ℝ) : Tendsto (fun s => F s g) (𝓝[>] 0) (𝓝 0) := by
    have ev (x : ℝ) : ∀ᶠ s in 𝓝[>] 0, |s*x| < h/8 := by
      have lim : Tendsto (fun s : ℝ => |s*x|) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.mul continuous_const).abs.continuousAt (x := (0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      exact lim.eventually_lt_const (by positivity)
    apply tendsto_const_nhds.congr'
    filter_upwards [ev g.1, ev g.2] with s h₁ h₂
    have hn : g ∉ E s := fun bad => bad ⟨h₁.le,h₂.le⟩
    exact (indicator_of_notMem hn _).symm
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := noisePair)
    (F := F) (f := fun _ => 0) B (.of_forall fun s => measurable_const.indicator (mE s))
    dom fin (ae_of_all _ point)
  simpa only [← hF, lintegral_zero] using hlim

#print axioms marginal_moments
#print axioms clipPenalty_limit
#print axioms guardMoment_ne_top
#print axioms noisePenalty_limit
end M5.ModuloExact
