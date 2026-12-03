import HostFrontier
import ReaderSpectrum
import SpectralSplit

/-! The full square-root cache frontier for the original tilted source. The
constant depends only on the allowed slope range. -/
namespace M6.GaussianClosure
open MeasureTheory ProbabilityTheory Set GaussianRisk ProjectedSource SmallBallFourier
open scoped NNReal ENNReal
noncomputable section

def outer (A : ℝ) := width A+4*A+1
def constA (A : ℝ) := SpectralSplit.constant (2*A) (outer A)

theorem const_pos {A : ℝ} (hA : 0 ≤ A) : 0 < constA A := by
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply SpectralSplit.constant_pos (by positivity)
  unfold outer width
  positivity

/-- Sharp dependence on bin count, for two bounded, possibly different, read slopes. -/
theorem endpoint_volume {J : ℕ} (hJ : 0 < J) {A a b e : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A)
    (hb : |b| ≤ A) (he : 0 < e) {f g : ℝ → ℝ} (sf : Step J f) (sg : Step J g) :
    volume (RidgeCollision.endpointEvent (Real.log 2) a b e f g) ≤
      ENNReal.ofReal (96*constA A*e^2*Real.sqrt J) := by
  let B := width A
  let S := outer A
  let d := a-b
  let C := constA A
  let μ := planeLaw B
  let F := gap d f g
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ B := by dsimp [B,width]; positivity
  have hS : 0 ≤ S := by change 0 ≤ B+4*A+1; positivity
  have hD : |d| ≤ 2*A := (abs_sub _ _).trans (by linarith)
  have hs : B+2*|d| ≤ S := by change _ ≤ B+4*A+1; linarith
  have bb : B ≤ S := by linarith [abs_nonneg d]
  have hC : 0 < C := const_pos hA
  have hmF : Measurable F := measurable_gap sf.measurable sg.measurable _
  have jreal : 1 ≤ (J:ℝ) := Nat.one_le_cast.mpr hJ
  obtain ⟨t₀,n₀,l₀,eq₀⟩ := sf
  obtain ⟨t₁,n₁,l₁,eq₁⟩ := sg
  have spectral (ω : ℝ) : ‖characteristic μ F ω‖ ≤ C * FrequencyEnvelope.profile J ω := by
    have hh := ReaderSpectrum.spectrum_identity B S d ω hs t₀ t₁ l₀ l₁
    change ‖characteristic (planeLaw B) (gap d f g) ω‖ ≤ _
    rw [funext eq₀, funext eq₁, hh]
    have split := SpectralSplit.window_bound hJ (by positivity : 0 ≤ 2*A) hS
      (-B) B (-S) S (Icc_subset_Icc (by linarith) bb) (Subset.rfl) t₀ t₁ n₀ n₁
      (fun i => RidgeFourier.phase (-ω*l₀ i)) (fun i => RidgeFourier.phase (-ω*l₁ i))
      (fun i => (RidgeFourier.norm_phase _).le) (fun i => (RidgeFourier.norm_phase _).le)
      (-d) ω (by simpa only [abs_neg] using hD)
    simpa only [ReaderSpectrum.axis, C, constA, S, mul_neg, neg_mul] using split
  have hm : StronglyMeasurable (fun t => characteristic μ F t) := by
    have hunc : StronglyMeasurable (fun p : ℝ × Plane => wave p.1 (F p.2)) := by
      unfold wave
      exact (by fun_prop : Measurable (fun p : ℝ × Plane => Complex.exp (↑(p.1*F p.2)*Complex.I))).stronglyMeasurable
    exact hunc.integral_prod_right' (ν := μ)
  obtain ⟨envI,envB⟩ := FrequencyEnvelope.profile_integral jreal
  have hgI := envI.const_mul C
  have hi : Integrable (fun t => ‖characteristic μ F t‖) :=
    hgI.mono' hm.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa only [norm_norm] using spectral ω)
  have hfreq := integral_mono hi hgI spectral
  rw [integral_const_mul] at hfreq
  have mass := small_ball μ F hmF (by positivity : 0 < 2*e) hi
  have mass' : μ.real {p | |F p| ≤ 2*e} ≤ 48*e*C*Real.sqrt J := by
    have h := hfreq.trans (mul_le_mul_of_nonneg_left envB hC.le)
    calc
      _ ≤ 2 * (2 * e) * ∫ t, ‖characteristic μ F t‖ := mass
      _ ≤ 2 * (2 * e) * (C * (12 * Real.sqrt J)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have proj := project a b A e ha he.le f g
    (Step.measurable ⟨t₀,n₀,l₀,eq₀⟩) (Step.measurable ⟨t₁,n₁,l₁,eq₁⟩)
  apply proj.trans
  change μ {p | |F p| ≤ 2*e} * ENNReal.ofReal (2*e) ≤ _
  rw [← ofReal_measureReal (μ := μ), ← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right mass' (by positivity : 0 ≤ 2 * e)).trans_eq (by dsimp only [C]; ring))

/-- Gaussian risk r² at both endpoints, Gaussian variance r, shared cache N,
w_a-bit read actions, R available thresholds, k parallel comparators per tick.
No geometric or Fourier estimate is a premise of this theorem. -/
theorem cache_frontier {N k s T R wa : ℕ} (p : HostFrontier.Protocol N k s T R wa)
    {r : ℝ≥0} (hr : 0 < (r:ℝ)) (ok : p.RiskOK r) :
    1/(3072*constA p.fullScale) ≤
    (N:ℝ)*(r:ℝ)^2*Real.sqrt (min (ParallelADC.capacity k s T) (R+1)) := by
  let J := min (ParallelADC.capacity k s T) (R+1)
  let C := constA p.fullScale
  have hJ : 0 < J := lt_min (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have hc : 0 < C := const_pos p.nonneg
  have q := p.cache_from_tubes hr ok (by positivity : 0 ≤ 1536*C*(r:ℝ)^2*Real.sqrt J)
    (fun m h => by
      have geom := endpoint_volume hJ p.nonneg (RomAndSlope.slope_bounded wa p.nonneg (p.action m false))
        (RomAndSlope.slope_bounded wa p.nonneg (p.action m true)) (by positivity : 0 < 2*(r:ℝ))
        (ReaderSpectrum.shifted_step (p.isStep m false) h) (ReaderSpectrum.shifted_step (p.isStep m true) h)
      have result := p.frozen_of_volume m h (2*r) (96*C*(2*(r:ℝ))^2*Real.sqrt J) (by positivity) geom
      exact result.trans_eq (by ring))
  have hJcast : (J : ℝ) = min (ParallelADC.capacity k s T : ℝ) ((R : ℝ) + 1) := by
    simp only [J, Nat.cast_min, Nat.cast_add, Nat.cast_one]
  rw [← hJcast]
  change 1/(3072*C) ≤ (N:ℝ)*(r:ℝ)^2*Real.sqrt J
  apply (div_le_iff₀ (by positivity : 0 < 3072*C)).mpr
  exact (show 1 ≤ 2 * ((N:ℝ) * (1536*C*(r:ℝ)^2*Real.sqrt J)) by linarith).trans_eq (by ring)

#print axioms endpoint_volume
#print axioms cache_frontier
end
end M6.GaussianClosure

