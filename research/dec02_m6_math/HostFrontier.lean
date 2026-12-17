import GaussianRisk
import RidgeCollision

/-! Cache risk for the normalized Stage 8 source, both delayed endpoint questions,
a finite threshold dictionary, and a finite action DAC. -/
namespace M6.HostFrontier
open MeasureTheory ProbabilityTheory GaussianRisk ParallelADC Set
open scoped NNReal ENNReal BigOperators
noncomputable section

local instance : IsProbabilityMeasure RidgeCollision.tiltedSource :=
  ⟨RidgeCollision.tiltedSource_univ⟩

structure Protocol (N k s T R wa : ℕ) where
  fullScale : ℝ
  nonneg : 0 ≤ fullScale
  encode : Source → Fin N
  encode_measurable : Measurable encode
  action : Fin N → Bool → Fin (2^wa)
  reader : Fin N → Bool → Reader k (2^s) ℝ ℝ
  dictionary : List ℝ
  size : dictionary.length ≤ R
  covers : ∀ m t c, c ∈ cuts (reader m t) T → c ∈ dictionary

namespace Protocol
variable {N k s T R wa : ℕ} (p : Protocol N k s T R wa)
abbrev bins (k s T R : ℕ) := min (capacity k s T) (R+1)

def a (m : Fin N) (t : Bool) := RomAndSlope.slope wa p.fullScale (p.action m t)
def g (m : Fin N) (t : Bool) (x : ℝ) := ParallelADC.read (p.reader m t) x T

def law (r : ℝ≥0) := (gaussianReal 0 r).prod RidgeCollision.tiltedSource
instance law_prob (r : ℝ≥0) : IsProbabilityMeasure (law r) := by unfold law; infer_instance

def err (m : Fin N) (t : Bool) := residual (p.a m) (p.g m) t

def RiskOK (r : ℝ≥0) : Prop :=
  ∀ t, Integrable (fun z => (p.err (p.encode z.2) t z)^2) (law r) ∧
    (∫ z, (p.err (p.encode z.2) t z)^2 ∂law r) ≤ (r:ℝ)^2

theorem isStep (m : Fin N) (t : Bool) : Step (bins k s T R) (p.g m t) :=
  reader_step (p.reader m t) T p.dictionary p.size (p.covers m t)

theorem cache_from_tubes {r : ℝ≥0} (hr : 0 < (r:ℝ)) (ok : p.RiskOK r)
    {B : ℝ} (hB : 0 ≤ B)
    (htube : ∀ m h, RidgeCollision.tiltedSource.real
      (Prod.mk h ⁻¹' tube (p.a m) (p.g m) (2*r)) ≤ B) :
    1/2 ≤ (N:ℝ)*B := by
  have h := collision_mass (law r) (fun z => p.encode z.2) p.err hr
    (fun t => (ok t).1) (fun t => (ok t).2)
  have one (m : Fin N) : (law r).real {x | |p.err m false x| ≤ 2*r ∧ |p.err m true x| ≤ 2*r} ≤ B :=
    joint_bound _ _ _ (measurable_tube (fun t => (p.isStep m t).measurable) _) hB (htube m)
  exact h.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun m _ => one m))

/-- Move back to the unsheared physical source and apply its density ceiling. -/
theorem frozen_of_volume (m : Fin N) (h e B : ℝ) (hB : 0 ≤ B) (bound :
    volume (RidgeCollision.endpointEvent (Real.log 2) (p.a m false) (p.a m true) e
      (fun y => p.g m false (y+h)) (fun y => p.g m true (y+h))) ≤ ENNReal.ofReal B) :
    RidgeCollision.tiltedSource.real (Prod.mk h ⁻¹' tube (p.a m) (p.g m) e) ≤ 4*B := by
  let E := Prod.mk h ⁻¹' tube (p.a m) (p.g m) e
  have hm : MeasurableSet E := (measurable_const.prodMk measurable_id)
    (measurable_tube (fun t => (p.isStep m t).measurable) _)
  have eq : E ∩ RidgeCollision.cube (Real.log 2) =
      RidgeCollision.endpointEvent (Real.log 2) (p.a m false) (p.a m true) e
        (fun y => p.g m false (y+h)) (fun y => p.g m true (y+h)) := by
    ext x
    exact and_comm
  have dens := RidgeCollision.tiltedSource_le E
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hm, eq] at dens
  have hle := dens.trans (mul_le_mul_right bound (4:ℝ≥0∞))
  have fin : (4:ℝ≥0∞)*ENNReal.ofReal B ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono fin hle
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using hreal

/-- An unconditional mixed-slope bound. The source and Gaussian law are fixed explicitly. -/
theorem mixed {r : ℝ≥0} (hr : 0 < (r:ℝ)) (ok : p.RiskOK r) :
    1/2 ≤ (N:ℝ)*(4*(bins k s T R : ℝ)*(32*((1+p.fullScale)*Real.log 2)*(2*r)^2)) := by
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA := p.nonneg
  have he : 0 ≤ 2*(r:ℝ) := by positivity
  apply p.cache_from_tubes hr ok (by positivity)
  intro m h
  obtain ⟨ts,short,out,labels⟩ := p.isStep m true
  let J := bins k s T R
  let ix (x : ℝ) : Fin J := ⟨GaussianBins.rank ts (x+h),
    (GaussianBins.rank_le_length ..).trans_lt short⟩
  let label (j : Fin J) := out j.val
  have lab : (fun x => p.g m true (x+h)) = fun x => label (ix x) :=
    funext (fun x => labels (x+h))
  have hm (t) : Measurable (fun x : ℝ => p.g m t (x+h)) :=
    (p.isStep m t).measurable.comp (measurable_id.add_const h)
  have b := RidgeCollision.unsheared_mixed (Real.log 2) (p.a m false) (p.a m true) (2*r)
    hL he _ label ix (hm false) (lab ▸ hm true)
  rw [← lab] at b
  let W := 32*((1+p.fullScale)*Real.log 2)*(2*(r:ℝ))^2
  have hb : 32*((1+|p.a m false|)*Real.log 2)*(2*(r:ℝ))^2 ≤ W := by
    dsimp [W]
    gcongr
    exact RomAndSlope.slope_bounded wa hA _
  have c : (volume : Measure Source) (RidgeCollision.endpointEvent (Real.log 2)
      (p.a m false) (p.a m true) (2*r) (fun y => p.g m false (y+h)) (fun y => p.g m true (y+h))) ≤
      ENNReal.ofReal ((J:ℝ)*W) := by
    apply b.trans
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _
  have result := p.frozen_of_volume m h (2*r) ((J:ℝ)*W) (by dsimp [W]; positivity) c
  exact result.trans_eq (by dsimp only [J, W]; ring)

/-- Square-root specialization of the cache aggregation. The geometric premise
concerns individual, noiseless step pairs, independent of encoding or risk. -/
theorem sqrt_of_frozen {r : ℝ≥0} (hr : 0 < (r:ℝ)) (ok : p.RiskOK r) {K : ℝ} (hK : 0 < K)
    (geo : FrozenBound RidgeCollision.tiltedSource p.fullScale (2*r) (bins k s T R)
      (K*(r:ℝ)^2*Real.sqrt (bins k s T R))) :
    1/(2*K) ≤ (N:ℝ)*(r:ℝ)^2*Real.sqrt (bins k s T R) := by
  have h := p.cache_from_tubes hr ok (by positivity : 0 ≤ K*(r:ℝ)^2*Real.sqrt (bins k s T R))
    (fun m => geo (p.a m) (p.g m) (fun t => RomAndSlope.slope_bounded wa p.nonneg _) (p.isStep m))
  apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
  exact (show 1 ≤ 2 * ((N:ℝ) * (K*(r:ℝ)^2*Real.sqrt (bins k s T R))) by linarith).trans_eq (by ring)

#print axioms mixed
#print axioms sqrt_of_frozen
end Protocol
end
end M6.HostFrontier

