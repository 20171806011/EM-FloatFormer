module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic two-endpoint collisions for the original target s + exp s.
The coordinates are (mean, s, z), with mean = v − a₀ s. Fixed additive
noise shifts can be incorporated into each readout function. -/

public section
open MeasureTheory Set
open scoped ENNReal

namespace M6.RidgeCollision

/-- At a fixed first read mean, x is the zeroth answer and y(s) the other answer. -/
def sectionSet (x : ℝ) (y : ℝ → ℝ) (e : ℝ) : Set (ℝ × ℝ) :=
  {p | |x - p.2| ≤ e ∧ |y p.1 - (p.2 - (p.1 + Real.exp p.1))| ≤ e}

/-- The good section for two fixed answers fits inside an 8e by 2e rectangle.
This compares two arbitrary successful source points, without differentiating
a readout or assuming that the source encoder's cells are intervals. -/
theorem fixed_answers (x y : ℝ) {e : ℝ} (he : 0 ≤ e) :
    volume (sectionSet x (fun _ => y) e) ≤ ENNReal.ofReal (16*e^2) := by
  classical
  let S := sectionSet x (fun _ => y) e
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hs (q : ℝ × ℝ) (hq : q ∈ S) :
        q.1 ∈ Icc (p.1-4*e) (p.1+4*e) ∧ q.2 ∈ Icc (x-e) (x+e) := by
      obtain ⟨hp0,hp1⟩ := hp
      obtain ⟨hq0,hq1⟩ := hq
      rw [abs_le] at hp0 hp1 hq0 hq1
      have diff : -(4*e) ≤ (q.1+Real.exp q.1) - (p.1+Real.exp p.1) ∧
          (q.1+Real.exp q.1) - (p.1+Real.exp p.1) ≤ 4*e := by
        constructor <;> linarith [hp0.1, hp0.2, hp1.1, hp1.2, hq0.1, hq0.2, hq1.1, hq1.2]
      constructor
      · rcases le_total p.1 q.1 with h | h
        · have hex := Real.exp_monotone h
          constructor <;> linarith [diff.2]
        · have hex := Real.exp_monotone h
          constructor <;> linarith [diff.1]
      · constructor <;> linarith [hq0.1,hq0.2]
    calc
      volume (sectionSet x (fun _ => y) e) ≤
          volume ((Icc (p.1-4*e) (p.1+4*e)) ×ˢ Icc (x-e) (x+e)) := measure_mono (fun h => hs _ h)
      _ = ENNReal.ofReal (16*e^2) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1
        ring
  · have h : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    change volume S ≤ _
    simp [h]

/-- Mixed slopes: for each first mean u the other answer may vary arbitrarily
with s among J real values. This genuine geometric bound costs only one J. -/
theorem finite_answers {J : ℕ} (x : ℝ) (labels : Fin J → ℝ) (answer : ℝ → Fin J)
    {e : ℝ} (he : 0 ≤ e) :
    volume (sectionSet x (fun s => labels (answer s)) e) ≤ J * ENNReal.ofReal (16*e^2) := by
  let cell (j : Fin J) := sectionSet x (fun _ => labels j) e
  calc
    _ ≤ volume (⋃ j, cell j) := measure_mono (by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨answer p.1, hp⟩)
    _ ≤ ∑' j, volume (cell j) := measure_iUnion_le _
    _ ≤ ∑' _j : Fin J, ENNReal.ofReal (16*e^2) :=
      ENNReal.tsum_le_tsum (fun j => fixed_answers x (labels j) he)
    _ = _ := by simp

/-- Equal slopes: integrate the exact section bound over the possible first
means μ. The second endpoint can have an arbitrary real readout at each μ. -/
theorem equalSlopeVolume (g₀ g₁ : ℝ → ℝ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    (∫⁻ μ in Icc (-B) B, volume (sectionSet (g₀ μ) (fun _ => g₁ μ) e)) ≤
      ENNReal.ofReal (32*B*e^2) := by
  calc
    _ ≤ ∫⁻ _μ in Icc (-B) B, ENNReal.ofReal (16*e^2) :=
      lintegral_mono (fun μ => fixed_answers (g₀ μ) (g₁ μ) he)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul' (by linarith)]
      congr 1
      ring

/-- With different slopes, the second reader receives μ+(a₀−a₁)s.
The bin assignment below can be completely arbitrary. -/
theorem mixedSlopeVolume {J : ℕ} (g₀ : ℝ → ℝ) (labels : Fin J → ℝ)
    (bin : ℝ → Fin J) (a₀ a₁ : ℝ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    (∫⁻ μ in Icc (-B) B, volume (sectionSet (g₀ μ)
      (fun s => labels (bin (μ+(a₀-a₁)*s))) e)) ≤ J * ENNReal.ofReal (32*B*e^2) := by
  calc
    _ ≤ ∫⁻ _μ in Icc (-B) B, (J : ℝ≥0∞)*ENNReal.ofReal (16*e^2) :=
      lintegral_mono (fun μ => finite_answers (g₀ μ) labels (fun s => bin (μ+(a₀-a₁)*s)) he)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, mul_assoc, ← ENNReal.ofReal_mul' (by linarith)]
      congr 2
      ring

#print axioms fixed_answers
#print axioms finite_answers
#print axioms equalSlopeVolume
#print axioms mixedSlopeVolume

end M6.RidgeCollision
