import Kernel
import Modes
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped InnerProductSpace
open Finset
namespace Spectral
variable {I : Type} [Fintype I]

def stereo (x : Vec I) : Vec (Option I) :=
  WithLp.toLp 2 (fun i => match i with
    | none => (1-‖x‖^2)/(1+‖x‖^2)
    | some j => 2*x j/(1+‖x‖^2))

theorem stereo_inner (x y : Vec I) :
    ⟪stereo x, stereo y⟫_ℝ =
    ((1-‖x‖^2)*(1-‖y‖^2)+4*⟪x,y⟫_ℝ)/((1+‖x‖^2)*(1+‖y‖^2)) := by
  rw [vector_inner, Fintype.sum_option,vector_inner,add_div,mul_sum,sum_div]
  apply congrArg₂ (·+·)
  · change (1-‖x‖^2)/(1+‖x‖^2) * ((1-‖y‖^2)/(1+‖y‖^2)) = _
    rw [div_mul_div_comm]
  apply sum_congr rfl
  intro j _
  change (2*x j/(1+‖x‖^2)) * (2*y j/(1+‖y‖^2)) = _
  rw [div_mul_div_comm]
  ring

theorem stereo_unit (x : Vec I) : ‖stereo x‖ = 1 := by
  have h : ‖stereo x‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq, stereo_inner,real_inner_self_eq_norm_sq]
    have hd : 0 < 1+‖x‖^2 := by positivity
    field_simp
    ring
  nlinarith [norm_nonneg (stereo x)]

def sphereProbe (x : Vec I) : Probe (Vec (Option I)) := ⟨stereo x,stereo_unit x⟩

theorem stereo_chord (x y : Vec I) :
    dist (stereo x) (stereo y) ^ 2 =
      4 * dist x y ^ 2 / ((1+‖x‖^2)*(1+‖y‖^2)) := by
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
    stereo_unit,stereo_unit,stereo_inner]
  have hx : 0 < 1+‖x‖^2 := by positivity
  have hy : 0 < 1+‖y‖^2 := by positivity
  field_simp
  ring

theorem stereo_compact (x y : Vec I) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist x y ^ 2 ≤ dist (stereo x) (stereo y) ^ 2 ∧
      dist (stereo x) (stereo y) ^ 2 ≤ 4 * dist x y ^ 2 := by
  have hp : 0 < (1+‖x‖^2)*(1+‖y‖^2) := by positivity
  rw [stereo_chord,le_div_iff₀ hp,div_le_iff₀ hp]
  have hi : (1+‖x‖^2)*(1+‖y‖^2) ≤ 2*2 := by
    apply mul_le_mul _ _ (by positivity) (by norm_num)
    · nlinarith [norm_nonneg x]
    · nlinarith [norm_nonneg y]
  have hl : 1 ≤ (1+‖x‖^2)*(1+‖y‖^2) := by
    simpa only [one_mul] using mul_le_mul
      (show (1:ℝ) ≤ 1+‖x‖^2 by simp) (show (1:ℝ) ≤ 1+‖y‖^2 by simp)
      (by norm_num : (0:ℝ) ≤ 1) (by positivity)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (dist x y))]
  · nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (dist x y))]

variable {E Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem stereo_feature (T : Outer (Vec (Option I)) E Z) (d : E) (x y : Vec I) :
    dist (feature (singleMode sphereProbe (fun _ => d)) T x)
      (feature (singleMode sphereProbe (fun _ => d)) T y) ^ 2 =
    ‖d‖^2 * (4 * dist x y ^ 2 / ((1+‖x‖^2)*(1+‖y‖^2))) := by
  rw [fixed_direction_cost,←stereo_chord]
  rfl


def chordScalarSq (x y : ℝ) :=
  (x-y)^2/((1+(x/2)^2)*(1+(y/2)^2))

theorem first_pulse_separation {D : ℕ} (hD : D < 8) {x y η : ℝ}
    (he : 0 < η) (he' : η ≤ 1/65536)
    (hx : |x| ≤ 2*η) (hy : |y| ≤ 2*η)
    (hgap : ((D:ℝ)+1)*η/8 ≤ |x-y| ∨ 63*η/64 ≤ |x-y|) :
    4*((2*(D:ℝ)+1)*η/32)^2 < chordScalarSq x y := by
  have hs : (D:ℝ) ≤ 7 := by exact_mod_cast (show D ≤ 7 by omega)
  have h1 : (129/128:ℝ)*((D:ℝ)+1/2) < (D:ℝ)+1 := by linarith
  have h2 : (129/128:ℝ)*((D:ℝ)+1/2) < 63/8 := by linarith
  have h3 : (129/128:ℝ)*((D:ℝ)+1/2)*η/8 < |x-y| := by
    rcases hgap with h|h
    · linarith [mul_lt_mul_of_pos_right h1 he]
    · linarith [mul_lt_mul_of_pos_right h2 he]
  have hi {z : ℝ} (hz : |z| ≤ 2*η) : 1+(z/2)^2 ≤ 129/128 := by
    rw [abs_le] at hz
    nlinarith [hz.1,hz.2]
  have hp : 0 < (1+(x/2)^2)*(1+(y/2)^2) := by positivity
  have ht := mul_le_mul (hi hx) (hi hy) (by positivity) (by norm_num)
  rw [chordScalarSq,lt_div_iff₀ hp]
  have h4 := pow_lt_pow_left₀ h3 (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at h4
  have h5 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 4*((2*(D:ℝ)+1)*η/32)^2 by positivity)
  exact h5.trans_lt (by linarith)

theorem first_pulse_center {D : ℕ} {x y η : ℝ} (he : 0 < η)
    (h : |x-y| ≤ (D:ℝ)*η/16) :
    chordScalarSq x y ≤ ((2*(D:ℝ)+1)*η/32)^2 := by
  have hp : 0 < (1+(x/2)^2)*(1+(y/2)^2) := by positivity
  rw [chordScalarSq,div_le_iff₀ hp]
  have ha := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ha
  have h1 : (D:ℝ)*η/16 ≤ (2*(D:ℝ)+1)*η/32 := by linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (1:ℝ) ≤ (1+(x/2)^2)*(1+(y/2)^2) := by
    nlinarith [sq_nonneg (x/2),sq_nonneg (y/2),mul_nonneg (sq_nonneg (x/2)) (sq_nonneg (y/2))]
  exact (ha.trans h2).trans (le_mul_of_one_le_right (sq_nonneg _) h3)

end Spectral

#print axioms Spectral.stereo_inner
#print axioms Spectral.stereo_unit
#print axioms Spectral.stereo_chord
#print axioms Spectral.stereo_compact
#print axioms Spectral.stereo_feature
#print axioms Spectral.first_pulse_separation
#print axioms Spectral.first_pulse_center
