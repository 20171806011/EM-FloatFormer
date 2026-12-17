import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Q10Mix
abbrev Triple (K : Type*) := K × K × K

def atomic {K : Type*} [Add K] (x : Triple K) : K × K :=
  (x.1,x.1+x.2.1+x.2.2)

/-- Unnormalized terminal at the original left tag, after raw-rate mixing then summing. -/
def mixFirst {K : Type*} [CommRing K] (z : K) (x : Triple K) : K :=
  x.1+z*x.2.1+z^2*x.2.2

/-- The tagged output sample of sum-first has time zero, so carrier multiplier is one. -/
def sumFirst {K : Type*} [Add K] (x : Triple K) : K := (atomic x).2

section Algebra
variable {K : Type*} [CommRing K]

theorem two_taps_identified (a b c d : K) (h : (a,a+b)=(c,c+d)) : a=c ∧ b=d := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change a=c at h1
  change a+b=c+d at h2
  rw [h1] at h2
  exact ⟨h1,add_left_cancel h2⟩

theorem first_sample_primitive (z x0 : K) : z^0*x0=x0 := by simp

theorem late_mix_zero_tag (z : K) (x : Triple K) :
    z^0*sumFirst x = sumFirst x := by simp

theorem one_mid_sample_suffices (z : K) (x : Triple K) :
    mixFirst z x = (atomic x).1+z^2*((atomic x).2-(atomic x).1)+(z-z^2)*x.2.1 := by
  unfold mixFirst atomic
  ring

theorem mix_diff_with_equal_atoms (z : K) (x y : Triple K) (h : atomic x=atomic y) :
    mixFirst z x - mixFirst z y=(z-z^2)*(x.2.1-y.2.1) := by
  rw [one_mid_sample_suffices,one_mid_sample_suffices,h]
  ring

theorem no_rotation_control (x : Triple K) : mixFirst 1 x=sumFirst x := by
  simp [mixFirst,sumFirst,atomic]
end Algebra

theorem any_nontrivial_phase_recovers_middle {K : Type*} [Field K] (z : K)
    (hz : z≠0) (h1 : z≠1) (x y : Triple K) (h : atomic x=atomic y) :
    (mixFirst z x=mixFirst z y) ↔ x.2.1=y.2.1 := by
  have hh : z-z^2 = z*(1-z) := by ring
  have hz' : z-z^2 ≠ 0 := by
    rw [hh]
    exact mul_ne_zero hz (sub_ne_zero.mpr (Ne.symm h1))
  constructor
  · intro hxy
    have e := mix_diff_with_equal_atoms z x y h
    rw [hxy,sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hz')
  · intro hxy
    apply sub_eq_zero.mp
    rw [mix_diff_with_equal_atoms z x y h,hxy,sub_self,mul_zero]

def a : Triple ℂ := (1,1,-1)
def b : Triple ℂ := (1,-1,1)

theorem same_atomic_witness : atomic a=atomic b ∧ sumFirst a=1 ∧ sumFirst b=1 := by
  norm_num [atomic,sumFirst,a,b]

theorem computed_quarter_a : mixFirst Complex.I a=2+Complex.I := by
  norm_num [mixFirst,a,Complex.I_sq]
  ring

theorem computed_quarter_b : mixFirst Complex.I b= -Complex.I := by
  norm_num [mixFirst,b,Complex.I_sq]

theorem a_power_first : Complex.normSq (mixFirst Complex.I a / 3)=5/9 := by
  rw [computed_quarter_a]
  norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]

theorem b_power_first : Complex.normSq (mixFirst Complex.I b / 3)=1/9 := by
  rw [computed_quarter_b]
  norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]

theorem normalized_witness_late_mix :
    Complex.normSq (sumFirst a/3)=1/9 ∧ Complex.normSq (sumFirst b/3)=1/9 := by
  rw [same_atomic_witness.2.1,same_atomic_witness.2.2]
  norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]

theorem not_only_a_global_phase :
    ¬∃ c : ℂ, Complex.normSq c=1 ∧ mixFirst Complex.I a / 3 = c*(sumFirst a/3) := by
  rintro ⟨c,hc,he⟩
  have eq := congrArg Complex.normSq he
  rw [a_power_first,Complex.normSq_mul,hc,normalized_witness_late_mix.1,one_mul] at eq
  norm_num at eq

section Robust
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem no_estimator_from_same_code {X C : Type*} (E : X→C) (T : X→R)
    (out : C→R) (x y : X) (tol : R) (hE : E x=E y)
    (hT : 2*tol < |T x-T y|) :
    tol < |T x-out (E x)| ∨ tol < |T y-out (E y)| := by
  by_contra hn
  push Not at hn
  rw [hE] at hn
  have e := abs_le.mp hn.1
  have f := abs_le.mp hn.2
  exact (not_le.mpr hT) (abs_le.mpr ⟨by linarith [e.1,f.2],by linarith [e.2,f.1]⟩)

theorem midpoint_optimal_on_interval (u lo hi tol : R) (h1 : lo≤u) (h2 : u≤hi)
    (h : hi-lo≤2*tol) : |u-(lo+hi)/2|≤tol := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Component gain for a real hidden sample in an affine complex output line. -/
theorem same_axis_gain (a b t t' : R) :
    max |a*(t-t')| |b*(t-t')|=max |a| |b| *|t-t'| := by
  rw [abs_mul,abs_mul,max_mul_of_nonneg _ _ (abs_nonneg _)]
end Robust

#print axioms two_taps_identified
#print axioms first_sample_primitive
#print axioms late_mix_zero_tag
#print axioms one_mid_sample_suffices
#print axioms mix_diff_with_equal_atoms
#print axioms no_rotation_control
#print axioms any_nontrivial_phase_recovers_middle
#print axioms same_atomic_witness
#print axioms computed_quarter_a
#print axioms computed_quarter_b
#print axioms a_power_first
#print axioms b_power_first
#print axioms normalized_witness_late_mix
#print axioms not_only_a_global_phase
#print axioms no_estimator_from_same_code
#print axioms midpoint_optimal_on_interval
#print axioms same_axis_gain
end Q10Mix
