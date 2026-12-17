import GaussianProbe
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace EvidenceSearch

/-- Eight real Gaussian reads at the exact address: one-sided error <=1/16. -/
theorem matched_eight_tail :
    (gaussianReal 0 (1/8:ℝ≥0)).real {x:ℝ | 1≤x}≤1/16 := by
  have hh := ProbeGaussian.gaussian_upper_tail (1/8:ℝ≥0) (by norm_num) 1 (by norm_num)
  norm_num at hh
  exact hh.trans ProbeGaussian.exp_neg_four_le

/-- If a true high-scoring window is removed, the retained set contains enough false highs. -/
theorem elimination_requires_false_highs {n : ℕ} (score : Fin n→ℝ) (a : Fin n)
    (retained : Finset (Fin n)) (hnot : a∉retained) (hgood : 1/2<score a)
    (horder : ∀j∈retained,score a≤score j) :
    retained.card≤(Finset.univ.filter (fun j:Fin n => j≠a ∧ 1/2≤score j)).card := by
  classical
  apply Finset.card_le_card
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro heq
    exact hnot (heq ▸ hj)
  · exact hgood.le.trans (horder j hj)

/-- The Markov fraction is <=2, even though a phase contains many windows. -/
theorem markov_fraction {n k p : ℝ} (hn : 1≤n) (hk : 0<k)
    (hhalf : n≤2*k) (hp : 0≤p) : (n-1)*p/k≤2*p := by
  apply (div_le_iff₀ hk).mpr
  nlinarith

/-- Per-phase union of the true-window failure and a bad-count Markov bound. -/
theorem phase_risk {lost active count p : ℝ}
    (hu : lost≤active+count) (ha : active≤p) (hc : count≤2*p) : lost≤3*p := by linarith

/-- Integer batches really meet the threshold and pay at most two rounding calls. -/
theorem rounded_batch {x : ℝ} (hx : 0≤x) :
    x≤((1+⌈x⌉₊:ℕ):ℝ) ∧ ((1+⌈x⌉₊:ℕ):ℝ)≤x+2 := by
  have hl := Nat.le_ceil x
  have hu := Nat.ceil_lt_add_one hx
  push_cast
  constructor <;> linarith

/-- Actual Gaussian exponent schedule for fresh per-window batches. -/
theorem phase_schedule {q v delta : ℝ} (hv : 0<v) (hd : 0<delta) (l : ℕ)
    (hq : 8*v*log (24*(2:ℝ)^l/delta)≤q) :
    6*exp (-q/(8*v))≤delta/(2:ℝ)^(l+2) := by
  have he : -q/(8*v)≤-log (24*(2:ℝ)^l/delta) := by
    apply (div_le_iff₀ (by positivity : 0<8*v)).mpr
    nlinarith
  have hb := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num : (0:ℝ)≤6)
  calc
    _ ≤ 6*exp (-log (24*(2:ℝ)^l/delta)) := hb
    _ = _ := by
      rw [exp_neg,exp_log (by positivity : 0<24*(2:ℝ)^l/delta),pow_add]
      field_simp
      <;> ring

/-- The independent confirmation batch is included rather than reusing the winner's score. -/
theorem final_schedule {q v delta : ℝ} (hv : 0<v) (hd : 0<delta)
    (hq : 2*v*log (2/delta)≤q) : exp (-q/(2*v))≤delta/2 := by
  have he : -q/(2*v)≤-log (2/delta) := by
    apply (div_le_iff₀ (by positivity : 0<2*v)).mpr
    nlinarith
  calc
    _ ≤ exp (-log (2/delta)) := exp_le_exp.mpr he
    _ = _ := by rw [exp_neg,exp_log (by positivity : 0<2/delta)];field_simp

/-- Exact finite geometric identities, including the zero-phase case L=1. -/
theorem half_sum_identity (s : ℕ) :
    (∑l∈Finset.range s,(1/2:ℝ)^l)+2*(1/2:ℝ)^s=2 := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [Finset.sum_range_succ,pow_succ];nlinarith

theorem weighted_half_identity (s : ℕ) :
    (∑l∈Finset.range s,(l:ℝ)*(1/2:ℝ)^l)+2*((s:ℝ)+1)*(1/2:ℝ)^s=2 := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [Finset.sum_range_succ,pow_succ];push_cast;nlinarith

theorem half_sums_bound (s : ℕ) :
    (∑l∈Finset.range s,(1/2:ℝ)^l)≤2 ∧
    (∑l∈Finset.range s,(l:ℝ)*(1/2:ℝ)^l)≤2 := by
  constructor
  · nlinarith [half_sum_identity s,pow_nonneg (by norm_num : (0:ℝ)≤1/2) s]
  · have hn : 0≤2*((s:ℝ)+1)*(1/2:ℝ)^s := by positivity
    linarith [weighted_half_identity s]

/-- The sum of all conditional elimination allowances is at most delta/2. -/
theorem total_phase_allowance {delta : ℝ} (hd : 0≤delta) (s : ℕ) :
    (∑l∈Finset.range s,delta/(2:ℝ)^(l+2))≤delta/2 := by
  have hp : ∀l,delta/(2:ℝ)^(l+2)=(delta/4)*(1/2:ℝ)^l := by
    intro l
    rw [pow_add,div_pow]
    field_simp
    <;> norm_num
  simp_rw [hp]
  rw [←Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (half_sums_bound s).1 (show 0≤delta/4 by positivity)
  nlinarith

/-- Fixed, fully charged budget; n_l and q_l are bounded for EVERY history. -/
theorem deterministic_call_budget (s : ℕ) (n q : ℕ→ℝ) {L A B : ℝ}
    (hL : 0≤L) (hA : 0≤A) (hB : 0≤B)
    (hn : ∀l<s,0≤n l ∧ n l≤2*L*(1/2:ℝ)^l)
    (hq : ∀l<s,0≤q l ∧ q l≤A+B*l) :
    (∑l∈Finset.range s,n l*q l)≤4*L*A+4*L*B := by
  have hh : (∑l∈Finset.range s,n l*q l)≤
      ∑l∈Finset.range s,2*L*(1/2:ℝ)^l*(A+B*l) := by
    apply Finset.sum_le_sum
    intro l hl
    exact mul_le_mul (hn l (Finset.mem_range.mp hl)).2 (hq l (Finset.mem_range.mp hl)).2
      (hq l (Finset.mem_range.mp hl)).1 (by positivity)
  have heq : (∑l∈Finset.range s,2*L*(1/2:ℝ)^l*(A+B*l))=
      (2*L*A)*(∑l∈Finset.range s,(1/2:ℝ)^l)+
      (2*L*B)*(∑l∈Finset.range s,(l:ℝ)*(1/2:ℝ)^l) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq] at hh
  have h1 := mul_le_mul_of_nonneg_left (half_sums_bound s).1 (show 0≤2*L*A by positivity)
  have h2 := mul_le_mul_of_nonneg_left (half_sums_bound s).2 (show 0≤2*L*B by positivity)
  nlinarith

theorem confidence_budget {lost signerr delta risk : ℝ}
    (hl : lost≤delta/2) (hs : signerr≤delta/2) (hr : risk≤lost+signerr) : risk≤delta := by linarith

end EvidenceSearch
#print axioms EvidenceSearch.matched_eight_tail
#print axioms EvidenceSearch.elimination_requires_false_highs
#print axioms EvidenceSearch.markov_fraction
#print axioms EvidenceSearch.phase_risk
#print axioms EvidenceSearch.phase_schedule
#print axioms EvidenceSearch.final_schedule
#print axioms EvidenceSearch.half_sum_identity
#print axioms EvidenceSearch.weighted_half_identity
#print axioms EvidenceSearch.half_sums_bound
#print axioms EvidenceSearch.total_phase_allowance
#print axioms EvidenceSearch.deterministic_call_budget
#print axioms EvidenceSearch.confidence_budget

#print axioms EvidenceSearch.rounded_batch
