import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Independent publication checks. Lean 4.36.0, mathlib v4.36.0.
   These lemmas cover the stated steps only. -/
namespace PublicationChecks

/- 01. For a fixed three-bit syndrome and a specified (possibly zero)
   error coordinate, exactly one of the eight dither seeds realizes it. -/
theorem dither (s t : BitVec 3) : ∃! x : BitVec 3, s ^^^ x = t := by
  refine ⟨s ^^^ t, ?_, ?_⟩
  · change s ^^^ (s ^^^ t) = t
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · intro x hx
    rw [← hx]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/- 02. Groups (cap, length) are in reverse chronological order.
   dp xs x is the disjoint-interval optimum with x extra units of
   length at the end and no new start. A final interval either starts
   at the last group or a previous start can use the extra length. -/
def dp : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (r,g)::xs, x => max (dp xs (g+x)) (dp xs 0 + min r (g+x))

def scan : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0,0)
  | (r,g)::xs =>
    let (d,u) := scan xs
    (d + min g (max r u), max r u - g)

theorem scan_extended (xs : List (ℕ × ℕ)) (x : ℕ) :
    dp xs x = (scan xs).1 + min x (scan xs).2 := by
  induction xs generalizing x with
  | nil => simp [dp, scan]
  | cons a xs ih =>
    rcases a with ⟨r,g⟩
    rw [dp, ih (g+x), ih 0, scan]
    simp only [Nat.zero_min, Nat.add_zero]
    omega

theorem scan_optimal (xs : List (ℕ × ℕ)) : dp xs 0 = (scan xs).1 := by
  simpa using scan_extended xs 0

/- 03. The real-valued signed projection is additive. The argument
   applies to the uniform q preimages for any nontrivial qth root. -/
theorem signed_sum {K : Type*} [Field K] (q : ℕ) (z a : K)
    (L : K →+ ℝ) (hq : z ^ q = 1) (hne : z ≠ 1) :
    ∑ i ∈ Finset.range q, L (a * z ^ i) = 0 := by
  have h : (∑ i ∈ Finset.range q, z ^ i) * (z - 1) = 0 := by
    rw [geom_sum_mul, hq, sub_self]
  have hz := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  rw [← map_sum, ← Finset.mul_sum, hz, mul_zero, map_zero]

theorem unsigned_counterexample : |(1 : ℝ)| + |(-1 : ℝ)| ≠ 0 := by norm_num

/- 04. For b distinct reads in r nonempty sessions of capacity m+1,
   the deficit b-r is bounded by t-ceil(t/(m+1)) even if b < t. -/
theorem fixed_budget (m b r t : ℕ) (hb : b ≤ t) (hc : b ≤ r * (m+1)) :
    b-r ≤ t - (t+m)/(m+1) := by
  have hd : (t+m)/(m+1) ≤ r+(t-b) := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m+1)).mpr
    rw [Nat.succ_mul, Nat.add_mul r, Nat.mul_add (t-b), Nat.mul_one]
    omega
  omega

theorem common_mass (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) :
    min (z/a) (z/b) = z / max a b := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, min_eq_right (div_le_div_of_nonneg_left hz ha h)]
  · rw [max_eq_left h, min_eq_left (div_le_div_of_nonneg_left hz hb h)]

/- 05. At N=1 the unrestricted gain formula is exactly the direct-query
   gain 1 - 1/M. No strict one-bit separation follows there. -/
theorem one_task (M : ℝ) (hm : 1 < M) :
    1/M + (1-1/(M-1)) * (1-(1-(M-1)/M)^1) = 1-1/M := by
  have hm0 : M ≠ 0 := by linarith
  have hm1 : M-1 ≠ 0 := by linarith
  field_simp
  ring

/- R304-I. Arithmetic contradiction in the fixed-depth converse and
   the summation coefficient used for k >= 2 (using ln 2 < 0.694). -/
theorem deepest (b p x : ℝ) (hb : b < 0.063) (hp : p < 0.2725)
    (hx : 0 < x) : 0.418*x < (1-b)*(1-2*p)*x := by
  apply mul_lt_mul_of_pos_right _ hx
  nlinarith [mul_pos (show 0 < 0.063-b by linarith) (show 0 < 0.2725-p by linarith)]

theorem kl_cost (k l : ℝ) (hk : 2 ≤ k) (hl : l ≤ 0.694) :
    50*k*l/0.24+100 ≤ 195*k := by
  rw [← le_sub_iff_add_le, div_le_iff₀ (show (0:ℝ) < 0.24 by norm_num)]
  nlinarith [mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ 0.694-l by linarith)]

/- R304-II. 64 equally likely inputs generate one output with 56
   preimages and eight with one each. Entropy in nats is below 3 ln 2.
   The support has 9 elements. -/
theorem entropy_not_cardinality :
    8+1 > (2:ℕ)^3 ∧ 56+8 = (2:ℕ)^6 ∧
    (56/64 : ℝ) * Real.log (64/56) + 8*(1/64)*Real.log 64 < 3 * Real.log 2 := by
  refine ⟨by decide,by decide,?_⟩
  have h := Real.log_lt_log (show (0:ℝ) < 64/56 by norm_num) (show (64:ℝ)/56 < 2 by norm_num)
  have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hh : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2^(6:ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hh]
  linarith

#print axioms dither
#print axioms scan_extended
#print axioms scan_optimal
#print axioms signed_sum
#print axioms unsigned_counterexample
#print axioms fixed_budget
#print axioms common_mass
#print axioms one_task
#print axioms deepest
#print axioms kl_cost
#print axioms entropy_not_cardinality
end PublicationChecks
