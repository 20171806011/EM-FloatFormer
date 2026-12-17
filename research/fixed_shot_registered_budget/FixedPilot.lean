import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FixedPilot
open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A single flipped drive at or below the owner threshold aliases alongside
arbitrarily many unchanged registered outputs. -/
theorem singleton_coexist (a eta B : K) (he : 0 ≤ eta) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (h : a ≤ eta + min B eta) :
    ∃ u, 0 ≤ u ∧ u ≤ B ∧ u ≤ eta ∧ a - eta ≤ u ∧ u ≤ a + eta := by
  have hbe := min_le_right B eta
  have hbb := min_le_left B eta
  refine ⟨max 0 (a-eta), le_max_left _ _, max_le hB (by linarith),
    max_le he (by linarith), le_max_right _ _, max_le (by linarith) (by linarith)⟩

/-- Mixed signs and zeros do not spoil a collision if the two extremes are
bracketed in width at most twice the local radius. -/
theorem mixed_sign_midpoint (L U eta : K) (hL : L ≤ 0) (hU : 0 ≤ U)
    (span : U-L ≤ 2*eta) :
    -eta ≤ (L+U)/2 ∧ (L+U)/2 ≤ eta ∧
      (∀ d, L ≤ d → d ≤ U → d-eta ≤ (L+U)/2 ∧ (L+U)/2 ≤ d+eta) := by
  constructor
  · linarith
  constructor
  · linarith
  intro d hl hu
  constructor <;> linarith

/-- At exact interval equality an aligned group can still collide. -/
theorem aligned_closed_collision (l h eta B : K)
    (h0 : eta ≤ l) (h1 : l ≤ h) (h2 : h ≤ B+eta) (h3 : h-l ≤ 2*eta) :
    ∃ u, 0 ≤ u ∧ u ≤ B ∧ ∀ d, l ≤ d → d ≤ h → d-eta ≤ u ∧ u ≤ d+eta := by
  refine ⟨h-eta, by linarith, by linarith, ?_⟩
  intro d hl hu
  constructor <;> linarith

theorem aligned_surcharge (l h eta B : K) (hl : 2*eta < l)
    (separates : B+eta < h ∨ 2*eta < h-l) :
    2*eta + min (B-eta) (2*eta) < h := by
  rcases separates with h | h
  · have hh := min_le_left (B-eta) (2*eta)
    linarith
  · have hh := min_le_right (B-eta) (2*eta)
    linarith

/-- On a zero-reference reading the shared shift is bounded by the reference's
ordinary local error; drive strictly above the threshold forbids every flip. -/
theorem dark_threshold (u a eta B : K) (hη : u ≤ eta) (hB : u ≤ B)
    (h : eta + min B eta < a) : ¬ a-eta ≤ u := by
  intro t
  have hu := le_min hB hη
  linarith

theorem aligned_margins (eta A eps : K) (he : 0 < eps) :
    (A=2*eta → 2*eta < (2*eta+A+2*eps)-(2*eta+eps)) ∧
    (∀ B : K, A=B-eta → B+eta < 2*eta+A+2*eps) := by
  constructor
  · intro h
    linarith
  · intro B h
    linarith

/-- A lower bound based on total amplitudes can be weighted using the
least reciprocal gain in the charged group, not a global worst gain. -/
theorem weighted_group {I : Type*} (s : Finset I) (a w : I → K) (wmin A : K)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, wmin ≤ w i)
    (hw0 : 0 ≤ wmin) (hA : A ≤ ∑ i ∈ s, a i) :
    wmin*A ≤ ∑ i ∈ s, w i * a i := calc
  wmin*A ≤ wmin * (∑ i ∈ s, a i) := mul_le_mul_of_nonneg_left hA hw0
  _ = ∑ i ∈ s, wmin*a i := by rw [Finset.mul_sum]
  _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (ha i hi))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Owner excess and nonowner amplitude are disjoint ledgers. -/
theorem split_cost {I : Type*} [DecidableEq I] (own extra : Finset I) (cost : I → K)
    (disj : Disjoint own extra) :
    (∑ i ∈ own ∪ extra, cost i) = (∑ i ∈ own, cost i) + ∑ i ∈ extra, cost i :=
  Finset.sum_union disj

/-- More than k(M−1) owners force genuinely full, pairwise disjoint groups. -/
theorem full_group_count (n k M f : ℕ) (hM : 1 ≤ M) (hf : f ≤ k)
    (cap : n ≤ (k-f)*(M-1) + f*M) : n-k*(M-1) ≤ f := by
  have h : M = M-1+1 := by omega
  have hk : k - f + f = k := by omega
  have expand : (k-f)*(M-1) + f*M = k*(M-1)+f := calc
    _ = (k-f)*(M-1) + (f*(M-1)+f) := by conv_lhs => rw [show f*M=f*(M-1)+f by calc
      f*M = f*(M-1+1) := congrArg (fun z => f*z) h
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]]
    _ = (k-f+f)*(M-1)+f := by rw [Nat.add_mul, Nat.add_assoc]
    _ = _ := by rw [hk]
  rw [expand] at cap
  omega

theorem example_19_amplitudes :
    (38+2*(19-5*3) : ℕ) = 46 ∧ (38+2*(19-6*3) : ℕ) = 40 ∧
    (38+2*(19-7*3) : ℕ) = 38 := by decide

theorem example_19_setup : (40+6*3 : ℕ) < 46+5*3 ∧ (40+6*3 : ℕ) < 38+7*3 := by decide

theorem endpoint_B_eq_eta (eta : K) (he : 0 ≤ eta) :
    2*eta-eta ≤ eta ∧ eta ≤ 2*eta+eta ∧ -eta ≤ eta := by
  constructor
  · linarith
  constructor <;> linarith

theorem endpoint_B_eq_three_eta (eta : K) (he : 0 ≤ eta) :
    2*eta-eta ≤ 3*eta ∧ 3*eta ≤ 2*eta+eta ∧ 4*eta-eta ≤ 3*eta ∧ 3*eta ≤ 4*eta+eta := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms singleton_coexist
#print axioms mixed_sign_midpoint
#print axioms aligned_closed_collision
#print axioms aligned_surcharge
#print axioms dark_threshold
#print axioms aligned_margins
#print axioms weighted_group
#print axioms split_cost
#print axioms full_group_count
#print axioms example_19_amplitudes
#print axioms example_19_setup
#print axioms endpoint_B_eq_eta
#print axioms endpoint_B_eq_three_eta
end FixedPilot
