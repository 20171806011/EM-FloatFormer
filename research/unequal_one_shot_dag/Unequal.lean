import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace UnequalPilot
open scoped BigOperators
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def flipOK (eta L u : K) (f : Bool) : Prop :=
  if f then L ≤ u ∧ u ≤ L+2*eta else u ≤ eta

/-- At a fixed positive shift below every right cap, independent bit flips
become a pointwise choice. At least one flip is forced by a minimum-noise output. -/
theorem no_cover_is_collision {I : Type*} (eta L : I → K) (u : K) (imin : I)
    (hmin : eta imin < u) (hcap : ∀ i, u ≤ L i+2*eta i) :
    (∃ f : I → Bool, (∃ i, f i = true) ∧ ∀ i, flipOK (eta i) (L i) u (f i)) ↔
      ∀ i, ¬ (eta i < u ∧ u < L i) := by
  constructor
  · rintro ⟨f, _, hf⟩ i ⟨ha,hb⟩
    have p := hf i
    cases h : f i <;> simp [flipOK, h] at p <;> linarith
  · intro noGap
    let f := fun i => decide (eta i < u)
    refine ⟨f, ⟨imin, by simp [f,hmin]⟩, ?_⟩
    intro i
    by_cases h : eta i < u
    · have hl : L i ≤ u := le_of_not_gt fun h' => noGap i ⟨h,h'⟩
      simp [f, flipOK, h, hl, hcap i]
    · simp [f, flipOK, h, le_of_not_gt h]

/-- An opposite flip is impossible at a nonnegative shift if L>0. -/
theorem no_negative_at_positive (u eta L : K) (hu : 0 ≤ u) (hl : 0 < L) :
    ¬ u ≤ -(L+eta)+eta := by
  intro hn
  linarith

theorem no_assignment_above_cap (eta L u : K) (e : 0 ≤ eta) (l : 0 < L)
    (h : L+2*eta < u) (f : Bool) : ¬ flipOK eta L u f := by
  cases f
  · change ¬ u ≤ eta
    intro hu
    linarith
  · change ¬ (L ≤ u ∧ u ≤ L+2*eta)
    intro hu
    exact (not_lt_of_ge hu.2) h

/-- The open interval on the right must overlap strictly, not meet merely at an endpoint. -/
theorem two_open_intervals_extend (a b c d x : K)
    (cb : c < b) (ax : a < x) (xd : x < d) :
    (a < x ∧ x < b) ∨ (c < x ∧ x < d) := by
  by_cases h : x<b
  · exact Or.inl ⟨ax,h⟩
  · exact Or.inr ⟨by linarith [le_of_not_gt h],xd⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem same_start_replace (a b b' x : K) (rr : b ≤ b')
    (in_short : a < x ∧ x < b) : a < x ∧ x < b' :=
  ⟨in_short.1, lt_of_lt_of_le in_short.2 rr⟩

theorem terminal_not_self_cap (eta L cap : K) (hη : 0 ≤ eta) (hr : cap < L) :
    cap < L+2*eta := by linarith

/-- If the cap falls before the terminal's start, the covered prefix, not
an allegedly nonempty terminal interval, justifies the construction. -/
theorem prefix_or_terminal (a t eps R x : K) (he : 0 < eps)
    (ax : a < x) (xr : x ≤ R) :
    (a < x ∧ x < t+eps) ∨ (t < x ∧ x < R+eps) := by
  by_cases h : x<t+eps
  · exact Or.inl ⟨ax,h⟩
  · exact Or.inr ⟨by linarith [le_of_not_gt h], by linarith⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cap_charge_on_the_edge {I : Type*} [DecidableEq I] (S : Finset I)
    (w a : I → K) (t : K) (j : I) :
    (∑ i ∈ S, (w i + (if i=j then t else 0))*a i) =
    (∑ i ∈ S, w i*a i) + (if j∈ S then t*a j else 0) := by
  classical
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  simpa only [eq_comm] using (Finset.sum_ite_eq' S j (fun i => t*a i))

theorem weighted_strict (w actual limit : K) (hw : 0 < w) (h : limit < actual) :
    w*limit < w*actual := mul_lt_mul_of_pos_left h hw

theorem example_shortest_cost : (8 : ℚ) + (1 + 2*(1/2) + 5*(1/4)) = 45/4 := by norm_num

#print axioms no_cover_is_collision
#print axioms no_negative_at_positive
#print axioms no_assignment_above_cap
#print axioms two_open_intervals_extend
#print axioms same_start_replace
#print axioms terminal_not_self_cap
#print axioms prefix_or_terminal
#print axioms cap_charge_on_the_edge
#print axioms weighted_strict
#print axioms example_shortest_cost
end UnequalPilot
