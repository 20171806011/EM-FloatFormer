import FirstRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Drift
noncomputable section
open Finset

def penalty (b k : ℝ) := (2*b - 1)*k
def geometric (b k : ℝ) := (b + 2*penalty b k)/(1+3*penalty b k)
def value (b k : ℝ) := max (3/4) (geometric b k)

theorem penalty_nonneg {b k : ℝ} (hb : 1 ≤ 2*b) (hk : 0 ≤ k) :
    0 ≤ penalty b k := mul_nonneg (sub_nonneg.mpr hb) hk

theorem mixture (b k : ℝ) (hb : 1 ≤ 2*b) (hk : 0 ≤ k) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      p*b + (1-p)*(2/3) = geometric b k ∧
      ∀ t, t ≤ penalty b k → geometric b k ≤ p*(b-t) + (1-p) := by
  have hn := penalty_nonneg hb hk
  have hd : 0 < 1 + 3 * penalty b k := by positivity
  let p := 1 / (1 + 3 * penalty b k)
  have hp : 0 ≤ p := by unfold p; positivity
  refine ⟨p,hp,?_,?_,?_⟩
  · exact (div_le_iff₀ hd).mpr (by linarith)
  · unfold geometric p
    field_simp
    ring
  · intro t ht
    have he : geometric b k = p*(b-penalty b k)+(1-p) := by
      unfold geometric p
      field_simp
      ring
    rw [he]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) hp) _

theorem local_mixture :
    ((3/4 : ℝ)*1 + (1/4)*0 = 3/4) ∧ ((3/4 : ℝ)*(2/3)+(1/4)*1 = 3/4) := by
  norm_num

/-- The same dual class weights work for every deterministic tape. -/
theorem common_prior (b k : ℝ) (hb : 1 ≤ 2*b) (hb' : b ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ k ≤ a ∧
      max (1+2*a) ((1+3*a)*b - penalty b k) ≤ (1+3*a)*value b k := by
  have ht := penalty_nonneg hb hk
  by_cases h : 4*b-3 ≤ penalty b k
  · refine ⟨1,by norm_num,le_rfl,hk',?_⟩
    have hv : (3/4 : ℝ) ≤ value b k := le_max_left _ _
    apply max_le <;> linarith
  · have hp : 0 < 3*b - 2 := by linarith
    let a := (1-b+penalty b k)/(3*b-2)
    have ha : 0 ≤ a := div_nonneg (by linarith) hp.le
    have hu : a ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have hl : k ≤ a := by
      apply (le_div_iff₀ hp).mpr
      unfold penalty
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') hk]
    have he : a * (3*b-2) = 1-b+penalty b k := div_mul_cancel₀ _ hp.ne'
    have hj : (1+3*a)*b - penalty b k = 1+2*a := by linarith
    have hd : 0 < 1+3*penalty b k := by positivity
    have hv : 1+2*a = (1+3*a)*geometric b k := by
      unfold geometric
      rw [← mul_div_assoc (1+3*a)]
      apply (eq_div_iff hd.ne').mpr
      linarith
    refine ⟨a,ha,hu,hl,?_⟩
    rw [hj,max_self,hv]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- A uniform bound on a complete tape mixture, including policies using
no group read or a second group read. The only channel premises are Split. -/
theorem tape_converse {R : Type} [Fintype R] (b k : ℝ)
    (hb : 1 ≤ 2*b) (hb' : b ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (w : R → ℝ) (nn : ∀ r, 0 ≤ w r) (norm : ∑ r, w r = 1)
    (p : R → Law) (d : R → Leaf → Class) (hp : ∀ r, Valid (p r))
    (split : ∀ r, (∀ a : ℝ, 0 ≤ a → a ≤ 1 → Split (p r) 1 a) ∨ Split (p r) b k)
    (s : ℝ) (succ : ∀ i, s ≤ ∑ r, w r * score (p r) (d r) i) :
    s ≤ value b k := by
  obtain ⟨a,ha,hu,hl,hm⟩ := common_prior b k hb hb' hk hk'
  have hdet (r : R) : total (p r) (d r) a ≤ (1 + 3*a)*value b k := by
    apply le_trans _ hm
    rcases split r with h|h
    · exact le_max_of_le_left (local_bound _ (hp r) _ a ha hu (h a ha hu))
    · exact split_bound _ (hp r) _ a b k ha hu hl hb h
  have hsum : (∑ r, w r * total (p r) (d r) a) ≤ (1+3*a)*value b k := by
    apply le_trans (sum_le_sum (s := univ) fun r _ =>
      mul_le_mul_of_nonneg_left (hdet r) (nn r))
    rw [← sum_mul,norm,one_mul]
  have he : (∑ r, w r * total (p r) (d r) a) =
      (∑ r, w r * score (p r) (d r) none) +
        a * ∑ i : Site, ∑ r, w r * score (p r) (d r) (some i) := by
    unfold total
    rw [sum_comm (s := (univ : Finset Site))]
    simp only [mul_add,mul_sum,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hsum
  have hact : 3*s ≤ ∑ i : Site, ∑ r, w r * score (p r) (d r) (some i) := by
    apply le_trans _ (sum_le_sum (s := (univ : Finset Site)) fun i _ => succ (some i))
    simp [Site]
  apply le_of_mul_le_mul_left _ (show 0 < 1+3*a by positivity)
  linarith [succ none,mul_le_mul_of_nonneg_left hact ha]

theorem clean_threshold (b k : ℝ) (hb : 3/4 < b) (hk : 0 ≤ k) :
    value b k = b ↔ k = 0 := by
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hn)
    have ht : 0 < penalty b k := mul_pos (by linarith) hpos
    have hg : geometric b k < b := by
      unfold geometric
      apply (div_lt_iff₀ (by positivity : 0 < 1+3*penalty b k)).mpr
      nlinarith [mul_pos (show 0 < 3*b-2 by linarith) ht]
    exact (ne_of_lt (max_lt hb hg)) h
  · intro e
    rw [e]
    simp [value,geometric,penalty,max_eq_right hb.le]

theorem improvement_test (b k : ℝ) (hb : 1 ≤ 2*b) (hk : 0 ≤ k) :
    3/4 < value b k ↔ penalty b k < 4*b-3 := by
  unfold value geometric
  have hn := penalty_nonneg hb hk
  rw [lt_max_iff,lt_div_iff₀ (by positivity : 0 < 1+3*penalty b k)]
  constructor
  · rintro (h|h) <;> linarith
  · intro h; right; linarith

end
end Drift
#print axioms Drift.penalty_nonneg
#print axioms Drift.mixture
#print axioms Drift.local_mixture
#print axioms Drift.common_prior
#print axioms Drift.tape_converse
#print axioms Drift.clean_threshold
#print axioms Drift.improvement_test
