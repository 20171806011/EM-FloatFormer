import NullTree

/-! Sharp pathwise certificates; the selected and ideal slots may both vary
from one realized path to another. Coefficients include their query signs. -/
noncomputable section
namespace Packet
open Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem crossing (S U : Finset I) (b d : I → ℝ) (lo hi : ℝ)
    (hcap : U.card ≤ S.card) (hp : 0 ≤ hi)
    (hlo : ∀ i ∈ S \ U, lo ≤ (d i)^2)
    (hhi : ∀ i ∈ U \ S, (b i)^2 ≤ hi) :
    (S \ U).card * lo ≤ ∑ i ∈ S \ U, (d i)^2 ∧
    ∑ i ∈ U \ S, (b i)^2 ≤ (S \ U).card * hi := by
  constructor
  · simpa using (sum_le_sum hlo)
  · calc
      _ ≤ ∑ _i ∈ U \ S, hi := sum_le_sum hhi
      _ = (↑(U \ S).card : ℝ) * hi := by simp
      _ ≤ _ := by
        have hc : (U \ S).card ≤ (S \ U).card := card_sdiff_le_card_sdiff_iff.mpr hcap
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp

omit [Fintype I] in
theorem split_score (S U : Finset I) (d : I → ℝ) :
    ∑ i ∈ S, d i = (∑ i ∈ S \ U, d i) + ∑ i ∈ S ∩ U, d i := by
  rw [← sum_union (disjoint_sdiff_inter S U),sdiff_union_inter]

omit [Fintype I] in
theorem top_menu (S U : Finset I) (b d : I → ℝ) (lo hi : ℝ)
    (hcap : U.card ≤ S.card) (hp : 0 ≤ hi)
    (hlo : ∀ i ∈ S \ U, lo ≤ (d i)^2)
    (hhi : ∀ i ∈ U \ S, (b i)^2 ≤ hi)
    (hcommon : ∀ i ∈ S ∩ U, (b i)^2 ≤ (d i)^2) :
    (S \ U).card * (lo - hi) ≤ (∑ i ∈ S, (d i)^2) - ∑ i ∈ U, (b i)^2 := by
  obtain ⟨hl,hu⟩ := crossing S U b d lo hi hcap hp hlo hhi
  rw [split_score S U (fun i => (d i)^2), split_score U S (fun i => (b i)^2), inter_comm U S]
  linarith [sum_le_sum hcommon]

theorem whole_split (S U : Finset I) (b d : I → ℝ)
    (hb : ∀ i, i ∉ U → b i = 0) (hd : ∀ i, i ∉ S → d i = 0) :
    (∑ i, (b i-d i)^2) =
      (∑ i ∈ S \ U, (d i)^2) + (∑ i ∈ U \ S, (b i)^2) + ∑ i ∈ S ∩ U, (b i-d i)^2 := by
  have h0 : ∑ i, (b i-d i)^2 = ∑ i ∈ S ∪ U, (b i-d i)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hn
    simp only [mem_union,not_or] at hn
    simp [hb i hn.2,hd i hn.1]
  have h1 : (S ∪ U) \ U = S \ U := by ext; simp
  have h2 : (S ∪ U) ∩ U = U := by ext; simp
  rw [h0,split_score (S ∪ U) U (fun i => (b i-d i)^2), h1,h2,
    split_score U S (fun i => (b i-d i)^2), inter_comm U S, ← add_assoc]
  congr 2
  · apply sum_congr rfl
    intro i hi
    simp [hb i (mem_sdiff.mp hi).2]
  · apply sum_congr rfl
    intro i hi
    simp [hd i (mem_sdiff.mp hi).2]

theorem slot_stability (S U : Finset I) (b d : I → ℝ) (u : ℝ)
    (hcap : U.card ≤ S.card) (hu : 0 ≤ u)
    (hlo : ∀ i ∈ S \ U, 25*u ≤ (d i)^2)
    (hhi : ∀ i ∈ U \ S, (b i)^2 ≤ 9*u)
    (hcom : ∀ i ∈ S ∩ U, (b i)^2 ≤ b i*d i)
    (hb : ∀ i, i ∉ U → b i = 0) (hd : ∀ i, i ∉ S → d i = 0) :
    (∑ i, (b i-d i)^2) ≤ 17/8 * ((∑ i, (d i)^2) - ∑ i, (b i)^2) := by
  obtain ⟨hl,hb'⟩ := crossing S U b d (25*u) (9*u) hcap (by linarith) hlo hhi
  have he : ∑ i, (d i)^2 = ∑ i ∈ S, (d i)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [hd i hi]
  have hf : ∑ i, (b i)^2 = ∑ i ∈ U, (b i)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [hb i hi]
  have hj : ∑ i ∈ S ∩ U, (b i-d i)^2 ≤
            ∑ i ∈ S ∩ U, ((d i)^2 - (b i)^2) := by
    apply sum_le_sum
    intro i hi
    nlinarith [hcom i hi]
  rw [sum_sub_distrib] at hj
  have hj' : 0 ≤ ∑ i ∈ S ∩ U, (b i-d i)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  rw [whole_split S U b d hb hd, he, hf, split_score S U (fun i => (d i)^2),
    split_score U S (fun i => (b i)^2), inter_comm U S]
  linarith

namespace Tape

def budget (s : ℝ) : Tape → Prop
  | .leaf _ => s ≤ 0
  | .step b d l r =>
    let s' := s + ((b-d)^2 - 17/8 * (d^2 - b^2))
    budget s' l ∧ budget s' r

theorem integrated (t : Tape) (s : ℝ) (h : budget s t) :
    s + energy (fun b d => (b-d)^2) t ≤
      17/8 * (energy (fun _ d => d^2) t - energy (fun b _ => b^2) t) := by
  induction t generalizing s with
  | leaf f => simpa [energy] using (show s ≤ 0 from h)
  | step b d l r hl hr =>
    simp only [budget] at h
    rw [energy,energy,energy]
    linarith [hl _ h.1,hr _ h.2]

theorem oracle_comparison (t : Tape) (h : budget 0 t) :
    idealError 0 t ≤ 25/8 * (risk 0 t - (1 - energy (fun _ d => d^2) t)) := by
  exact regret t (by simpa only [zero_add] using integrated t 0 h)

end Tape
end Packet
