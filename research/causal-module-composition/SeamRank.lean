import SeamActive
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {V M : Type} [Fintype M]

def names (F : Channel V M) (v : V) : Finset M := univ.filter fun m => 0 < F.p v m

theorem names_mem (F : Channel V M) (v : V) (m : M) :
    m ∈ names F v ↔ 0 < F.p v m := by simp [names]

theorem names_sum (F : Channel V M) (v : V) : ∑ m ∈ names F v, F.p v m = 1 := by
  rw [← F.rows v]
  apply sum_subset (subset_univ _)
  intro m _ h
  exact le_antisymm (le_of_not_gt ((names_mem F v m).not.mp h)) (F.nn v m)

theorem exposure_names (F : Channel V M) (a b : V) :
    exposure F a b = ∑ m ∈ names F b, F.p a m := by rw [names,sum_filter];rfl

def Separating (F : Channel V M) (q : ℝ) : Prop := ∀ a b, a ≠ b → exposure F a b ≤ q

def Short (F : Channel V M) (q : ℝ) (d : ℕ) : Prop :=
  ∀ a, ∃ s : Finset M, s ⊆ names F a ∧ s.card ≤ d ∧ q < ∑ m ∈ s, F.p a m

theorem heavy_private {F : Channel V M} {q : ℝ} (h : Separating F q)
    {a b : V} {s : Finset M} (hs : q < ∑ m ∈ s, F.p a m) (hb : s ⊆ names F b) : a = b := by
  by_contra ne
  have le := h a b ne
  rw [exposure_names] at le
  exact (not_lt.mpr ((sum_le_sum_of_subset_of_nonneg hb (fun i _ _ => F.nn a i)).trans le)) hs

theorem private_markers {F : Channel V M} {q : ℝ} {d : ℕ} (h : Separating F q)
    (g : Short F q d) :
    ∃ f : V → Finset M, (∀ a, f a ⊆ names F a ∧ (f a).card ≤ d ∧
      q < ∑ m ∈ f a, F.p a m) ∧ ∀ a b, f a ⊆ f b → a = b := by
  let f := fun a => Classical.choose (g a)
  have spec (a) := Classical.choose_spec (g a)
  exact ⟨f,spec, fun a b hab => heavy_private h (spec a).2.2 (hab.trans (spec b).1)⟩

theorem marker_card [Fintype V] {F : Channel V M} {q : ℝ} {d : ℕ} (h : Separating F q)
    (g : Short F q d) : Fintype.card V ≤ ∑ i ∈ range (d+1), (Fintype.card M).choose i := by
  obtain ⟨f,hf,anti⟩ := private_markers h g
  let fam := (range (d+1)).biUnion fun i => powersetCard i (univ : Finset M)
  have hs : (univ.image f) ⊆ fam := by
    intro s hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr (hf v).2.1),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have inj : Function.Injective f := fun {_ _} he => anti _ _ (subset_of_eq he)
  have le := (card_le_card hs).trans card_biUnion_le
  simpa only [card_image_of_injective _ inj,card_powersetCard,card_univ] using le

omit [Fintype M] in
theorem top_subset (p : M → ℝ) (s : Finset M) (k : ℕ) (pos : 0 < k) (le : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ (k : ℝ) * (∑ i ∈ s, p i) ≤ s.card * ∑ i ∈ t, p i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases le.eq_or_lt with he|hl
    · exact ⟨s,Subset.rfl,he.symm,by rw [he]⟩
    obtain ⟨a,ha,hmin⟩ := exists_min_image s p (card_pos.mp (pos.trans hl))
    have card := card_erase_of_mem ha
    have hk : k ≤ (s.erase a).card := by omega
    obtain ⟨t,ht,hc,hs⟩ := ih _ (erase_ssubset ha) hk
    have lower : (s.card : ℝ) * p a ≤ ∑ i ∈ s, p i := by
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := s) hmin)
    have he : ((s.erase a).card : ℝ) = s.card - 1 := by
      rw [card,Nat.cast_sub (by omega),Nat.cast_one]
    have h₁ : ((s.erase a).card : ℝ) * (∑ i ∈ s, p i) ≤
        s.card * (∑ i ∈ s.erase a, p i) := by
      have e := sum_erase_add s p ha
      rw [he]
      nlinarith only [lower,congrArg (fun x => (s.card : ℝ)*x) e]
    refine ⟨t,ht.trans (erase_subset _ _),hc,?_⟩
    have hp : (0 : ℝ) < (s.erase a).card := Nat.cast_pos.mpr (pos.trans_le hk)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) s.card)]

theorem limited_short (F : Channel V M) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1) {d k : ℕ}
    (lim : ∀ a, (names F a).card ≤ d) (gap : q * d < k) : Short F q k := by
  intro a
  by_cases small : (names F a).card ≤ k
  · exact ⟨_,Subset.rfl,small,by rw [names_sum];exact lt⟩
  have hk : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg hq (Nat.cast_nonneg d)) gap)
  obtain ⟨s,hs,hk',h⟩ := top_subset (F.p a) (names F a) k hk (le_of_not_ge small)
  refine ⟨s,hs,hk'.le,?_⟩
  rw [names_sum,mul_one] at h
  have h' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lim a)) hq).trans_lt (gap.trans_le h)
  rw [mul_comm q] at h'
  exact lt_of_mul_lt_mul_left h' (Nat.cast_nonneg _)

theorem support_upper [Fintype V] (F : Channel V M) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1)
    (h : Separating F q) {d k : ℕ} (lim : ∀ a, (names F a).card ≤ d) (gap : q*d < k) :
    Fintype.card V ≤ ∑ i ∈ range (k+1), (Fintype.card M).choose i :=
  marker_card h (limited_short F hq lt lim gap)

def uniformFamily (B : V → Finset M) (n : ∀ v, 0 < (B v).card) : Channel V M where
  p v m := if m ∈ B v then 1 / ((B v).card : ℝ) else 0
  nn v m := by split <;> positivity
  rows v := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_pos.mpr (n v)).ne'

theorem uniform_support (B : V → Finset M) (n : ∀ v, 0 < (B v).card) (v : V) :
    names (uniformFamily B n) v = B v := by
  ext x
  rw [names_mem]
  have hn : (0 : ℝ) < (B v).card := Nat.cast_pos.mpr (n v)
  by_cases h : x ∈ B v <;> simp [uniformFamily,h,hn]

theorem uniform_exposure (B : V → Finset M) (n : ∀ v, 0 < (B v).card) (a b : V) :
    exposure (uniformFamily B n) a b = ((B a ∩ B b).card : ℝ)/(B a).card := by
  rw [exposure_names,uniform_support]
  simp only [uniformFamily,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  rw [inter_comm]
  ring

theorem packing_wins (B : V → Finset M) (n : ∀ v, 0 < (B v).card)
    {q : ℝ} (over : ∀ v w, v ≠ w → ((B v ∩ B w).card : ℝ) ≤ q * (B v).card) :
    Separating (uniformFamily B n) q := by
  intro v w h
  rw [uniform_exposure]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (n v))).mpr (over v w h)

end Seam

#print axioms Seam.names_mem
#print axioms Seam.names_sum
#print axioms Seam.exposure_names
#print axioms Seam.heavy_private
#print axioms Seam.private_markers
#print axioms Seam.marker_card
#print axioms Seam.top_subset
#print axioms Seam.limited_short
#print axioms Seam.support_upper
#print axioms Seam.uniform_support
#print axioms Seam.uniform_exposure
#print axioms Seam.packing_wins
