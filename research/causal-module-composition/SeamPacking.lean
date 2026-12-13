import SeamRank

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {M V : Type} [Fintype M]

def Packed (B : Finset (Finset M)) (k : ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card < k

omit [Fintype M] in
theorem maximal_packing (T : Finset (Finset M)) {d k : ℕ}
    (hd : ∀ t ∈ T, t.card = d) (hk : k ≤ d) :
    ∃ B ⊆ T, Packed B k ∧ ∀ a ∈ T, ∃ b ∈ B, k ≤ (a ∩ b).card := by
  let family := T.powerset.filter fun b => Packed b k
  have empty : (∅ : Finset (Finset M)) ∈ family := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Packed]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image family Finset.card ⟨_,empty⟩
  obtain ⟨bh,g⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp bh
  refine ⟨B,sub,g,?_⟩
  intro a ha
  by_contra bad
  have small (b) (hb : b ∈ B) : (a ∩ b).card < k :=
    lt_of_not_ge fun e => bad ⟨b,hb,e⟩
  have an : a ∉ B := by
    intro e
    have q := small a e
    rw [inter_self,hd a ha] at q
    exact not_le.mpr q hk
  have add : insert a B ∈ family := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset ha sub),?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | hx'
    · rcases mem_insert.mp hy with rfl|hy
      · exact False.elim (ne rfl)
      exact small y hy
    rcases mem_insert.mp hy with rfl|hy
    · rw [inter_comm]
      exact small x hx'
    exact g x hx' y hy ne
  have le := hmax _ add
  rw [card_insert_of_notMem an] at le
  omega

def extensions (M : Type) [Fintype M] (d : ℕ) (s : Finset M) : Finset (Finset M) :=
  ((univ \ s).powersetCard (d - s.card)).image (fun t => s ∪ t)

theorem extension_count (s : Finset M) (d : ℕ) :
    (extensions M d s).card ≤ (Fintype.card M - s.card).choose (d - s.card) := by
  unfold extensions
  apply le_trans card_image_le
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ]

theorem extension_covers (s a : Finset M) {d : ℕ} (hs : s ⊆ a) (ha : a.card = d) :
    a ∈ extensions M d s := by
  refine mem_image.mpr ⟨a \ s,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hs⟩
  · exact sdiff_subset_sdiff_left _ (subset_univ _)
  · rw [card_sdiff_of_subset hs,ha]

def nearby (d k : ℕ) (b : Finset M) : Finset (Finset M) :=
  (b.powersetCard k).biUnion (extensions M d)

theorem nearby_count (b : Finset M) {d : ℕ} (k : ℕ) (hb : b.card = d) :
    (nearby d k b).card ≤ d.choose k * (Fintype.card M-k).choose (d-k) := by
  unfold nearby
  apply le_trans card_biUnion_le
  have le (s) (h : s ∈ b.powersetCard k) :
      (extensions M d s).card ≤ (Fintype.card M-k).choose (d-k) := by
    rw [← (mem_powersetCard.mp h).2]
    exact extension_count s d
  apply le_trans (sum_le_sum le)
  rw [sum_const,smul_eq_mul,card_powersetCard,hb]

theorem neighbors (a b : Finset M) {d k : ℕ} (ha : a.card = d) (over : k ≤ (a ∩ b).card) :
    a ∈ nearby d k b := by
  obtain ⟨s,hs,eq⟩ := exists_subset_card_eq over
  exact mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨hs.trans inter_subset_right,eq⟩,
    extension_covers s a (hs.trans inter_subset_left) ha⟩

theorem packing_size (M : Type) [Fintype M] {d k : ℕ} (hk : k ≤ d) (hd : d ≤ Fintype.card M) :
    ∃ B : Finset (Finset M), (∀ s ∈ B, s.card = d) ∧ Packed B k ∧
      (Fintype.card M).choose k ≤ B.card * (d.choose k)^2 := by
  let T := powersetCard d (univ : Finset M)
  have full (a : Finset M) (h : a ∈ T) := (mem_powersetCard.mp h).2
  obtain ⟨B,sub,pack,cover⟩ := maximal_packing T full hk
  have hb (s) (hs : s ∈ B) := full s (sub hs)
  refine ⟨B,hb,pack,?_⟩
  have hT : T ⊆ B.biUnion (nearby d k) := by
    intro a ha
    obtain ⟨b,hm,h₀⟩ := cover a ha
    exact mem_biUnion.mpr ⟨b,hm,neighbors a b (full a ha) h₀⟩
  have bound := ((card_le_card hT).trans card_biUnion_le).trans
    (sum_le_sum (fun b h => nearby_count b k (hb b h)))
  unfold T at bound
  rw [card_powersetCard,card_univ,sum_const,smul_eq_mul] at bound
  have pos := Nat.choose_pos (Nat.sub_le_sub_right hd k)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← Nat.choose_mul hk]
  exact (Nat.mul_le_mul_right (d.choose k) bound).trans (by ring_nf;exact le_rfl)

theorem construct_separating (M : Type) [Fintype M] {d k : ℕ} {q : ℝ}
    (pos : 0 < d) (hk : k ≤ d) (hd : d ≤ Fintype.card M) (risk : ((k-1 : ℕ) : ℝ) ≤ q*d) :
    ∃ B : Finset (Finset M), (Fintype.card M).choose k ≤ B.card * (d.choose k)^2 ∧
      ∃ F : Channel B M, (∀ b, (names F b).card = d) ∧ Separating F q := by
  obtain ⟨B,hB,hp,hn⟩ := packing_size M hk hd
  let C : B → Finset M := fun b => b.val
  have count (b : B) : (C b).card = d := hB _ b.property
  have nonempty (b : B) : 0 < (C b).card := by rw [count];exact pos
  refine ⟨B,hn,uniformFamily C nonempty,fun b => by rw [uniform_support,count],
    packing_wins C nonempty ?_⟩
  intro a b ne
  rw [count]
  have bound : (C a ∩ C b).card < k :=
    hp _ a.property _ b.property (fun e => ne (Subtype.ext e))
  exact (Nat.cast_le.mpr (show (C a ∩ C b).card ≤ k-1 by omega)).trans risk

end Seam

#print axioms Seam.maximal_packing
#print axioms Seam.extension_count
#print axioms Seam.extension_covers
#print axioms Seam.nearby_count
#print axioms Seam.neighbors
#print axioms Seam.packing_size
#print axioms Seam.construct_separating
