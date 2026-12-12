import SeamRank

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {V M : Type} [Fintype M] [Fintype V]

theorem one_card {F : Channel V M} {q : ℝ} (hn : 0 ≤ q)
    (h : Separating F q) (g : Short F q 1) : Fintype.card V ≤ Fintype.card M := by
  obtain ⟨f,hf,anti⟩ := private_markers h g
  have singleton (a) : ∃ m, f a = {m} := by
    apply card_eq_one.mp
    have u := (hf a).2.1
    have l := (hf a).2.2
    have ne : (f a).card ≠ 0 := by
      intro he
      rw [card_eq_zero.mp he,sum_empty] at l
      exact not_lt.mpr hn l
    omega
  let m := fun a => Classical.choose (singleton a)
  have hm (a) : f a = {m a} := Classical.choose_spec (singleton a)
  refine Fintype.card_le_of_injective m ?_
  intro a b e
  exact anti a b (by rw [hm a,hm b,e])

theorem pair_count (u v : ℕ) :
    u + v.choose 2 ≤ max (u+v) ((u+v).choose 2) := by
  by_cases hv : v = 0
  · subst v
    simp
  apply le_trans _ (le_max_right _ _)
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_add u v,Nat.choose_succ_succ (u+v) 1,Nat.choose_one_right]
    change u+1+v.choose 2 ≤ u+v+(u+v).choose 2
    omega

theorem two_card {F : Channel V M} {q : ℝ} (hn : 0 ≤ q)
    (h : Separating F q) (g : Short F q 2) :
    Fintype.card V ≤ max (Fintype.card M) ((Fintype.card M).choose 2) := by
  obtain ⟨f,hf,anti⟩ := private_markers h g
  have inj : Function.Injective f := fun {_ _} e => anti _ _ (subset_of_eq e)
  have nz (a : V) : (f a).Nonempty := by
    by_contra he
    have l := (hf a).2.2
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at l
    exact not_lt.mpr hn l
  let first := fun a => Classical.choose (nz a)
  have mem (a : V) : first a ∈ f a := Classical.choose_spec (nz a)
  let S := univ.filter fun a => (f a).card = 1
  let T := univ.filter fun a => ¬(f a).card = 1
  let W := S.image first
  have sing (a : V) (ha : a ∈ S) : f a = {first a} := by
    obtain ⟨m,hm⟩ := card_eq_one.mp (mem_filter.mp ha).2
    have he := mem a
    rw [hm,mem_singleton] at he
    rw [hm,he]
  have cardW : W.card = S.card := by
    apply card_image_iff.mpr
    intro a ha b hb e
    exact inj (by rw [sing a ha,sing b hb,e])
  have subset : T.image f ⊆ (univ \ W).powersetCard 2 := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have nn := card_pos.mpr (nz a)
    have hu := (hf a).2.1
    have hh := (mem_filter.mp ha).2
    refine mem_powersetCard.mpr ⟨?_,by omega⟩
    intro m hm
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    have e := anti b a (by rw [sing b hb];exact singleton_subset_iff.mpr hm)
    subst b
    exact hh (mem_filter.mp hb).2
  have bound := card_le_card subset
  rw [card_image_of_injective T inj,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,cardW] at bound
  have sum : S.card + T.card = Fintype.card V :=
    (card_filter_add_card_filter_not (s := univ) (fun a => (f a).card = 1)).trans card_univ
  have le := card_le_univ W
  rw [cardW] at le
  have eq := pair_count S.card (Fintype.card M - S.card)
  rw [Nat.add_sub_cancel' le] at eq
  rw [← sum]
  exact (Nat.add_le_add_left bound _).trans eq

end Seam

#print axioms Seam.one_card
#print axioms Seam.pair_count
#print axioms Seam.two_card
