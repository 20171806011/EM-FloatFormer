import Small
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q R : Finset L} {s d : ℕ}

theorem project {B : Finset L} (h : B∈bucket (U.powersetCard s) Q R) :
    R⊆B ∧ R.card≤s ∧ B \ Q∈(U \ Q).powersetCard (s-R.card) := by
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨u,g⟩ := mem_powersetCard.mp m
  have sub : R⊆B := by rw [←e];exact inter_subset_left
  have f := card_sdiff_add_card_inter B Q
  rw [e,g] at f
  refine ⟨sub,by omega,mem_powersetCard.mpr ⟨?_,by omega⟩⟩
  intro i a
  obtain ⟨b,k⟩ := mem_sdiff.mp a
  exact mem_sdiff.mpr ⟨u b,k⟩

theorem restore_sign {B : Finset L} (q : Q⊆U) (h : R⊆Q) (room : R.card≤s)
    (m : B∈(U \ Q).powersetCard (s-R.card)) :
    R ∪ B∈bucket (U.powersetCard s) Q R := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
  have dis : Disjoint R B :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sub b)).2 (h a)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (h.trans q)
    (sub.trans sdiff_subset),?_⟩,?_⟩
  · rw [card_union_of_disjoint dis,sz,Nat.add_sub_of_le room]
  ext i
  rw [mem_inter,mem_union]
  constructor
  · rintro ⟨a|a,b⟩
    · exact a
    exact False.elim ((mem_sdiff.mp (sub a)).2 b)
  exact fun a => ⟨Or.inl a,h a⟩

/-- Each retained debt set yields a residual debt set after removing
the already known positive positions of a signature. -/
theorem project_price (q : Q⊆U) (h : R⊆Q) (room : R.card≤s) (valid : d≤s) :
    price ((U \ Q).powersetCard (s-R.card)) (d-R.card)≤
      price (bucket (U.powersetCard s) Q R) d := by
  obtain ⟨F,hit,e⟩ := best (bucket_size (slice U s) Q R) valid
  let f := fun D : Finset L => trim (D \ R) (d-R.card)
  have ok : Hits ((U \ Q).powersetCard (s-R.card)) (d-R.card) (F.image f) := by
    constructor
    · intro E m
      obtain ⟨D,k,rfl⟩ := mem_image.mp m
      have a := card_sdiff_add_card_inter D R
      have b := card_le_card (show D ∩ R⊆R from inter_subset_right)
      rw [hit.size D k] at a
      exact (trim_spec _ _).2.trans (min_eq_left (by omega))
    intro B m
    obtain ⟨D,k,sub⟩ := hit.meets _ (restore_sign q h room m)
    refine ⟨f D,mem_image.mpr ⟨D,k,rfl⟩,(trim_spec _ _).1.trans ?_⟩
    intro i g
    obtain ⟨a,b⟩ := mem_sdiff.mp g
    exact (mem_union.mp (sub a)).resolve_left b
  exact (minimal ok).trans (card_image_le.trans e.le)

theorem add_sign_price (h : R⊆Q) (valid : d≤s) :
    price (bucket (U.powersetCard s) Q R) d≤
      price ((U \ Q).powersetCard (s-R.card)) (d-R.card) := by
  have low : d-R.card≤s-R.card := by omega
  obtain ⟨F,hit,e⟩ := best (slice (U \ Q) (s-R.card)) low
  let P := trim R d
  have su : P⊆R := (trim_spec _ _).1
  have sz : P.card=min d R.card := (trim_spec _ _).2
  let G := F.filter fun D => D⊆U \ Q
  let f := fun D => P ∪ D
  have ok : Hits (bucket (U.powersetCard s) Q R) d (G.image f) := by
    constructor
    · intro E m
      obtain ⟨D,k,rfl⟩ := mem_image.mp m
      obtain ⟨a,b⟩ := mem_filter.mp k
      have dis : Disjoint P D :=
        disjoint_left.mpr (fun _ g u => (mem_sdiff.mp (b u)).2 (h (su g)))
      unfold f
      rw [card_union_of_disjoint dis,sz,hit.size D a]
      omega
    intro B m
    obtain ⟨sub,_,k⟩ := project m
    obtain ⟨D,a,b⟩ := hit.meets _ k
    have g : D∈G := mem_filter.mpr ⟨a,b.trans (mem_powersetCard.mp k).1⟩
    exact ⟨f D,mem_image.mpr ⟨D,g,rfl⟩,union_subset (su.trans sub) (b.trans sdiff_subset)⟩
  exact (minimal ok).trans (card_image_le.trans ((card_filter_le _ _).trans e.le))

theorem bucket_exact (q : Q⊆U) (h : R⊆Q) (valid : d≤s) :
    price (bucket (U.powersetCard s) Q R) d=
      if R.card≤s then price ((U \ Q).powersetCard (s-R.card)) (d-R.card) else 0 := by
  split
  · rename_i room
    exact Nat.le_antisymm (add_sign_price h valid) (project_price q h room valid)
  rename_i large
  have e : bucket (U.powersetCard s) Q R=∅ := by
    by_contra a
    obtain ⟨_,m⟩ := nonempty_iff_ne_empty.mpr a
    exact large (project m).2.1
  rw [e,empty_price]

#print axioms project
#print axioms restore_sign
#print axioms project_price
#print axioms add_sign_price
#print axioms bucket_exact
end Flush
