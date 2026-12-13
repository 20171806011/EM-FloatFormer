import Charge
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {X : Family L} {Q : Finset L} {s r l M : ℕ}

theorem answers {R B : Finset L} (e : R=B ∩ Q) {j : Option L} (ok : permitted Q j) :
    reply R j=reply B j := by
  cases j with
  | none => rfl
  | some i =>
    have h : i∈Q := ok
    simp [e,reply,h]

theorem install (u : Uniform X s) (room : s-r≤l) (cap : cost X Q (s-r)≤M) :
    Feasible X Q r l M := by
  choose F hit size using fun R => best (bucket_size u Q R) (Nat.sub_le s r)
  let pool := Q.powerset.biUnion fun R => (F R).image (fun D => (R,D))
  have enough : Fintype.card ↥pool≤Fintype.card (Fin M) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    apply le_trans _ cap
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro R _
    exact card_image_le.trans (size R).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  have obtain_item : ∀ x : ↥X,∃ a : ↥pool,
      a.val.1=x.val ∩ Q ∧ a.val.2⊆x.val ∧ a.val.2.card=s-r := by
    intro x
    let R := x.val ∩ Q
    have h : x.val∈bucket X Q R := mem_filter.mpr ⟨x.property,rfl⟩
    obtain ⟨D,a,sub⟩ := (hit R).meets _ h
    have m : (R,D)∈pool :=
      mem_biUnion.mpr ⟨R,mem_powerset.mpr inter_subset_right,mem_image.mpr ⟨D,a,rfl⟩⟩
    exact ⟨⟨(R,D),m⟩,rfl,sub,(hit R).size _ a⟩
  choose c name sub sz using obtain_item
  let decode := Function.extend e Subtype.val (fun _ => (∅,∅))
  have back (x : ↥X) : decode (e (c x))=(c x).val :=
    e.injective.extend_apply _ _ _
  let p : Program X M :=
    ⟨fun x => x.val \ (c x).val.2,fun x => e (c x),
     fun m _ => (decode m).2,fun m => reply (decode m).1⟩
  refine ⟨p,?_,?_⟩
  · intro x
    refine ⟨sdiff_subset,?_⟩
    change (x.val \ (c x).val.2).card≤r
    rw [card_sdiff_of_subset (sub x),sz,u _ x.property]
    omega
  intro x j h
  unfold p
  dsimp only
  rw [back]
  exact ⟨answers (name x) h,(sz x).le.trans room,
    disjoint_left.mpr (fun _ m => (mem_sdiff.mp m).2),sdiff_union_of_subset (sub x)⟩

theorem exact (u : Uniform X s) (someBoard : X.Nonempty) :
    Feasible X Q r l M ↔ s-r≤l ∧ cost X Q (s-r)≤M := by
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨B,m⟩ := someBoard
    let x : ↥X := ⟨B,m⟩
    exact ⟨(debt_bound u ok x).trans (ok.after x none (by trivial)).2.1,charge_labels u ok⟩
  exact fun h => install u h.1 h.2

theorem hit_iff (u : Uniform X s) (someBoard : X.Nonempty) :
    Feasible X ∅ r l M ↔ s-r≤l ∧ ∃ F,Hits X (s-r) F ∧ F.card≤M := by
  rw [exact u someBoard,no_question]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨F,h,e⟩ := best u (Nat.sub_le s r)
    exact ⟨a,F,h,e.le.trans b⟩
  rintro ⟨a,F,h,b⟩
  exact ⟨a,(minimal h).trans b⟩

theorem all_late (u : Uniform X s) (someBoard : X.Nonempty) :
    Feasible X ∅ 0 l M ↔ s≤l ∧ X.card≤M := by
  rw [exact u someBoard,no_question,Nat.sub_zero,entire u]

#print axioms answers
#print axioms install
#print axioms exact
#print axioms hit_iff
#print axioms all_late
end Flush
