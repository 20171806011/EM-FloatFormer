import Protocol
namespace Timing
open Finset
open scoped Classical

variable {H s q n : ℕ} {X M : Type}

theorem pad (w : Finset (Fin n)) (good : w∈patterns s (H-s) n) (le : n≤H) (room : s≤H) :
    ∃ B : Finset (Fin H), B.card=s ∧ ∀ j, Fin.castLEEmb le j∈B ↔ j∈w := by
  let f := Fin.castLEEmb le
  let A := univ.map f
  have enough : s-w.card≤(univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have sz : A.card=n := by rw [show A=univ.map f from rfl,card_map,card_univ,Fintype.card_fin]
    rw [in_patterns] at good
    have h := card_le_univ w
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨F,sub,size⟩ := exists_subset_card_eq enough
  have outside : ∀ j,f j∉F := by
    intro j hj
    exact (mem_sdiff.mp (sub hj)).2 ((mem_map' f).mpr (mem_univ j))
  have dis : Disjoint (w.map f) F := by
    apply disjoint_left.mpr
    intro i hi
    obtain ⟨j,_,h⟩ := mem_map.mp hi
    rw [← h]
    exact outside j
  refine ⟨w.map f ∪ F,?_,?_⟩
  · rw [card_union_of_disjoint dis,card_map,size,Nat.add_sub_of_le ((in_patterns _).mp good).1]
  intro j
  change f j∈_ ↔ _
  rw [mem_union,mem_map',or_iff_left (outside j)]

variable [Fintype X] [Nonempty X] [Fintype M]

theorem pack (room : s≤H) (cap : Fintype.card X≤Fintype.card M*volume s (H-s) q) :
    Preselected X M H s q := by
  let n := min q (s+(H-s))
  have le : n≤H := by unfold n;omega
  let P := patterns s (H-s) n
  have h : Fintype.card X≤Fintype.card (M × ↥P) := by
    rw [Fintype.card_prod,Fintype.card_coe];exact cap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let tag : X → M × Finset (Fin n) := fun x => ((e x).1,(e x).2.val)
  have sep : Function.Injective tag := by
    intro x y he
    have a := congrArg Prod.fst he
    have b := congrArg Prod.snd he
    exact e.injective (Prod.ext a (Subtype.ext b))
  choose E size mem using fun x => pad (e x).2.val (e x).2.property le room
  let read := fun (m : M) (b : Fin n → Bool) =>
    Function.invFun tag (m,univ.filter fun j => b j=true)
  let c : Code X M H := ⟨E,fun x => (e x).1,fun m => gather (Fin.castLEEmb le) (read m)⟩
  refine ⟨c,fun _ => gather_batch _ _,room,size,?_,?_⟩
  · intro x
    change (gather (Fin.castLEEmb le) (read (e x).1)).cost _ ≤ q
    rw [gather_cost]
    exact min_le_left _ _
  intro x
  have eq : (univ.filter fun j => sense (E x) (Fin.castLEEmb le j)=true)=(e x).2.val := by
    ext j
    rw [mem_filter,and_iff_right (mem_univ _),sense,decide_eq_true_eq,mem x j]
  change (gather (Fin.castLEEmb le) (read (e x).1)).out (sense (E x))=x
  rw [gather_out]
  unfold read
  rw [eq]
  exact Function.leftInverse_invFun sep x

theorem slice_exact : Feasible X M H s q ↔
    s≤H ∧ Fintype.card X≤Fintype.card M*volume s (H-s) q := by
  constructor
  · rintro ⟨_,h⟩;exact ⟨h.room,upper h⟩
  rintro ⟨room,cap⟩
  obtain ⟨c,_,h⟩ := pack room cap
  exact ⟨c,h⟩

theorem batch_exact : Preselected X M H s q ↔
    s≤H ∧ Fintype.card X≤Fintype.card M*volume s (H-s) q := by
  constructor
  · rintro ⟨_,_,h⟩;exact ⟨h.room,upper h⟩
  exact fun h => pack h.1 h.2

theorem full_exact (room : s≤H) (full : H≤q) :
    Preselected X M H s q ↔ Fintype.card X≤Fintype.card M*H.choose s := by
  rw [batch_exact,full_volume room full,and_iff_right room]

#print axioms pad
#print axioms pack
#print axioms slice_exact
#print axioms batch_exact
#print axioms full_exact
end Timing
