import Planning
namespace Reveal.Acquire
open Finset
open scoped Classical

variable {k t s : ℕ} {M : Calendar k} {u : Routes k} {late : Bool}
variable {x y : World k}

def segment (x : World k) (t : ℕ) : Board (Wire k) :=
  (univ.filter (fun j : Fin k => j.val<t)).image (fun j => (Sum.inl j,x.1 j))

theorem segment_row (x : World k) (t : ℕ) (z : Wire k × Bool) :
    z∈segment x t ↔ ∃ j : Fin k, j.val<t ∧ (Sum.inl j,x.1 j)=z := by
  simp [segment]

theorem segment_size (x : World k) (t : ℕ) : (segment x t).card=min k t := by
  let cast : Fin (min k t) → Fin k := fun j => ⟨j.val,lt_of_lt_of_le j.isLt (min_le_left _ _)⟩
  let pos : Fin (min k t) → Wire k × Bool := fun j => (Sum.inl (cast j),x.1 (cast j))
  have sub : segment x t=univ.image pos := by
    ext z
    rw [segment_row,mem_image]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨⟨j.val,lt_min j.isLt h⟩,mem_univ _,rfl⟩
    rintro ⟨j,_,rfl⟩
    exact ⟨cast j,lt_of_lt_of_le j.isLt (min_le_right _ _),rfl⟩
  have inj : Function.Injective pos := by
    intro a b eq
    have e : cast a=cast b := Sum.inl.inj (congrArg Prod.fst eq)
    exact Fin.ext (congrArg (fun j : Fin k => j.val) e)
  rw [sub,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem segment_sub {w : Truth (Wire k)} (x : World k) (t : ℕ)
    (e : ∀ j : Fin k, j.val<t → w (Sum.inl j)=x.1 j) :
    segment x t ⊆ ideal w := by
  intro z m
  obtain ⟨j,h,rfl⟩ := (segment_row _ _ _).mp m
  exact (belongs _ _ _).mpr (e j h)

theorem segment_before (x : World k) (le : s≤t) : segment x s⊆segment x t := by
  intro z m
  obtain ⟨j,h,rfl⟩ := (segment_row _ _ _).mp m
  exact (segment_row _ _ _).mpr ⟨j,lt_of_lt_of_le h le,rfl⟩

theorem segment_advanced (x : World k) (t : ℕ) :
    dist (segment x t) (segment x (t+1))≤1 := by
  have g := accounting (segment x t) (segment x (t+1))
  rw [sdiff_eq_empty_iff_subset.mpr (segment_before x (Nat.le_succ _)),
    card_empty,segment_size,segment_size] at g
  omega

theorem segment_agree (h : same (stream M u late) t x y) (le : s≤t) :
    segment x s=segment y s := by
  unfold segment
  apply image_congr
  intro j m
  have e := h j.val (lt_of_lt_of_le (mem_filter.mp m).2 le)
  rw [plan_header,plan_header] at e
  exact Prod.ext rfl e

theorem segment_flat (M : Calendar k) (u : Routes k) (late : Bool) (x : World k) (t : ℕ) :
    segment x t⊆flats (cell (stream M u late) x t) := by
  intro z m
  apply (in_flats _ _).mpr
  intro w a
  obtain ⟨y,h,rfl⟩ := (in_cell _ _ _ _).mp a
  rw [segment_agree h le_rfl] at m
  exact segment_sub y _ (fun _ _ => rfl) m

noncomputable def header_built (M : Calendar k) (u : Routes k) (late : Bool) (L : ℕ) :
    Built (stream M u late) (flatSupply 1) L k (fun x => segment x k) where
  path := segment
  start x := by simp [segment]
  stop x i le := by
    exact eq_of_subset_of_card_le (segment_before x le)
      (by rw [segment_size,segment_size];omega) |>.symm
  causal _ _ _ e _ le := segment_agree e (by simpa [flatSupply] using le)
  step := segment_advanced
  safe x i := by
    rw [sdiff_eq_empty_iff_subset.mpr (segment_sub x i (fun _ _ => rfl)),card_empty]
    omega

theorem wire_count (k : ℕ) : Fintype.card (Wire k)=k+4 := by
  rw [Fintype.card_sum,Fintype.card_fin]
  congr 1

#print axioms segment_row
#print axioms segment_size
#print axioms segment_sub
#print axioms segment_before
#print axioms segment_advanced
#print axioms segment_agree
#print axioms segment_flat
#print axioms wire_count
end Reveal.Acquire
