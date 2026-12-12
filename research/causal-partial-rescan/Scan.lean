import Base
namespace Rescan
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L]

/-- The receipt list is sent in this public order and retained only
during the inspection. Each read clears its own single site. -/
def inspect : List L → Finset L → List Bool × Finset L
  | [],B => ([],B)
  | i::is,B =>
    let p := inspect is (B.erase i)
    (decide (i∈B) :: p.1,p.2)

theorem board_after (is : List L) (B : Finset L) :
    (inspect is B).2=B \ is.toFinset := by
  induction is generalizing B with
  | nil => simp [inspect]
  | cons i is ih =>
    rw [inspect,List.toFinset_cons]
    dsimp only
    rw [ih]
    ext j
    simp only [mem_sdiff,mem_erase,mem_insert]
    tauto

theorem immediate (is : List L) (order : is.Nodup) (B : Finset L) :
    (inspect is B).1=is.map (fun i => decide (i∈B)) := by
  induction is generalizing B with
  | nil => rfl
  | cons i is ih =>
    rw [List.nodup_cons] at order
    rw [inspect,List.map_cons]
    dsimp only
    rw [ih order.2]
    congr 1
    apply List.map_congr_left
    intro j m
    have ne : j≠i := by rintro rfl;exact order.1 m
    simp [ne]

theorem all_clear (U B : Finset L) (sub : B⊆U) :
    (inspect U.toList B).1=U.toList.map (fun i => decide (i∈B)) ∧
    (inspect U.toList B).2=∅ := by
  refine ⟨immediate _ (nodup_toList _) _,?_⟩
  rw [board_after,toList_toFinset]
  exact sdiff_eq_empty_iff_subset.mpr sub

theorem identifies {U B C : Finset L} (u : B⊆U) (v : C⊆U)
    (same : (inspect U.toList B).1=(inspect U.toList C).1) : B=C := by
  rw [(all_clear U B u).1,(all_clear U C v).1,List.map_eq_map_iff] at same
  ext i
  by_cases h : i∈U
  · have g := same i (mem_toList.mpr h)
    simpa using g
  exact iff_of_false (fun m => h (u m)) (fun m => h (v m))

noncomputable def trace (U B : Finset L) := (inspect U.toList B).1

theorem read_table (U : Finset L) :
    ∃ f : List Bool → Finset L,∀ B⊆U,f (trace U B)=B := by
  let t := fun x : ↥U.powerset => trace U x.val
  have inj : Function.Injective t := by
    intro x y g
    exact Subtype.ext (identifies (mem_powerset.mp x.property) (mem_powerset.mp y.property) g)
  refine ⟨Function.extend t Subtype.val (fun _ => ∅),?_⟩
  intro B sub
  exact inj.extend_apply _ _ ⟨B,mem_powerset.mpr sub⟩

#print axioms board_after
#print axioms immediate
#print axioms all_clear
#print axioms identifies
#print axioms read_table
end Rescan
