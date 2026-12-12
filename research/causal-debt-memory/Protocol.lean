import Hit
namespace Flush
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

def permitted (Q : Finset L) : Option L → Prop
  | none => True
  | some j => j∈Q

def reply (B : Finset L) : Option L → Bool
  | none => false
  | some j => decide (j∈B)

/-- A strategy is given the first transaction's complete inspection
only at early payment and label selection. No board or transcript enters
the late controller. Challenge selection takes place after the flush. -/
structure Program (X : Family L) (M : ℕ) where
  early : ↥X → Finset L
  tag : ↥X → Fin M
  late : Fin M → Option L → Finset L
  answer : Fin M → Option L → Bool

variable {X : Family L} {Q : Finset L} {M s r l : ℕ}

structure Legal (p : Program X M) (Q : Finset L) (r l : ℕ) : Prop where
  before : ∀ x,p.early x⊆x.val ∧ (p.early x).card≤r
  after : ∀ x j,permitted Q j →
    p.answer (p.tag x) j=reply x.val j ∧
    (p.late (p.tag x) j).card≤l ∧
    Disjoint (p.early x) (p.late (p.tag x) j) ∧
    p.early x ∪ p.late (p.tag x) j=x.val

def Feasible (X : Family L) (Q : Finset L) (r l M : ℕ) :=
  ∃ p : Program X M,Legal p Q r l

variable {p : Program X M}

theorem owed (ok : Legal p Q r l) (x : ↥X) (j : Option L) (h : permitted Q j) :
    p.late (p.tag x) j=x.val \ p.early x := by
  obtain ⟨_,_,dis,e⟩ := ok.after x j h
  rw [←e]
  ext a
  rw [mem_sdiff,mem_union]
  exact ⟨fun m => ⟨Or.inr m,fun u => disjoint_left.mp dis u m⟩,
    fun u => u.1.resolve_left u.2⟩

theorem debt_bound (u : Uniform X s) (ok : Legal p Q r l) (x : ↥X) :
    s-r≤(p.late (p.tag x) none).card := by
  have g := (ok.before x).2
  rw [owed ok x none (by trivial),card_sdiff_of_subset (ok.before x).1,u _ x.property]
  omega

#print axioms board_after
#print axioms immediate
#print axioms all_clear
#print axioms identifies
#print axioms owed
#print axioms debt_bound
end Flush
