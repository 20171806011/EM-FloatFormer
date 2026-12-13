import Scan
import Full
namespace Rescan
open Finset
open scoped Classical

/-- The only inputs are the two lists of first receipts, followed across
the flush by the private tag, the new list of receipts and the question. -/
structure Device (A B : Type) (M : ℕ) where
  start : List Bool × List Bool → Board A B × Fin M
  paid : Fin M → List Bool → Option B → Board A B
  respond : Fin M → List Bool → Option B → Bool

variable {A B : Type} [DecidableEq A] [DecidableEq B] {P : Finset A} {N : Finset B}
  {X : Family A B} {M r l b s : ℕ}

noncomputable def view (P : Finset A) (N : Finset B) (x : Board A B) :=
  (trace P x.1,trace N x.2)

noncomputable def useDevice (a : Device A B M) (P : Finset A) (N : Finset B)
    (X : Family A B) : Program X M :=
  ⟨fun x => (a.start (view P N x.val)).1,
   fun x => (a.start (view P N x.val)).2,
   fun m T => a.paid m (trace P T),
   fun m T => a.respond m (trace P T)⟩

def Cleared {L : Type} [DecidableEq L] (U Z : Finset L) :=
  (inspect U.toList Z).1=U.toList.map (fun i => decide (i∈Z)) ∧
  (inspect U.toList Z).2=∅

/-- Inspections are forced, not replaceable with virtual computations.
The middle flush follows the actual early relights. -/
def Works (a : Device A B M) (P : Finset A) (N : Finset B)
    (X : Family A B) (s r l b : ℕ) :=
  let p := useDevice a P N X
  Good p (required N) s r l b ∧
  ∀ x : ↥X,Cleared P x.val.1 ∧ Cleared N x.val.2 ∧ Cleared P (p.early x).1

theorem tape_exact (sub : X⊆layer P N s) (world : X.Nonempty) :
    (∃ a : Device A B M,Works a P N X s r l b) ↔ Feasible X N s r l b M := by
  rw [←must_ask]
  constructor
  · rintro ⟨a,k⟩
    exact ⟨useDevice a P N X,k.1⟩
  rintro ⟨p,ok⟩
  let q := fun x : ↥X => view P N x.val
  have inj : Function.Injective q := by
    intro x y e
    obtain ⟨v,w⟩ := Prod.mk.inj e
    obtain ⟨xv,xw,_⟩ := layer_mem.mp (sub x.property)
    obtain ⟨yv,yw,_⟩ := layer_mem.mp (sub y.property)
    exact Subtype.ext (Prod.ext (identifies xv yv v) (identifies xw yw w))
  obtain ⟨z,g⟩ := world
  let f := fun x => (p.early x,p.tag x)
  let init := Function.extend q f (fun _ => f ⟨z,g⟩)
  have back (x : ↥X) : init (view P N x.val)=(p.early x,p.tag x) :=
    inj.extend_apply _ _ _
  obtain ⟨d,runs⟩ := read_table P
  let a : Device A B M := ⟨init,fun m T => p.late m (d T),fun m T => p.answer m (d T)⟩
  have early (x : ↥X) : (useDevice a P N X).early x=p.early x :=
    congrArg Prod.fst (back x)
  have name (x : ↥X) : (useDevice a P N X).tag x=p.tag x :=
    congrArg Prod.snd (back x)
  have safe (x : ↥X) : (p.early x).1⊆P :=
    (ok.first x).1.trans (layer_mem.mp (sub x.property)).1
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro x
    rw [early]
    exact ok.first x
  · intro x j h
    rw [early,name]
    change p.answer (p.tag x) (d (trace P (p.early x).1)) j=reply x.val.2 j ∧
      Settles x.val (p.early x) (p.late (p.tag x) (d (trace P (p.early x).1)) j) s l b
    rw [runs _ (safe _)]
    exact ok.second x j h
  intro x
  rw [early]
  obtain ⟨m,n,_⟩ := layer_mem.mp (sub x.property)
  exact ⟨all_clear _ _ m,all_clear _ _ n,all_clear _ _ (safe x)⟩

theorem device_hall (sub : X⊆layer P N s) (world : X.Nonempty) :
    (∃ a : Device A B M,Works a P N X s r l b) ↔
      admissible X s r l ∧ Hall X (limit s r l b) M := by
  rw [tape_exact sub world,exact sub world]

theorem device_region (room : s≤P.card+N.card) :
    (∃ a : Device A B M,Works a P N (layer P N s) s r l b) ↔
      Region P.card N.card s r l b M := by
  rw [tape_exact Subset.rfl (has_worlds room),full_exact room]

#print axioms tape_exact
#print axioms device_hall
#print axioms device_region
end Rescan
