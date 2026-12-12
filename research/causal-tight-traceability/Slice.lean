import Sharp
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

/-- Relabel actual old *addresses* by flipping the first point coordinate. -/
def toggle (β : Bool) (p : Point) : Point := (p.1 ^^ β,p.2)

theorem swap_size : ∀ β (s : Slot),
    (univ.filter (fun p => toggle β p∈s.val)).card=2 := by decide

def swapSlot (β : Bool) (s : Slot) : Slot :=
  ⟨univ.filter (fun p => toggle β p∈s.val),swap_size β s⟩

theorem slot_invol : ∀ β s, swapSlot β (swapSlot β s)=s := by decide

def swapArchive (B : I → Bool) (A : Archive I) : Archive I :=
  fun i s => A i (swapSlot (B i) s)

def swapWorld (B : I → Bool) (x : World I) : World I :=
  (x.1,fun i => toggle (B i) (x.2 i))

omit [Fintype I] in
theorem raw_invol (B : I → Bool) (A : Archive I) :
    swapArchive B (swapArchive B A)=A := by
  funext i s
  simp [swapArchive,slot_invol]

omit [Fintype I] in
theorem swap_legal (B : I → Bool) (x : World I) :
    swapArchive B (raw x)=raw (swapWorld B x) := by
  funext i s
  by_cases e : toggle (B i) (x.2 i)∈s.val <;> simp [swapArchive,raw,swapWorld,logbook,row,swapSlot,e]

def upright (f : U → I → Bool) := fun u i => vertical (f u i)
def flipBook (f : U → I → Bool) := fun u i (β : Bool) => vertical (f u i ^^ β)

theorem toggle_membership : ∀ p a β,
    p∈(vertical (a ^^ β)).val ↔ toggle β p∈(vertical a).val := by decide

omit [Fintype U] in
theorem same_error_set (f : U → I → Bool) (B : I → Bool) (u : U) (x : World I) :
    missed (atBits (flipBook f) B u) x=missed (upright f u) (swapWorld B x) := by
  ext i
  simp only [missed_mem,atBits,flipBook,upright,swapWorld,toggle_membership]

theorem all_slices {f : U → I → Bool}
    (h : tight r v (upright f)) (B : I → Bool) :
    tight r v (atBits (flipBook f) B) := by
  intro x
  refine Eq.trans ?_ (h (swapWorld B x))
  exact sum_congr rfl fun u _ => by rw [count,count,same_error_set];rfl

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {δ : R}

omit [Fintype U] [Fintype I] [LinearOrder R] [IsStrictOrderedRing R] in
theorem two_losses (v : U → Bool) (f : U → I → Bool) (e : Encoder I U)
    (x : World I) (i : I)
    (h : answers (unrestricted I) e (adapting v (flipBook f))) :
    flag R (¬pass e (adapting v (flipBook f)) x (fun _ => false) i) +
      flag R (¬pass e (adapting v (flipBook f)) x (fun _ => true) i)=1 := by
  have yes (β : Bool) : pass e (adapting v (flipBook f)) x (fun _ => β) i ↔
      (x.2 i).1=(f (message e x) i ^^ β) := by
    unfold pass
    rw [authentic]
    exact and_iff_right (h _ _ trivial _ _) |>.trans (vertical_iff _ _)
  rw [yes,yes]
  cases e₁ : (x.2 i).1 <;> cases e₂ : f (message e x) i <;> simp [flag]

omit [Fintype U] [Fintype I] in
theorem incompatible [Nonempty I] (v : U → Bool) (f : U → I → Bool)
    (small : δ+δ<1) : ¬works (adapting v (flipBook f)) δ := by
  rintro ⟨T,fin,law,e,h⟩
  let x : World I := (false,fun _ => (false,false))
  let i := Classical.choice ‹Nonempty I›
  have bad := add_le_add (h.2 x (fun _ => false) i) (h.2 x (fun _ => true) i)
  unfold prob at bad
  rw [←sum_add_distrib] at bad
  simp only [←mul_add,fun w => two_losses (R:=R) v f (e w) x i (h.1 w),mul_one,law.total] at bad
  exact not_lt_of_ge bad small

#print axioms swap_size
#print axioms slot_invol
#print axioms raw_invol
#print axioms swap_legal
#print axioms toggle_membership
#print axioms same_error_set
#print axioms all_slices
#print axioms two_losses
#print axioms incompatible
end
end Sealed.Rate.Face
