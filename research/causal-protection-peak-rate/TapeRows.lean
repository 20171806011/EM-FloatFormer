import FanWidths
import Mathlib.Data.Fintype.Sum
namespace Reveal
open Finset
open scoped Classical
variable {O : Type} [Fintype O] {p k n s t : ℕ}

abbrev Tape (O : Type) (k : ℕ) := Fin (k+1) → O
abbrev TapeRows (p n : ℕ) := Fin p ⊕ Fin n

noncomputable def tapeGoal (n : ℕ) (f : Fin p ↪ Tape O k) (a : O)
    (x : Tape O k) : Truth (TapeRows p n)
  | .inl i => decide (x≠f i)
  | .inr _ => decide (x 0≠a)

noncomputable def tapeBook (n : ℕ) (f : Fin p ↪ Tape O k) (a : O) :
    Book (TapeRows p n) := univ.image (tapeGoal n f a)

def codeAt (a : O) (s : ℕ) (x : Tape O k) (t : ℕ) :=
  if h : s≤t ∧ t<s+k+1 then x ⟨t-s,by omega⟩ else a

noncomputable def address (n s : ℕ) (f : Fin p ↪ Tape O k) (a : O) :
    Process (tapeBook n f a) (Tape O k) O where
  goal := tapeGoal n f a
  signal := codeAt a s
  inside x := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  full w h := by obtain ⟨x,_,g⟩ := mem_image.mp h; exact ⟨x,g⟩

variable {f : Fin p ↪ Tape O k} {a b : O} {x y : Tape O k}

omit [Fintype O] in
theorem code_reads (i : Fin (k+1)) : codeAt a s x (s+i.val)=x i := by
  have h : s≤s+i.val ∧ s+i.val<s+k+1 := by omega
  simp [codeAt,h]

theorem public_tape (s n : ℕ) (f : Fin p ↪ Tape O k) (a : O) (x y : Tape O k) :
    same (address n s f a) s x y := by
  intro i e
  simp [address,codeAt,show ¬s≤i by omega]

theorem known_tape (f : Fin p ↪ Tape O k) (a : O) (n s : ℕ) :
    KnownAfter (address n s f a) (s+k) (fun x => ideal (tapeGoal n f a x)) := by
  intro t h x y e
  have eq : x=y := by
    funext i
    have g := e (s+i.val) (by omega)
    change codeAt a s x (s+i.val)=codeAt a s y (s+i.val) at g
    rwa [code_reads,code_reads] at g
  rw [eq]

theorem tape_open (n s : ℕ) (f : Fin p ↪ Tape O k) (diff : a≠b) (x : Tape O k) :
    width (cell (address n s f a) x s)=p+n := by
  rw [←pending_size]
  have all : pending (address n s f a) x s=univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro m
    have eq (y z : Tape O k) : tapeGoal n f a y j=tapeGoal n f a z j :=
      ((mem_filter.mp m).2 _ (goal_at_prefix (public_tape s n f a x y))).trans
        ((mem_filter.mp m).2 _ (goal_at_prefix (public_tape s n f a x z))).symm
    cases j with
    | inl i =>
      have other : ∃ y : Tape O k, y≠f i := by
        by_cases e : (f i) 0=a
        · exact ⟨fun _ => b,fun h => diff (((congrFun h 0).trans e).symm)⟩
        exact ⟨fun _ => a,fun h => e (congrFun h.symm 0)⟩
      obtain ⟨y,g⟩ := other
      have bad := eq (f i) y
      simp [tapeGoal,g] at bad
    | inr i =>
      have bad := eq (fun _ => a) (fun _ => b)
      simp [tapeGoal,diff.symm] at bad
  rw [all,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

#print axioms code_reads
#print axioms public_tape
#print axioms known_tape
#print axioms tape_open
end Reveal
