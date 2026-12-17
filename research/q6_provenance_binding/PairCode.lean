import Counting
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace Q6Provenance
open Finset

variable {K T : Type*}

abbrev Slot (K T : Type*) := Sum (K×Bool) T
abbrev Block (K T : Type*) := Sum K T

def block : Slot K T→Block K T
  | .inl (k,_) => .inl k
  | .inr t => .inr t

def flip (u b : Bool) : Bool := if u then !b else b

def shift (u : K→Bool) : Slot K T→Slot K T
  | .inl (k,b) => .inl (k,flip (u k) b)
  | .inr t => .inr t

theorem shift_involution (u : K→Bool) : Function.Involutive (shift (T:=T) u) := by
  intro x
  cases x with
  | inr t => rfl
  | inl j =>
    rcases j with ⟨k,b⟩
    cases h : u k <;> cases b <;> simp [shift,flip,h]

def shiftPerm (u : K→Bool) : Equiv.Perm (Slot K T) :=
  ⟨shift u, shift u, shift_involution u, shift_involution u⟩

theorem shift_preserves_block (u : K→Bool) (x : Slot K T) : block (shift u x)=block x := by
  cases x with
  | inr _ => rfl
  | inl z => cases z; rfl

def blockcode (p : Equiv.Perm (Slot K T)) : Slot K T→Block K T := fun x=>block (p x)

theorem shifted_same_blockcode (p : Equiv.Perm (Slot K T)) (u : K→Bool) :
    blockcode (p.trans (shiftPerm u))=blockcode p := by
  funext x
  exact shift_preserves_block u (p x)

theorem left_block_iff_position (x : Slot K T) (k : K) :
    block x=Sum.inl k ↔ ∃ b : Bool, x=Sum.inl (k,b) := by
  cases x with
  | inr t => simp [block]
  | inl z =>
    rcases z with ⟨r,b⟩
    simp [block,Prod.mk.injEq]

theorem right_block_iff_position (x : Slot K T) (t : T) :
    block x=Sum.inr t ↔ x=Sum.inr t := by
  cases x with
  | inr z => simp [block]
  | inl z => rcases z with ⟨k,b⟩; simp [block]

theorem shift_encodes_distinct_orientations (p : Equiv.Perm (Slot K T)) :
    Function.Injective (fun u : K→Bool=>p.trans (shiftPerm u)) := by
  intro u v e
  funext k
  have H := congrArg (fun (f : Equiv.Perm (Slot K T))=> f (p.symm (.inl (k,false)))) e
  change shift u (p (p.symm (.inl (k,false))))=shift v (p (p.symm (.inl (k,false)))) at H
  rw [p.apply_symm_apply] at H
  cases h : u k <;> cases j : v k <;> simp_all [shift,flip]

def rightBit (s : Slot K T) : Bool :=
  match s with
  | .inl (_,b) => b
  | .inr _ => false

theorem any_same_blockcode_is_shift (p q : Equiv.Perm (Slot K T)) (h : blockcode q=blockcode p) :
    ∃ u : K→Bool, p.trans (shiftPerm u)=q := by
  let u : K→Bool := fun k=>rightBit (q (p.symm (.inl (k,false))))
  have Hb (x) : block (q x)=block (p x) := congrFun h x
  refine ⟨u, Equiv.ext (fun x => ?_)⟩
  change shift u (p x)=q x
  cases ep : p x with
  | inr t =>
    have eq : q x=Sum.inr t := (right_block_iff_position _ _).1 (by simpa [ep,block] using Hb x)
    rw [eq]
    rfl
  | inl z =>
    rcases z with ⟨k,b⟩
    have G (b' : Bool) : ∃ c : Bool, q (p.symm (.inl (k,b')))=.inl (k,c) := by
      apply (left_block_iff_position _ _).1
      simpa [block] using Hb (p.symm (.inl (k,b')))
    obtain ⟨c0,g0⟩ := G false
    obtain ⟨c1,g1⟩ := G true
    have eC : c0≠c1 := by
      intro hC
      have ee : (Sum.inl (k,false) : Slot K T)=Sum.inl (k,true) :=
        p.symm.injective (q.injective (g0.trans (by rw [hC,g1])))
      simp at ee
    have eu : u k=c0 := by simp [u,g0,rightBit]
    have ex : x=p.symm (.inl (k,b)) := p.injective (by simpa using ep)
    cases b
    · rw [ex,g0]
      cases c0 <;> simp [shift,flip,eu]
    · rw [ex,g1]
      cases c0 <;> cases c1 <;> simp_all [shift,flip]

def PairFibre (p : Equiv.Perm (Slot K T)) :=
    {q : Equiv.Perm (Slot K T) // blockcode q=blockcode p}

noncomputable def pairFibreEquiv (p : Equiv.Perm (Slot K T)) : (K→Bool) ≃ PairFibre p :=
  Equiv.ofBijective (fun u=>⟨p.trans (shiftPerm u),shifted_same_blockcode p u⟩) (by
    constructor
    · intro u v e
      apply shift_encodes_distinct_orientations p
      exact congrArg Subtype.val e
    · intro z
      obtain ⟨u,e⟩ := any_same_blockcode_is_shift p z.1 z.2
      exact ⟨u,Subtype.ext e⟩)

theorem pair_code_contains_exactly_two_power [Fintype K] [Fintype T] [DecidableEq (Slot K T)] [DecidableEq (Block K T)]
    (p : Equiv.Perm (Slot K T)) :
    (univ.filter (fun q : Equiv.Perm (Slot K T)=>blockcode q=blockcode p)).card=2^(Fintype.card K) := by
  classical
  let F := univ.filter (fun q : Equiv.Perm (Slot K T)=>blockcode q=blockcode p)
  change F.card=_
  let equivalent : PairFibre p ≃ {q : Equiv.Perm (Slot K T) // q∈F} :=
    Equiv.subtypeEquivRight (fun q=>by simp [F])
  have H := Fintype.card_congr ((pairFibreEquiv p).trans equivalent)
  have hh : Fintype.card (K→Bool)=2^(Fintype.card K) := by
    rw [Fintype.card_pi]
    simp
  change Fintype.card (K→Bool)=Fintype.card F at H
  rw [Fintype.card_coe,hh] at H
  exact H.symm

theorem exact_pair_catalogue_count [Fintype K] [Fintype T] [DecidableEq (Slot K T)] [DecidableEq (Block K T)] :
    (univ.image (blockcode (K:=K) (T:=T))).card * 2^(Fintype.card K)=
      (Fintype.card (Slot K T)).factorial := by
  classical
  let ids := univ.image (blockcode (K:=K) (T:=T))
  have H := card_eq_sum_card_image (blockcode (K:=K) (T:=T))
    (univ : Finset (Equiv.Perm (Slot K T)))
  change (univ : Finset (Equiv.Perm (Slot K T))).card=
      ∑ b∈ids, (univ.filter (fun p : Equiv.Perm (Slot K T)=>blockcode p=b)).card at H
  have Y : (∑ b∈ids, (univ.filter (fun p : Equiv.Perm (Slot K T)=>blockcode p=b)).card)
      = ∑ _b∈ids, 2^(Fintype.card K) := by
    apply sum_congr rfl
    intro b hb
    obtain ⟨p,_,ep⟩ := mem_image.mp hb
    rw [←ep]
    exact pair_code_contains_exactly_two_power p
  rw [Y, sum_const, card_univ, Fintype.card_perm] at H
  exact H.symm

theorem paired_menu_counts_exact_half [Fintype K] [Fintype T] (h : Fintype.card T≤1) :
    Fintype.card (Slot K T)/2=Fintype.card K := by
  simp [Fintype.card_sum,Fintype.card_prod]
  omega


def singleReceipt (s : Slot K T) : Bool :=
  match s with
  | .inl (_,b) => !b
  | .inr _ => false

def decodeFromBlock (e : Block K T) (hitLeft : Bool) : Slot K T :=
  match e with
  | .inl k => .inl (k,!hitLeft)
  | .inr t => .inr t

theorem block_and_membership_recover_address (s : Slot K T) :
    decodeFromBlock (block s) (singleReceipt s)=s := by
  cases s with
  | inr t => rfl
  | inl z => rcases z with ⟨k,b⟩; cases b <;> rfl

theorem receipt_is_exact_left_equality (s : Slot K T) (k : K)
    (hs : block s=Sum.inl k) : singleReceipt s=true ↔ s=Sum.inl (k,false) := by
  obtain ⟨b,hb⟩ := (left_block_iff_position _ _).mp hs
  cases b <;> simp [hb,singleReceipt]

#print axioms shift_involution
#print axioms shift_preserves_block
#print axioms shifted_same_blockcode
#print axioms left_block_iff_position
#print axioms right_block_iff_position
#print axioms shift_encodes_distinct_orientations
#print axioms any_same_blockcode_is_shift
#print axioms pairFibreEquiv
#print axioms pair_code_contains_exactly_two_power
#print axioms exact_pair_catalogue_count
#print axioms paired_menu_counts_exact_half
#print axioms block_and_membership_recover_address
#print axioms receipt_is_exact_left_equality

end Q6Provenance
