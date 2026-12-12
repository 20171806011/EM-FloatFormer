import Shadow
namespace Timing
open Finset
open scoped Classical

def third : Bool → Bool → Fin 5
  | false,false => 1
  | false,true => 2
  | true,false => 3
  | true,true => 0

def five : Writer 3 5 := fun i =>
  if i=0 then .leaf (fun b => if b then 1 else 0)
  else if i=1 then .leaf (fun b => if b then 3 else 2)
  else .ask 1 (fun a => .ask 3 (fun b => .leaf (fun c => if c then third a b else 4)))

def triple (a b c : Bool) : Addr 3 := fun i => if i=0 then a else if i=1 then b else c

def lookup : Bool → Bool → Bool → Bool → Addr 3
  | true,false,true,false => triple false false false
  | true,true,true,false => triple false false true
  | true,false,false,true => triple false true false
  | true,false,true,true => triple false true true
  | false,true,true,false => triple true false false
  | false,true,true,true => triple true false true
  | false,true,false,true => triple true true false
  | true,true,false,true => triple true true true
  | _,_,_,_ => triple false false false

def pick : Tree (Fin 5) (Addr 3) :=
  gather (Fin.castLEEmb (by decide : 4≤5)) (fun a => lookup (a 0) (a 1) (a 2) (a 3))

theorem three_digits (x : Addr 3) : ∃ a b c,x=triple a b c := by
  refine ⟨x 0,x 1,x 2,?_⟩
  funext i
  have h : ∀ j : Fin 3,j=0 ∨ j=1 ∨ j=2 := by decide
  rcases h i with rfl|rfl|rfl <;> rfl

set_option maxRecDepth 16000 in
theorem table (x : Addr 3) :
    (∑ i,toll five x i)=2 ∧ (cut five x).card=3 ∧ pick.out (sense (cut five x))=x := by
  obtain ⟨a,b,c,rfl⟩ := three_digits x
  cases a <;> cases b <;> cases c <;> decide

theorem feedback {W q : ℕ} (wr : 2≤W) (rd : 4≤q) : Routed 3 5 W q := by
  refine ⟨five,pick,fun x => (table x).1.le.trans wr,by decide,fun x => (table x).2.1,?_,
    fun x => (table x).2.2⟩
  intro x
  change pick.cost _≤q
  rw [pick,gather_cost]
  exact rd

theorem query_four {W q : ℕ} (r : Routed 3 5 W q) : 4≤q := by
  obtain ⟨_,_,_,ok⟩ := r
  have low := must_read ok
  by_contra h
  have eq : q=3 := by omega
  have g := upper ok
  rw [eq,address_count,Fintype.card_unit,one_mul] at g
  have a : volume 3 (5-3) 3=7 := by rw [volume_formula];decide
  rw [a] at g
  omega

theorem five_exact {W q : ℕ} : Routed 3 5 W q ↔ 2≤W ∧ 4≤q := by
  constructor
  · intro r;exact ⟨paid_floor r (by decide),query_four r⟩
  exact fun h => feedback h.1 h.2

theorem fixed_both : (∀ i,(five i).Batch) ∧ pick.Batch := by
  refine ⟨?_,gather_batch _ _⟩
  intro i
  unfold five
  split
  · exact constant_batch _
  split
  · exact constant_batch _
  let sites : Fin 2 → Fin 5 := fun j => if j=0 then 1 else 3
  refine ⟨2,sites,fun _ => rfl,?_⟩
  intro r s h
  have a : r 1=s 1 := h 0
  have b : r 3=s 3 := h 1
  simp only [Tree.out,a,b]

#print axioms three_digits
#print axioms table
#print axioms feedback
#print axioms query_four
#print axioms five_exact
#print axioms fixed_both
end Timing
