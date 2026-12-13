import BatchFloor
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical

variable {U V : Type} {n : ℕ}

def gather : {n : ℕ} → (Fin n → U) → ((Fin n → Bool) → V) → Tree U V
  | 0, _, f => .leaf (f Fin.elim0)
  | _+1, q, f => .ask (q 0) (fun b =>
      gather (fun j => q j.succ) (fun r => f (Fin.cons b r)))

theorem gather_out (q : Fin n → U) (f : (Fin n → Bool) → V) (r : U → Bool) :
    (gather q f).out r=f (fun j => r (q j)) := by
  induction n with
  | zero =>
    rw [gather,Tree.out]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [gather,Tree.out,ih]
    apply congrArg f
    funext j
    cases j using Fin.cases <;> simp

theorem gather_cost (q : Fin n → U) (f : (Fin n → Bool) → V) (r : U → Bool) :
    (gather q f).cost r=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gather,Tree.cost,ih]

theorem gather_batch (q : Fin n → U) (f : (Fin n → Bool) → V) :
    (gather q f).Batch := by
  refine ⟨n,q,gather_cost _ _,?_⟩
  intro r s h
  rw [gather_out,gather_out]
  exact congrArg f (funext h)

theorem constant_batch (v : V) : (Tree.leaf (Q:=U) v).Batch :=
  ⟨0,Fin.elim0,fun _ => rfl,fun _ _ _ => rfl⟩

def one (u : U) (f : Bool → V) : Tree U V := .ask u (fun b => .leaf (f b))

theorem one_batch (u : U) (f : Bool → V) : (one u f).Batch := by
  refine ⟨1,fun _ => u,fun _ => rfl,?_⟩
  intro r s h
  exact congrArg f (h 0)

variable {k m : ℕ}

def blank (m : ℕ) : Bits m := fun _ => false
def prefixBits (m : ℕ) (x : World k) (t : ℕ) : Bits m := fun j =>
  if h : j.val<k then (if j.val<t then x.1 ⟨j.val,h⟩ else false) else false

def place (s : Bits m) (t : ℕ) (b : Bool) : Bits m :=
  fun j => if j.val=t then b else s j

def high (k m : ℕ) (j : Fin (k-m)) : Lamp k :=
  (Sum.inl ⟨m+j.val,by omega⟩,true)

def joinAddress (k : ℕ) (s : Bits m) (v : Bits (k-m)) : Addr k := fun j =>
  if h : j.val<m then s ⟨j.val,h⟩ else v ⟨j.val-m,by omega⟩

def store (m : ℕ) (b c : Bool) : Bits m :=
  fun j => if j.val=0 then b else if j.val=1 then c else false

def takeBit (s : Bits m) (i : ℕ) : Bool := if h : i<m then s ⟨i,h⟩ else false

theorem store_first (b c : Bool) (pos : 0<m) : takeBit (store m b c) 0=b := by
  simp [takeBit,store,pos]

theorem store_second (b c : Bool) (pos : 1<m) : takeBit (store m b c) 1=c := by
  simp [takeBit,store,pos]

theorem head_step (m : ℕ) (x : World k) (t : ℕ) (h : t<k) :
    place (prefixBits m x t) t (x.1 ⟨t,h⟩)=prefixBits m x (t+1) := by
  funext j
  unfold place prefixBits
  by_cases e : j.val=t
  · simp [e,h]
  have lt : j.val<t+1 ↔ j.val<t := by omega
  simp [e,lt]

theorem high_read (x : World k) (j : Fin (k-m)) :
    bit (segment x k) (high k m j)=x.1 ⟨m+j.val,by omega⟩ := by
  simp [bit,high,segment_row]

theorem address_full (x : World k) (m : ℕ) :
    joinAddress k (prefixBits m x k) (fun j => bit (segment x k) (high k m j))=x.1 := by
  funext j
  unfold joinAddress
  by_cases a : j.val<m
  · simp [a,prefixBits,j.isLt]
  simp only [dite_eq_right a,high_read]
  exact congrArg x.1 (Fin.ext (by simp;omega))

#print axioms gather_out
#print axioms gather_cost
#print axioms gather_batch
#print axioms constant_batch
#print axioms one_batch
#print axioms store_first
#print axioms store_second
#print axioms head_step
#print axioms high_read
#print axioms address_full
end Reveal.Acquire.Feedback
