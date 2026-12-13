import Probes
namespace Timing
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

#print axioms gather_out
#print axioms gather_cost
#print axioms gather_batch
#print axioms constant_batch
#print axioms one_batch
end Timing
