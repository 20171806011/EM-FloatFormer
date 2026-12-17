import Std
/-! Finite cache-fiber tree bounds; no independence assumption on the
    costs chosen at different prefix nodes. -/
namespace ScratchComposition
set_option maxHeartbeats 3000000

def sumNat {A : Type} (l : List A) (f : A → Nat) : Nat :=
  match l with
  | [] => 0
  | x::xs => f x+sumNat xs f

theorem sum_mono {A : Type} (l : List A) (f g : A → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem constant_sum {A : Type} (l : List A) (a : Nat) :
    sumNat l (fun _ => a) = l.length*a := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => rw [sumNat,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

inductive Tree : Nat → Type where
  | leaf : Tree 0
  | node {n : Nat} (read count : Nat) (children : Fin count → Tree n) : Tree (n+1)

def leaves {n : Nat} (t : Tree n) : Nat :=
  match t with
  | .leaf => 1
  | .node _ c ts => sumNat (List.finRange c) (fun i => leaves (ts i))
termination_by structural t

def limit (Q : Nat) {n : Nat} (t : Tree n) (B : Nat) : Prop :=
  match t with
  | .leaf => True
  | .node k c ts => k ≤ B ∧ c ≤ Q^k ∧ (∀ i, limit Q (ts i) (B-k))
termination_by structural t

theorem hard_budget {Q n B : Nat} (hQ : 0 < Q) (t : Tree n) (h : limit Q t B) :
    leaves t ≤ Q^B := by
  induction n generalizing B with
  | zero =>
    cases t
    have hp : 0 < Q^B := Nat.pow_pos hQ
    exact hp
  | succ n ih =>
    cases t with
    | node k c ts =>
      change (k ≤ B ∧ c ≤ Q^k ∧ (∀ i, limit Q (ts i) (B-k))) at h
      obtain ⟨hk,hn,ht⟩ := h
      have hl := sum_mono (List.finRange c) (fun i => leaves (ts i)) (fun _ => Q^(B-k))
        (fun i _ => ih (ts i) (ht i))
      rw [constant_sum,List.length_finRange] at hl
      have hm := Nat.mul_le_mul_right (Q^(B-k)) hn
      rw [←Nat.pow_add,show k+(B-k)=B by omega] at hm
      rw [leaves]
      exact Nat.le_trans hl hm

def layerCap {n : Nat} (t : Tree n) (cs : List Nat) : Prop :=
  match t,cs with
  | .leaf, cs => cs=[]
  | .node _ _ _, [] => False
  | .node _ k ts, c::cs => k≤c ∧ (∀ i, layerCap (ts i) cs)
termination_by structural t

def times : List Nat → Nat
  | [] => 1
  | a::l => a*times l

theorem simultaneous_caps {n : Nat} (t : Tree n) (cs : List Nat) (h : layerCap t cs) :
    leaves t ≤ times cs := by
  induction n generalizing cs with
  | zero =>
    cases t
    change cs=[] at h
    subst cs
    exact Nat.le_refl _
  | succ n ih =>
    cases t with
    | node k r ts =>
      cases cs with
      | nil => exact False.elim h
      | cons c cs =>
        change (r≤c ∧ (∀ i, layerCap (ts i) cs)) at h
        have hl := sum_mono (List.finRange r) (fun i => leaves (ts i)) (fun _ => times cs)
          (fun i _ => ih (ts i) cs (h.2 i))
        rw [constant_sum,List.length_finRange] at hl
        rw [leaves,times]
        exact Nat.le_trans hl (Nat.mul_le_mul_right _ (h.1))

theorem simultaneous_root_count {Q n B : Nat} (hQ : 0 < Q)
    (l : List (Tree n)) (cs : List Nat)
    (h : ∀ t ∈ l, limit Q t B ∧ layerCap t cs) :
    sumNat l leaves ≤ l.length*min (Q^B) (times cs) := by
  have hu := sum_mono l leaves (fun _ => min (Q^B) (times cs)) (by
    intro t ht
    have h1 := hard_budget hQ t (h t ht).1
    have h2 := simultaneous_caps t cs (h t ht).2
    omega)
  rwa [constant_sum] at hu

end ScratchComposition
