import Spectrum

namespace Correlated.Regular
set_option maxHeartbeats 3500000

open Correlated.Spectrum

def dup (join : Bool) (t s : Cotree) : Cotree := if join then .join t s else .sum t s

def times (join : Bool) (more : Nat) (t : Cotree) : Cotree :=
  match more with
  | 0 => t
  | n+1 => dup join t (times join n t)

def regular (types : List (Bool × Nat)) (weight : Nat) : Cotree :=
  match types with
  | [] => .atom weight
  | (join,extra)::rs => times join extra (regular rs weight)

def conflictBranches (rs : List (Bool × Nat)) : Nat :=
  match rs with
  | [] => 1
  | (join,n)::rs => (if join then n+1 else 1)*conflictBranches rs

def observationalBranches (rs : List (Bool × Nat)) : Nat :=
  match rs with
  | [] => 1
  | (join,n)::rs => (if join then 1 else n+1)*observationalBranches rs

theorem overlay_copies (k w v : Nat) :
    overlay (List.replicate k w) (List.replicate k v) = List.replicate k (w+v) := by
  induction k with
  | zero => simp [overlay]
  | succ k ih => simp [List.replicate_succ,overlay,ih]

theorem merge_copies (i j w : Nat) :
    merge (List.replicate i w) (List.replicate j w) = List.replicate (i+j) w := by
  induction i with
  | zero => simp [merge]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ,merge]
    | succ j =>
      rw [show i+1+(j+1) = (i+(j+1))+1 by omega]
      simp only [List.replicate_succ,merge]
      have z := ih
      simp only [List.replicate_succ] at z
      simp [z]

theorem times_observe (n k w : Nat) (t : Cotree) (p : shape t = List.replicate k w) :
    shape (times false n t) = List.replicate k ((n+1)*w) := by
  induction n with
  | zero => simpa [times] using p
  | succ n ih =>
    change shape (.sum t (times false n t)) = _
    rw [shape,p,ih,overlay_copies]
    congr 1
    simp [Nat.add_mul]
    omega

theorem times_answer (n k w : Nat) (t : Cotree) (p : shape t = List.replicate k w) :
    shape (times true n t) = List.replicate ((n+1)*k) w := by
  induction n with
  | zero => simpa [times] using p
  | succ n ih =>
    change shape (.join t (times true n t)) = _
    rw [shape,p,ih,merge_copies]
    congr 1
    simp [Nat.add_mul]
    omega

theorem regular_shape (rs : List (Bool × Nat)) (w : Nat) :
    shape (regular rs w) = List.replicate (conflictBranches rs) (observationalBranches rs*w) := by
  induction rs with
  | nil => simp [regular,shape,conflictBranches,observationalBranches]
  | cons r rs ih =>
    obtain ⟨j,n⟩ := r
    cases j
    · change shape (times false n (regular rs w)) =
        List.replicate (1*conflictBranches rs) (((n+1)*observationalBranches rs)*w)
      rw [Nat.one_mul,times_observe n _ _ _ ih,Nat.mul_assoc]
    · change shape (times true n (regular rs w)) =
        List.replicate ((n+1)*conflictBranches rs) ((1*observationalBranches rs)*w)
      rw [Nat.one_mul]
      exact times_answer n _ _ _ ih

theorem prefix_copies (k l w : Nat) :
    pref k (List.replicate l w) = min k l * w := by
  induction k generalizing l with
  | zero => simp [pref]
  | succ k ih =>
    cases l with
    | zero => simp [pref]
    | succ l =>
      simp only [List.replicate_succ,pref_cons,ih]
      rw [show min (k+1) (l+1) = min k l+1 by omega,Nat.succ_mul]
      omega

theorem regular_budget (rs : List (Bool × Nat)) (w cap target : Nat) :
    (∃ u, Attain (regular rs w) cap u ∧ target ≤ u) ↔
    target ≤ min cap (conflictBranches rs) * (observationalBranches rs*w) := by
  rw [fixed_budget_iff,regular_shape,prefix_copies]

end Correlated.Regular
