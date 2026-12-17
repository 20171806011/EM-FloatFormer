import Std

namespace BudgetSynthesis

def parity {I : Type} (xs : List I) (x : I → Bool) : Bool :=
  match xs with
  | [] => false
  | i::is => Bool.xor (x i) (parity is x)

def vx {I : Type} (x y : I → Bool) : I → Bool := fun i => Bool.xor (x i) (y i)

theorem parity_add {I : Type} (xs : List I) (x y : I → Bool) :
    parity xs (vx x y) = Bool.xor (parity xs x) (parity xs y) := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    simp only [parity,vx,ih]
    cases x i <;> cases y i <;> cases parity tail x <;> cases parity tail y <;> decide

theorem parity_empty {I : Type} (x : I → Bool) : parity [] x = false := by
  rfl

theorem parity_append {I : Type} (xs ys : List I) (x : I → Bool) :
    parity (xs++ys) x = Bool.xor (parity xs x) (parity ys x) := by
  induction xs with
  | nil => simp [parity]
  | cons i tail ih =>
    simp only [List.cons_append,parity,ih]
    cases x i <;> cases parity tail x <;> cases parity ys x <;> decide

theorem parity_filter_partition {I : Type} (xs : List I) (keep : I → Bool) (x : I → Bool) :
    parity xs x = Bool.xor (parity (xs.filter keep) x)
                         (parity (xs.filter fun i => !(keep i)) x) := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    cases hk : keep i
    · simp only [List.filter_cons,hk,Bool.not_false,parity,ih,if_false,if_true]
      change Bool.xor (x i) (Bool.xor (parity (tail.filter keep) x)
        (parity (tail.filter fun j => !(keep j)) x)) =
          Bool.xor (parity (tail.filter keep) x) (Bool.xor (x i) (parity (tail.filter fun j => !(keep j)) x))
      cases x i <;> cases parity (tail.filter keep) x <;>
        cases parity (tail.filter fun j => !(keep j)) x <;> decide
    · simp only [List.filter_cons,hk,Bool.not_true,parity,ih,if_false,if_true]
      change Bool.xor (x i) (Bool.xor (parity (tail.filter keep) x)
        (parity (tail.filter fun j => !(keep j)) x)) =
          Bool.xor (Bool.xor (x i) (parity (tail.filter keep) x)) (parity (tail.filter fun j => !(keep j)) x)
      cases x i <;> cases parity (tail.filter keep) x <;>
        cases parity (tail.filter fun j => !(keep j)) x <;> decide

theorem filter_lengths_partition {I : Type} (xs : List I) (keep : I → Bool) :
    (xs.filter keep).length+(xs.filter fun i => !(keep i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    cases hk : keep i <;> simp [List.filter_cons,hk] <;> omega

def ResRep {I : Type} (U : (I → Bool) → Prop) (q p : List I) : Prop :=
  ∀ u, U u → parity q u = parity p u

theorem dropping_null_subset {I : Type} (U : (I → Bool) → Prop)
    (q p : List I) (keep : I → Bool) (rep : ResRep U q p)
    (null : ∀ u, U u → parity (p.filter fun i => !(keep i)) u = false) :
    ResRep U q (p.filter keep) := by
  intro u hu
  rw [rep u hu, parity_filter_partition p keep u, null u hu]
  cases parity (p.filter keep) u <;> decide

theorem minimum_read_plan_has_no_nonempty_null_subset {I : Type}
    (U : (I → Bool) → Prop) (q p : List I)
    (rep : ResRep U q p) (minimal : ∀ r, ResRep U q r → p.length ≤ r.length)
    (keep : I → Bool) (nonempty : 0 < (p.filter fun i => !(keep i)).length)
    (null : ∀ u, U u → parity (p.filter fun i => !(keep i)) u = false) : False := by
  have h := minimal (p.filter keep) (dropping_null_subset U q p keep rep null)
  have e := filter_lengths_partition p keep
  omega

theorem affine_assembly {I : Type} (U : (I → Bool) → Prop)
    (q p : List I) (rep : ResRep U q p) (a x h : I → Bool) (ok : U h) :
    parity q (vx (vx x a) h) =
      Bool.xor (parity p (vx (vx x a) h))
        (Bool.xor (parity (q++p) x) (parity (q++p) a)) := by
  simp only [parity_add,parity_append,rep h ok]
  cases parity q x <;> cases parity q a <;> cases parity p x <;>
    cases parity p a <;> cases parity p h <;> decide

theorem common_report_forces_cached_correction {I : Type} (U : (I → Bool) → Prop)
    (q p : List I) (rep : ResRep U q p) (a x x' h h' : I → Bool)
    (ih : U h) (ih' : U h')
    (sameRead : parity p (vx (vx x a) h) = parity p (vx (vx x' a) h'))
    (sameOut : parity q (vx (vx x a) h) = parity q (vx (vx x' a) h')) :
    parity (q++p) x = parity (q++p) x' := by
  rw [affine_assembly U q p rep a x h ih,affine_assembly U q p rep a x' h' ih',sameRead] at sameOut
  have inj (k u v : Bool) (hh : Bool.xor k u = Bool.xor k v) : u = v := by
    cases k <;> cases u <;> cases v <;> simp_all
  have injR (k u v : Bool) (hh : Bool.xor u k = Bool.xor v k) : u = v := by
    cases k <;> cases u <;> cases v <;> simp_all
  exact injR _ _ _ (inj _ _ _ sameOut)

def realizes {I : Type} (ys : List I) (f src : I → Bool) : Prop :=
  ∀ i, i ∈ ys → f i = src i

theorem zero_trajectory_independent_of_old {I : Type} (U : (I → Bool) → Prop)
    (ys : List I) (surjectivity : ∀ f, ∃ h, U h ∧ realizes ys h f)
    (x a : I → Bool) :
    ∃ h, U h ∧ realizes ys (vx (vx x a) h) (fun _ => false) := by
  obtain ⟨h,hU,e⟩ := surjectivity (vx x a)
  refine ⟨h,hU,?_⟩
  intro i hi
  simp only [vx,e i hi]
  cases x i <;> cases a i <;> decide

theorem same_report_right_inverse {I : Type} (U : (I → Bool) → Prop)
    (ys : List I) (surjectivity : ∀ f, ∃ h, U h ∧ realizes ys h f)
    (x a z : I → Bool) :
    ∃ h, U h ∧ realizes ys (vx (vx x a) h) z := by
  obtain ⟨h,hU,e⟩ := surjectivity (vx (vx x a) z)
  refine ⟨h,hU,?_⟩
  intro i hi
  simp only [vx,e i hi]
  cases x i <;> cases a i <;> cases z i <;> decide

theorem stable_query_ignores_fresh_change {I : Type} (U : (I → Bool) → Prop)
    (q : List I) (stable : ResRep U q []) (x a h : I → Bool) (ok : U h) :
    parity q (vx (vx x a) h) = Bool.xor (parity q x) (parity q a) := by
  have h0 : parity q h = false := stable h ok
  simp only [parity_add,h0]
  cases parity q x <;> cases parity q a <;> decide

theorem mixed_affine_assembly {I : Type} (U : (I → Bool) → Prop)
    (oldPart q p : List I) (rep : ResRep U q p) (a x h : I → Bool) (ok : U h) :
    Bool.xor (parity oldPart x) (parity q (vx (vx x a) h)) =
      Bool.xor (parity p (vx (vx x a) h))
        (Bool.xor (parity (oldPart++(q++p)) x) (parity (q++p) a)) := by
  rw [affine_assembly U q p rep a x h ok, parity_append oldPart (q++p) x]
  cases parity oldPart x <;> cases parity p (vx (vx x a) h) <;>
    cases parity (q++p) x <;> cases parity (q++p) a <;> decide

theorem matching_old_and_fresh_shift_hides_old {I : Type} (a x h d : I → Bool) :
    vx (vx (vx x d) a) (vx h d) = vx (vx x a) h := by
  funext i
  simp only [vx]
  cases a i <;> cases x i <;> cases h i <;> cases d i <;> decide

theorem complete_current_cannot_decide_conflicting_old_part {I : Type}
    (p q : List I) (a x h d : I → Bool) (diff : parity p d = true) :
    Bool.xor (parity p x) (parity q (vx (vx x a) h)) ≠
      Bool.xor (parity p (vx x d)) (parity q (vx (vx (vx x d) a) (vx h d))) := by
  rw [matching_old_and_fresh_shift_hides_old,parity_add p x d,diff]
  cases parity p x <;> cases parity q (vx (vx x a) h) <;> decide

def wt4 (m : Nat) : Nat :=
    ((List.range 4).filter (fun j => ((m/(2^j)) % 2)==1)).length

def dual4 : List Nat := [0,3,13,14]

def corrections4 (q : Nat) : List Nat :=
    dual4.filter (fun h => wt4 (q ^^^ h) == 1)

theorem coupled_correction_pair :
    corrections4 12 = [13,14] ∧ corrections4 15 = [13,14] := by decide

theorem first_pilot_separate_corrections :
    (12 ^^^ 1 : Nat) = 13 ∧ (15 ^^^ 1 : Nat) = 14 ∧ (15 ^^^ 2 : Nat) = 13 := by decide

#print axioms parity_add
#print axioms parity_empty
#print axioms parity_append
#print axioms parity_filter_partition
#print axioms filter_lengths_partition
#print axioms dropping_null_subset
#print axioms minimum_read_plan_has_no_nonempty_null_subset
#print axioms affine_assembly
#print axioms common_report_forces_cached_correction
#print axioms zero_trajectory_independent_of_old
#print axioms same_report_right_inverse
#print axioms stable_query_ignores_fresh_change
#print axioms mixed_affine_assembly
#print axioms matching_old_and_fresh_shift_hides_old
#print axioms complete_current_cannot_decide_conflicting_old_part
#print axioms coupled_correction_pair
#print axioms first_pilot_separate_corrections

end BudgetSynthesis

