import HardBudget
namespace Switching
open Rolling Bridge Beacon Window

variable {b k n i : Nat}

theorem hard_to_mean {r : Nat} {E : Writer b} (g : Limit k E r) :
    cash k E [] ≤ r*96^(4*k) := by
  have e (i : Nat) (_ : i<8^(4*k)) :
      actual k [] (4*k) i*billAt k E [] i ≤ actual k [] (4*k) i*r :=
    Nat.mul_le_mul_left _ (g _ (split_time k i).2.1 (split_time k i).2.2.2)
  have z := le_sum e
  rw [sum_right,normalization,Nat.mul_comm _ r] at z
  exact z

theorem pathwise_frontier (p : 0<k) {E : Writer b} {r : Nat} {out : Report b}
    (a : Adequate k E out []) (c : Limit k E r) :
    34*k<32*r+25*(b-3*k) := by
  have u := expected_frontier (h:=[]) p trivial out a
  have t := Nat.mul_le_mul_left 32 (hard_to_mean c)
  have z := Nat.lt_of_lt_of_le u (Nat.add_le_add_right t _)
  rw [←Nat.mul_assoc,←Nat.add_mul] at z
  exact Nat.lt_of_mul_lt_mul_right z

theorem dist_one (p : Reg b) (i n : Nat) : dist p (flip p i) n≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [dist_next]
    by_cases t : i=n+1
    · have z := const_dist (p:=p) (q:=flip p i) (Nat.zero_le n) (by
        intro j _ l
        have e : ¬j+1=i := by omega
        simp [bit,Rolling.flip,e])
      rw [z,show dist p (flip p i) 0=0 by rfl,Nat.zero_add]
      split <;> decide
    · have z : bit p n=bit (flip p i) n := by simp [bit,Rolling.flip,Ne.symm t]
      rw [z,ite_eq_left rfl,Nat.add_zero]
      exact ih

def liftWriter (E : Encoder b) : Writer b := fun t p a => flip p (E t p a)

theorem lift_same (E : Encoder b) (u : Word) : atW (liftWriter E) u=run E u := by
  induction u with
  | nil => rfl
  | cons i w ih => rw [atW,ih,run];rfl

theorem lift_cost (E : Encoder b) (u : Word) : charge (liftWriter E) [] u≤u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [charge,List.append_nil,List.append_nil,List.length_cons,atW]
    exact Nat.add_le_add ih (dist_one _ _ _)

theorem easy_budget (p : 0<k) :
    ∃ (E : Writer (3*k)) (out : Report (3*k)), Limit k E k ∧
      (∀ t s a, dist s (E t s a) (3*k)≤1) ∧
      (∀ w, Legal 8 w → (channel k w 1 : Rat)=96*out w.length (atW E w)) := by
  obtain ⟨f,z,_,ok⟩ := (both_exact p).2
  refine ⟨liftWriter f,z,?_,fun _ _ _ => dist_one _ _ _,?_⟩
  · intro w _ h
    exact Nat.le_trans (lift_cost f w) (Nat.le_of_eq h)
  · intro w g
    rw [lift_same];exact ok _ g

end Switching

#print axioms Switching.hard_to_mean
#print axioms Switching.pathwise_frontier
#print axioms Switching.dist_one
#print axioms Switching.lift_same
#print axioms Switching.lift_cost
#print axioms Switching.easy_budget
