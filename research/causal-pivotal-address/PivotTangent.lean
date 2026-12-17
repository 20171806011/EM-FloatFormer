import PivotConjugacy
namespace Pivotal

theorem constant_step (h : Nat) (v : 9≤h) : 32^4*(3+5*h)≤3*7^h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases e : h=8
    · subst h;decide
    · have k := ih (by omega)
      rw [Nat.pow_succ];omega

theorem tangent_small (r t : Nat) (l : r<5) :
    32^r*(3+5*t) ≤ 3*7^t + 32^r*(9*r) := by
  by_cases h : t<9
  · exact (by decide +kernel :
      ∀ u : Fin 5, ∀ v : Fin 9,
      32^u.val*(3+5*v.val) ≤ 3*7^v.val + 32^u.val*(9*u.val)) ⟨r,l⟩ ⟨t,h⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show r≤4 by omega)))
      (Nat.le_trans (constant_step t (by omega)) (Nat.le_add_right _ _))

theorem tangent (m h : Nat) : 32^m*(3+5*h) ≤ 3*7^h + 32^m*(9*m) := by
  induction m using Nat.strongRecOn generalizing h with
  | ind m ih =>
    by_cases e : m<5
    · exact tangent_small m h e
    by_cases f : h<9
    · have v : 3+5*h≤9*m := by omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ v) (Nat.le_add_left _ _)
    obtain ⟨r,a⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    obtain ⟨t,b⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt f)
    have u := Nat.mul_le_mul_left (32^5) (ih r (by omega) t)
    have j := Nat.mul_le_mul_right (3*7^t) (show 32^5≤7^9 by decide)
    rw [a,b,Nat.pow_add,Nat.pow_add]
    grind

theorem tangent_sum {U m : Nat} {v : Nat → Nat}
    (l : sigma U (fun i => 7^v i) ≤ U*32^m) :
    5*sigma U v ≤ 9*(U*m) := by
  have p := mono (n:=U) (fun u _ => tangent m (v u))
  rw [linear,unionSum,constant,linear,unionSum,linear,constant] at p
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos (n:=m) (show 0<32 by decide))
  grind

end Pivotal

#print axioms Pivotal.constant_step
#print axioms Pivotal.tangent_small
#print axioms Pivotal.tangent
#print axioms Pivotal.tangent_sum
