import CoinOperator

noncomputable section
namespace Needle

/-- High count on four bits minus low count shifted by two. Their mean and
variance agree, so the difference factors through a third difference. -/
theorem four_bits (F : ℕ → ℝ) (i : ℕ) :
    256 * (op true 4 F i - op false 4 F (i+2)) =
      -(thirdDiff F i + 15*thirdDiff F (i+1) + 15*thirdDiff F (i+2) + thirdDiff F (i+3)) := by
  rw [op_step true 3,op_step false 3]
  simp only [op_step _ 2,op_step _ 1,op_step _ 0,op_zero,thirdDiff,diff,Nat.add_assoc]
  norm_num [pbit]
  ring

def layered (F : ℕ → ℝ) (k l : ℕ) := op true (4*k) (op false (4*l) F)

theorem third_layered {F : ℕ → ℝ} {n k l : ℕ}
    (r : unitTest F) (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1))
    (v : 3*n ≤ 4*k ∨ 3*n ≤ 4*l) (i : ℕ) :
    |b^3 * thirdDiff (layered F k l) i| ≤ 4 := by
  unfold layered
  rcases v with a|a
  · rw [show 4*k = 3*n+(4*k-3*n) by omega,op_cat true]
    exact third_smoothing _ _ (op_unit _ _ (op_unit _ _ r)) b h i
  rw [commute,show 4*l = 3*n+(4*l-3*n) by omega,op_cat false]
  exact third_smoothing _ _ (op_unit _ _ (op_unit _ _ r)) b h i

theorem switch_block {F : ℕ → ℝ} {n k l : ℕ} (r : unitTest F)
    (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (v : 3*n ≤ 4*k ∨ 3*n ≤ 4*l) :
    b^3 * (layered F (k+1) l (2*l) - layered F k (l+1) (2*(l+1))) ≤ 1/2 := by
  have a : layered F (k+1) l = op true 4 (layered F k l) := by
    rw [layered,show 4*(k+1) = 4+4*k by omega,op_cat]
    rfl
  have c : layered F k (l+1) = op false 4 (layered F k l) := by
    rw [layered,show 4*(l+1) = 4+4*l by omega,op_cat false,commute true false]
    rfl
  rw [a,c,show 2*(l+1) = 2*l+2 by omega]
  have t (i : ℕ) := (abs_le.mp (third_layered r b h v i)).1
  have f := congrArg (fun y => b^3*y) (four_bits (layered F k l) (2*l))
  linarith only [f,t (2*l),t (2*l+1),t (2*l+2),t (2*l+3)]

theorem telescope {F : ℕ → ℝ} {n a : ℕ} (r : unitTest F)
    (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (v : 3*n+2 ≤ 2*a) (k : ℕ) (u : k ≤ a) :
    b^3 * (layered F k (a-k) (2*(a-k)) - layered F 0 a (2*a)) ≤ (k:ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let l := a-(k+1)
    have t := switch_block (k := k) (l := l) r b h (by unfold l;omega)
    have m := ih (by omega)
    rw [show a-k = l+1 by unfold l;omega] at m
    change b^3 * (layered F (k+1) l (2*l) - _) ≤ _
    push_cast
    linarith only [t,m]

theorem reflection_estimate {F : ℕ → ℝ} {n a : ℕ} (r : unitTest F)
    (b : ℝ) (h : b^2 ≤ (3/4)*((n:ℝ)+1)) (v : 3*n+2 ≤ 2*a) :
    b^3 * (mass true (4*a) F -
        mass false (4*a) (fun k => F (2*a+k))) ≤ (a:ℝ)/2 := by
  have q := telescope r b h v a le_rfl
  simp only [Nat.sub_self,Nat.mul_zero,layered,op_zero] at q
  simpa only [op,zero_add] using q

end Needle

#print axioms Needle.four_bits
#print axioms Needle.third_layered
#print axioms Needle.switch_block
#print axioms Needle.telescope
#print axioms Needle.reflection_estimate
