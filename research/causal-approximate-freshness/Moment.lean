import Tail
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace Transcript
open Real

theorem tail_moment (n j : ℕ) (x b : ℝ) :
    x*n*imbalance n j + (1-b)*tailCount n j ≤
      exp (-b)*(exp x+exp (-x))^n := by
  induction n generalizing j b with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,tailCount,pow_zero,mul_one]
    split
    · simp only [Nat.cast_one,mul_one]
      linarith only [add_one_le_exp (-b)]
    simp only [Nat.cast_zero,mul_zero]
    exact exp_nonneg _
  | succ n ih =>
    have u := ih (j-1) (b-x)
    have v := ih j (b+x)
    rw [show -(b-x)= -b+x by ring,exp_add] at u
    rw [show -(b+x)= -b+ -x by ring,exp_add] at v
    have d : (n:ℝ)*imbalance (n+1) j =
        n*(imbalance n (j-1)+imbalance n j) := by
      cases n with
      | zero => simp
      | succ n => rw [imb_rec]
    have t : imbalance (n+1) j = (tailCount n (j-1):ℝ)-tailCount n j := by rw [imbalance]
    have a := congrArg (fun w : ℝ => x*w) d
    have l := congrArg (fun w : ℝ => x*w) t
    rw [tailCount,Nat.cast_succ,Nat.cast_add (tailCount n (j-1)) (tailCount n j),pow_succ]
    linarith only [a,l,u,v]

theorem sign_exp (x : ℝ) (h : |x| ≤ 1) :
    exp x+exp (-x) ≤ 2*exp (x^2) := by
  have a := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
  have b := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |-x| ≤ 1 by simpa using h))).2
  linarith only [a,b,add_one_le_exp (x^2)]

theorem tail_cap (n k K : ℕ) (v : K*2^k=2^n) (x : ℝ) (p : |x| ≤ 1)
    (e : (n:ℝ)*x^2=k) : exp (-(2*(k:ℝ)))*(exp x+exp (-x))^n ≤ K := by
  have a := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (exp_nonneg _) (exp_nonneg _)) (sign_exp x p) n)
    (exp_nonneg (-(2*(k:ℝ))))
  apply a.trans
  rw [mul_pow,← exp_nat_mul,e,show (2:ℝ)^n = K*2^k by exact_mod_cast v.symm]
  have b : (2:ℝ)^k ≤ exp k := by
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) k
    rwa [← exp_nat_mul,mul_one] at z
  rw [exp_neg,← div_eq_inv_mul]
  apply (div_le_iff₀ (exp_pos _)).mpr
  rw [two_mul,exp_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
    le_rfl (exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (exp_nonneg _)) |>.trans_eq
      (by ring)

-- H is a complete tail.  The preceding tail adds A+B points.
-- R is the number of unused source atoms, all sent to the all-ones word.
theorem padding_bound (H K A B R z c : ℝ)
    (a : 0 ≤ R) (b : R ≤ A+B) (d : H+R=K) (p : 1 ≤ c) (kp : 0 ≤ K)
    (s : z*A+(1-c)*H ≤ K) (t : z*B+(1-c)*(H+A+B) ≤ K) :
    z*(A+R) ≤ 3*c*K := by
  have x : z*A ≤ c*K := by
    linarith only [s,mul_nonneg (sub_nonneg.mpr p) a,congrArg (fun u : ℝ => (1-c)*u) d]
  have m := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr b)
  have u := mul_le_mul_of_nonneg_left t a
  have j : z*(A+R)*(A+B) ≤ 3*c*K*(A+B) := by
    have v := mul_le_mul_of_nonneg_left x a
    have w := congrArg (fun y : ℝ => (1-c)*y*(A+B)) d
    linarith only [m,u,v,w,
      mul_nonneg (show 0 ≤ c*K by nlinarith) (sub_nonneg.mpr b)]
  by_cases y : 0 < A+B
  · exact le_of_mul_le_mul_right j y
  have rr : R=0 := by linarith
  rw [rr,add_zero]
  linarith only [x,mul_nonneg (show 0 ≤ c by linarith) kp]

theorem padded_cap (n j k K R : ℕ) (v : K*2^k=2^(n+1)) (h : 1 ≤ k)
    (a : tailCount (n+1) (j+1)+R=K) (b : K ≤ tailCount (n+1) j)
    (x : ℝ) (p : |x| ≤ 1) (e : ((n+1:ℕ):ℝ)*x^2=k) :
    x*((n+1:ℕ):ℝ)*(imbalance (n+1) (j+1)+R) ≤ 6*k*K := by
  have cap := tail_cap _ _ _ v x p e
  have u := (tail_moment (n+1) (j+1) x (2*k)).trans cap
  have t := (tail_moment (n+1) j x (2*k)).trans cap
  have g : (tailCount (n+1) (j+1):ℝ)+R=K := by exact_mod_cast a
  have l : (K:ℝ) ≤ tailCount (n+1) j := by exact_mod_cast b
  rw [layer_identity] at l t
  have q : (1:ℝ) ≤ k := by exact_mod_cast h
  have result := padding_bound _ _ (imbalance (n+1) (j+1)) (imbalance (n+1) j)
    _ _ _ (Nat.cast_nonneg R) (by linarith only [g,l]) g (by linarith) (Nat.cast_nonneg K) u t
  linarith only [result]

end Transcript
end

#print axioms Transcript.tail_moment
#print axioms Transcript.sign_exp
#print axioms Transcript.tail_cap
#print axioms Transcript.padding_bound
#print axioms Transcript.padded_cap
