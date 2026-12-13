import Support
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace Transcript

theorem small_power (n : ℕ) (a : ℝ) (p : 0 ≤ a) (h : a ≤ 1)
    (v : n*a=1/4) : (1+a)^n ≤ 4/3 := by
  have b : (3:ℝ)/4 ≤ (1-a)^n := by
    have t := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
    rw [← sub_eq_add_neg] at t
    linarith
  have j : (1-a)^n * (1+a)^n ≤ 1 := by
    rw [← mul_pow]
    have s := pow_le_pow_left₀ (show 0 ≤ (1-a)*(1+a) by
      exact mul_nonneg (by linarith) (by linarith))
      (show (1-a)*(1+a) ≤ 1 by nlinarith) n
    simpa using s
  linarith only [j,mul_le_mul_of_nonneg_right b (show 0 ≤ (1+a)^n by positivity)]

theorem sparse_power (n k : ℕ) (t : 0<n) (a : ℝ) (e : a^2=k/(4*(n:ℝ))) :
    (1+a^2)^n ≤ (4/3:ℝ)^k := by
  let v := (1:ℝ)/(4*n)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast t
  have d : 0 ≤ v := by unfold v;positivity
  have j : v ≤ 1 := by
    unfold v
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have b : (n:ℝ)*v=1/4 := by unfold v;field_simp
  have x : 1+a^2 ≤ (1+v)^k := by
    have g := one_add_mul_le_pow (show -2 ≤ v by linarith) k
    rw [e]
    unfold v at g
    convert g using 1
    ring
  calc
    (1+a^2)^n ≤ ((1+v)^k)^n := pow_le_pow_left₀ (by positivity) x n
    _ = ((1+v)^n)^k := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (small_power n v d j b) k

theorem support_factor (n k N : ℕ) (h : 1 ≤ k) (t : 0 < n)
    (c : N*2^k ≤ 2^n) (a : ℝ) (e : a^2=k/(4*(n:ℝ))) :
    (N:ℝ)*(1+a^2)^n ≤ (2/3:ℝ)*2^n := by
  have u := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num : (2/3:ℝ) ≤ 1) h
  rw [pow_one] at u
  have nc : (N:ℝ)*2^k ≤ 2^n := by exact_mod_cast c
  calc
    (N:ℝ)*(1+a^2)^n ≤ N*(4/3:ℝ)^k :=
      mul_le_mul_of_nonneg_left (sparse_power n k t a e) (by positivity)
    _ = (2/3:ℝ)^k*(N*2^k) := by
      rw [show (4/3:ℝ)=2/3*2 by norm_num,mul_pow];ring
    _ ≤ _ := mul_le_mul u nc (by positivity) (by norm_num)

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω) (P : Plan Ω n)

theorem deficit_nonneg {D : ℝ} (p : 0 < mass w s) (b : good w s P D) : 0 ≤ D := by
  have z := (charge_pos w s P).trans (stop_lower w s P b)
  by_contra! h
  have v : 4*D*mass w s < 0 := mul_neg_of_neg_of_pos (by linarith) p
  linarith

theorem hard_scale {D : ℝ} (p : 0 < mass w s) (b : good w s P D)
    (k : ℕ) (u : 1 ≤ k) (t : 0 < n) (c : s.card*2^k ≤ 2^n) :
    Real.sqrt ((k:ℝ)/(4*n)) ≤ 24*D := by
  let a := Real.sqrt ((k:ℝ)/(4*n))
  have j := deficit_nonneg w s P p b
  by_contra! h
  change 24*D < a at h
  have e : a^2=k/(4*(n:ℝ)) := Real.sq_sqrt (by positivity)
  have l := clipped_bound w s P b p (show 4*D ≤ a by linarith)
  have r := mul_le_mul_of_nonneg_right (support_factor n k _ u t c a e) (sq_nonneg a)
  have v : (a-4*D)^2 ≤ 2/3*a^2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^n by positivity)
    linarith only [l,r]
  have d := mul_pos (show 0 < a-24*D by linarith) (show 0 < 11*a-24*D by linarith)
  linarith only [v,d,sq_nonneg a]

theorem hard_square {D : ℝ} (p : 0 < mass w s) (b : good w s P D)
    (k : ℕ) (u : 1 ≤ k) (t : 0 < n) (c : s.card*2^k ≤ 2^n) :
    (k:ℝ) ≤ 2304*n*D^2 := by
  have h := mul_self_le_mul_self (Real.sqrt_nonneg _) (hard_scale w s P p b k u t c)
  rw [← sq,Real.sq_sqrt (by positivity)] at h
  have g := (div_le_iff₀ (by positivity)).mp h
  linarith only [g]

end Transcript
end

#print axioms Transcript.small_power
#print axioms Transcript.sparse_power
#print axioms Transcript.support_factor
#print axioms Transcript.deficit_nonneg
#print axioms Transcript.hard_scale
#print axioms Transcript.hard_square
