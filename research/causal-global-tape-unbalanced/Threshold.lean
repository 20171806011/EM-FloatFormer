import Probability
import Scenery
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Separation
set_option maxRecDepth 4096
noncomputable section
variable {n K : ℕ} {x : ℝ}

/-- Pick the one-step no-reset probability by specifying its n-th power. -/
theorem select (pos : 0≤x) (le : x≤1) (ln : 0<n) :
    ∃ q : ℝ, 0≤q ∧ q≤1 ∧ q^n=x := by
  let q := x^((n:ℝ)⁻¹)
  exact ⟨q,Real.rpow_nonneg pos _,Real.rpow_le_one pos le (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.rpow_inv_natCast_pow pos ln.ne'⟩

def p760 : ℝ := (9913/10000:ℝ)^761
theorem pow_760 :
    p760 < (999/1000)*(9913/10000-99/100) := by
  unfold p760
  have x : (9913/10000:ℝ)^76 < 51475/100000 := by norm_num
  have h := pow_le_pow_left₀ (by positivity : 0≤(9913/10000:ℝ)^76) x.le 10
  rw [show 761=76*10+1 by decide,pow_succ,pow_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤9913/10000)) (by norm_num)
attribute [local irreducible] p760

theorem risk_760 (len : 10≤n) :
    ∃ p : ℝ, 0≤p ∧ p≤1 ∧ 99/100 < (1-(1-p)^(760*n-1))*(1-p)^n := by
  obtain ⟨q,qn,ql,eq⟩ := select (x:=9913/10000) (by norm_num) (by norm_num) (by omega : 0<n)
  have qhi : (999/1000:ℝ)<q := by
    by_contra! neg
    have b := (pow_le_pow_of_le_one qn ql len).trans (pow_le_pow_left₀ qn neg 10)
    rw [eq] at b
    norm_num at b
  refine ⟨1-q,by linarith,by linarith,?_⟩
  rw [sub_sub_cancel,eq]
  have mult : q * (q^(760*n-1)*(9913/10000)) = p760 := by
    unfold p760
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤760*n),Nat.mul_comm 760,
      pow_mul,eq,←pow_succ]
  apply lt_of_mul_lt_mul_left _ qn
  have est := mul_lt_mul_of_pos_right qhi
    (by norm_num : (0:ℝ)<9913/10000-99/100)
  have comp := lt_trans pow_760 est
  rw [←mult] at comp
  linarith only [comp]

theorem small_power {u : ℝ} (bound : u≤1) (m : ℕ) :
    (1-u)^m*(1+(m:ℝ)*u) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (1-u)*(1+((m:ℝ)+1)*u) ≤ 1+(m:ℝ)*u := by
      have q : (0:ℝ) ≤ (m:ℝ)+1 := by positivity
      linarith [mul_nonneg q (sq_nonneg u)]
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left e (pow_nonneg (sub_nonneg.mpr bound) _)) ih

theorem small_risk {m : ℕ} (pos : 0<m) (len : 0<n) (large : 4*m^2+1≤K) :
    ∃ p : ℝ, 0≤p ∧ p≤1 ∧
      1-1/(m:ℝ) < (1-(1-p)^(K*n-1))*(1-p)^n := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast pos
  let u : ℝ := 1/(2*(m:ℝ))
  have up : 0<u := one_div_pos.mpr (by linarith)
  have ub : u≤1 := (div_le_iff₀ (by linarith : (0:ℝ)<2*m)).mpr (by linarith)
  obtain ⟨q,qn,ql,eq⟩ := select (sub_nonneg.mpr ub) (sub_le_self _ up.le) len
  have l : n*(4*m^2)≤K*n-1 := by
    have e := Nat.mul_le_mul_right n large
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (4*m^2)] at e
    omega
  have upper := pow_le_pow_of_le_one qn ql l
  rw [pow_mul,eq] at upper
  have est := small_power ub (4*m^2)
  have den : (2*(m:ℝ))*u=1 := mul_one_div_cancel (by linarith)
  have aux : ((4*m^2 : ℕ):ℝ)*u=2*m := by
    push_cast
    linarith [congrArg (fun v => 2*(m:ℝ)*v) den]
  rw [aux] at est
  have below : q^(K*n-1)<u := by
    apply lt_of_mul_lt_mul_right _ (by linarith : (0:ℝ)≤1+2*m)
    apply lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right upper (by linarith)) est)
    linarith
  have e2 : 1/(m:ℝ) = 2*u := by
    apply (div_eq_iff (by linarith : (m:ℝ)≠0)).mpr
    linarith
  refine ⟨1-q,by linarith,by linarith,?_⟩
  rw [sub_sub_cancel,eq,e2]
  nlinarith [mul_nonneg (pow_nonneg qn (K*n-1)) up.le]

/-- No conflict with a bound requiring (W+2) times error below one. -/
theorem width_floor {L : ℕ} (large : 1≤L) (pos : 1≤n) {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    1 ≤ (L:ℝ)*(1-(1-(1-p)^(L-1))*(1-p)^n) := by
  let e := 1-(1-(1-p)^(L-1))*(1-p)^n
  have a : 0 ≤ 1-p := by linarith
  have b : 1-p ≤ 1 := by linarith
  have u : (1-p)^(L-1)≤1 := pow_le_one₀ a b
  have v := pow_le_pow_of_le_one a b pos
  rw [pow_one] at v
  have p1 : p≤e := by
    unfold e
    linarith [mul_nonneg (pow_nonneg a (L-1)) (pow_nonneg a n)]
  have p2 : (1-p)^(L-1)≤e := by
    unfold e
    linarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (v.trans b))]
  have aux (m : ℕ) : 1-(m:ℝ)*p ≤ (1-p)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have w := mul_le_mul_of_nonneg_right ih a
      rw [Nat.cast_succ,pow_succ]
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg p)]
  have r := (aux (L-1)).trans p2
  have t := mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg (α:=ℝ) (L-1))
  rw [Nat.cast_sub large,Nat.cast_one] at r t
  change 1 ≤ (L:ℝ)*e
  linarith

#print axioms select
#print axioms pow_760
#print axioms risk_760
#print axioms small_power
#print axioms small_risk
#print axioms width_floor
end
end Separation
