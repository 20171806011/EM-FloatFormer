import MarkovPrice
noncomputable section
namespace Marginal

variable {q a u v r s t : ℝ} {p m n : ℕ}

theorem fall_bound (hq : 0 ≤ q) (h : q ≤ 1) (n : ℕ) :
    q^n*(1+(1+n)*(1-q))^2 ≤ 4 := by
  let r := 1-q
  have r0 : 0 ≤ r := sub_nonneg.mpr h
  have aux (x : ℝ) (x0 : 2 ≤ x) : q*(x+r)^2 ≤ x^2 := by
    have c : q=1-r := by unfold r; ring
    rw [c]
    linarith [mul_nonneg r0 (show 0 ≤ x^2-2*x + (2*x-1)*r+r^2 by
      nlinarith [mul_nonneg (show 0 ≤ 2*x-1 by linarith) r0,sq_nonneg r])]
  have bound (k : ℕ) : q^k*(2+k*r)^2 ≤ 4 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ,show 2+((k:ℝ)+1)*r=2+k*r+r by ring,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (aux _ (le_add_of_nonneg_right (by positivity)))
        (pow_nonneg hq k)).trans ih
  change q^n*(1+(1+n)*r)^2 ≤ 4
  apply le_trans _ (bound n)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  exact pow_le_pow_left₀ (by positivity) (by unfold r; linarith) _

theorem step_drop (hq : 0 ≤ q) (h : q ≤ 1) (nm : n ≤ m) :
    (1+(m:ℝ))*(q^n-q^m) ≤ ((m:ℝ)-n)*q^n*(1+(1+n)*(1-q)) := by
  have b (j : ℕ) : 1-q^j ≤ (j:ℝ)*(1-q) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have low : q^j ≤ 1 := by simpa using pow_le_pow_left₀ hq h j
      rw [pow_succ,Nat.cast_succ]
      nlinarith
  have a := mul_le_mul_of_nonneg_left (b (m-n)) (pow_nonneg hq n)
  rw [Nat.cast_sub nm,mul_sub,← pow_add,Nat.add_sub_of_le nm] at a
  have g : (n:ℝ) ≤ m := by exact_mod_cast nm
  linarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1+(n:ℝ)),
    mul_nonneg (sub_nonneg.mpr g) (pow_nonneg hq m)]

theorem age_delta (hp : 0 < p) (hs : 0 < s) (st : s ≤ t) :
    (t-s)*phi p s ≤ p*t*(phi p s-phi p t) := by
  have g := power_error (phi_pos _ _).le (phi_anti hp hs st) p
  have h := mul_le_mul_of_nonneg_left g (mul_nonneg hs.le (hs.trans_le st).le)
  have l := phi_law hp hs
  have k := phi_law hp (hs.trans_le st)
  linear_combination h + (p*t*(phi p s-phi p t)-t*phi p s)*l + s*phi p s*k

theorem stretch (hp : 0 < p) (ha : 0 < a) (hs : 0 < s) :
    a ≤ phi p s * (1+s*a^p) := by
  have u := phi_pos p s
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [mul_pow]
  calc
    _ = phi p s^p*(s*a^p) := by linear_combination -a^p*(phi_law hp hs)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) hp.ne')) (by positivity)

theorem proxy_slope (hp : 0 < p) (ha : 0 < a) (q0 : 0 ≤ q) (eq : 1-q=a^p)
    (z : n ≤ m) : a*(q^n-q^m) ≤ 4*p*(bare p n-bare p m) := by
  have q1 : q ≤ 1 := by linarith [pow_pos ha p]
  have d : q^m ≤ q^n := pow_le_pow_of_le_one q0 q1 z
  have nm : (n:ℝ) ≤ m := by exact_mod_cast z
  let s := 1+(n:ℝ)
  let t := 1+(m:ℝ)
  let b := 1+s*(1-q)
  have s0 : 0 < s := by unfold s; positivity
  have st : s ≤ t := by unfold s t; linarith
  have b0 : 0 ≤ b := by unfold b; rw [eq]; positivity
  have j := step_drop q0 q1 z
  change t*_ ≤ _*b at j
  have da := age_delta (p:=p) hp s0 st
  have g : a ≤ phi p s*b := by unfold b; rw [eq]; exact stretch hp ha s0
  have f : q^n*b^2 ≤ 4 := fall_bound q0 q1 n
  have ph0 := phi_pos p s
  apply le_of_mul_le_mul_left _ (s0.trans_le st)
  change t*(a*(q^n-q^m)) ≤ t*(4*p*(phi p s-phi p t))
  calc
    _ ≤ t*(phi p s*b*(q^n-q^m)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right g (sub_nonneg.mpr d)) (s0.trans_le st).le
    _ = phi p s*b*(t*(q^n-q^m)) := by ring
    _ ≤ phi p s*b*(((m:ℝ)-n)*q^n*b) :=
      mul_le_mul_of_nonneg_left j (by positivity)
    _ = (t-s)*phi p s*(q^n*b^2) := by unfold t s; ring
    _ ≤ (t-s)*phi p s*4 := mul_le_mul_of_nonneg_left f
      (mul_nonneg (sub_nonneg.mpr st) ph0.le)
    _ ≤ _ := by linarith

theorem proxy_chord (hp : 0 < p) (ha : 0 < a) (q0 : 0 ≤ q) (eq : 1-q=a^p)
    (n m : ℕ) : a^2*(q^n-q^m)^2 ≤ 25*(p:ℝ)^2*chord (bare p n) (bare p m) := by
  have q1 : q ≤ 1 := by linarith [pow_pos ha p]
  have e : (a*(q^n-q^m))^2 ≤ (4*p*(bare p n-bare p m))^2 := by
    rcases le_total n m with z|z
    · exact pow_le_pow_left₀ (mul_nonneg ha.le (sub_nonneg.mpr (pow_le_pow_of_le_one q0 q1 z)))
        (proxy_slope hp ha q0 eq z) _
    have u := pow_le_pow_left₀ (mul_nonneg ha.le
      (sub_nonneg.mpr (pow_le_pow_of_le_one q0 q1 z))) (proxy_slope hp ha q0 eq z) 2
    rw [mul_pow,mul_pow,sub_sq_comm (q^m),sub_sq_comm (bare p m)] at u
    rw [mul_pow,mul_pow]
    exact u
  have bound (k : ℕ) : bare p k ≤ 1 := phi_cap hp (le_add_of_nonneg_right (by positivity))
  have c := (chord_bounds (phi_pos _ _).le (bound n) (phi_pos _ _).le (bound m)).1
  unfold bare at e ⊢
  linarith [mul_le_mul_of_nonneg_left c (sq_nonneg (p:ℝ))]

end Marginal
#print axioms Marginal.fall_bound
#print axioms Marginal.step_drop
#print axioms Marginal.age_delta
#print axioms Marginal.stretch
#print axioms Marginal.proxy_slope
#print axioms Marginal.proxy_chord
