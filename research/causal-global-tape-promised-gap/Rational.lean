import Sharp

namespace SharedTape
noncomputable section
set_option maxRecDepth 16384

variable {a b k n m t : ℕ}

theorem endpoint (hb : 0<b)
    (check : 99*b^k*b + 100*a^k*b < 100*a*b^k) :
    (99/100:ℝ) < (a:ℝ)/b-((a:ℝ)/b)^k := by
  have p : (0:ℝ)<b := by exact_mod_cast hb
  have e : (99:ℝ)*b^k*b+100*a^k*b<100*a*b^k := by exact_mod_cast check
  rw [div_pow]
  field_simp
  linarith

theorem chord {u v z : ℝ} (hu : 0≤u) (left : u≤z) (right : z≤v) (k : ℕ) :
    (v-u)*z^k ≤ (v-z)*u^k+(z-u)*v^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have m := mul_le_mul_of_nonneg_right ih (hu.trans left)
    have sign := mul_nonneg (mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right))
      (sub_nonneg.mpr (pow_le_pow_left₀ hu (left.trans right) k))
    rw [pow_succ,pow_succ,pow_succ]
    linarith

theorem above_chord {u v z : ℝ} (hu : 0≤u) (order : u<v) (left : u≤z) (right : z≤v)
    (s : 99/100 < u-u^k) (b : 99/100 < v-v^k) : 99/100 < z-z^k := by
  have good := chord hu left right k
  have a := mul_le_mul_of_nonneg_left s.le (sub_nonneg.mpr right)
  have c := mul_le_mul_of_nonneg_left b.le (sub_nonneg.mpr left)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr order.le)
  rcases lt_or_eq_of_le left with h|h
  · have g := mul_lt_mul_of_pos_left b (sub_pos.mpr h)
    linarith
  · have g := mul_lt_mul_of_pos_left s (sub_pos.mpr (h ▸ order : z<v))
    linarith

theorem rational_window {z : ℝ} (lo : 114/115≤z) (hi : z≤115/116) :
    99/100 < z-z^761 :=
  above_chord (by norm_num) (by norm_num) lo hi
    (endpoint (a:=114) (b:=115) (k:=761) (by decide) (by decide +kernel))
    (endpoint (a:=115) (b:=116) (k:=761) (by decide) (by decide +kernel))

def hold (n : ℕ) := 1-1/(115*(n:ℝ))

theorem hold_range (hn : 0<n) : 0≤hold n ∧ hold n ≤1 := by
  have p : (1:ℝ)≤n := by exact_mod_cast hn
  unfold hold
  constructor
  · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  · exact sub_le_self _ (by positivity)

theorem hold_power (hn : 0<n) : 114/115 ≤ hold n ^ n ∧ hold n ^ n ≤ 115/116 := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  let x := 1/(115*(n:ℝ))
  have ux : x≤1 := sub_nonneg.mp (hold_range hn).1
  have px : 0 ≤ x := by unfold x; positivity
  have eq : (n:ℝ)*x=1/115 := by unfold x; field_simp
  change 114/115≤(1-x)^n ∧ (1-x)^n ≤ 115/116
  constructor
  · have low := one_add_mul_le_pow (a:= -x) (by linarith) n
    rw [←sub_eq_add_neg,mul_neg,eq] at low
    linarith
  · have hi := one_add_mul_le_pow (a:=x) (by linarith) n
    rw [eq] at hi
    have y := mul_le_mul_of_nonneg_right hi (pow_nonneg (sub_nonneg.mpr ux) n)
    rw [←mul_pow] at y
    have b : ((1+x)*(1-x))^n ≤ 1 := pow_le_one₀
      (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
    linarith

theorem explicit99 (hn : 0<n) (high : 761*n≤m) (mt : m<t) :
    99/100 < prob (coin (hold n) (hold_range hn).1 (hold_range hn).2)
      action true id t n m := by
  obtain ⟨hr,hu⟩ := hold_range hn
  rw [bernoulli _ _ (by omega) mt]
  have h := pow_le_pow_of_le_one hr hu high
  rw [Nat.mul_comm 761 n,pow_mul] at h
  obtain ⟨lo,hi⟩ := hold_power hn
  exact lt_of_lt_of_le (rational_window lo hi) (sub_le_sub_left h (hold n^n))

#print axioms endpoint
#print axioms chord
#print axioms above_chord
#print axioms rational_window
#print axioms hold_range
#print axioms hold_power
#print axioms explicit99

end
end SharedTape
