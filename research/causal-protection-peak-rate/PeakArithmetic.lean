import TightFan
namespace Reveal
variable {A T m c q r d : ℕ}

theorem square_margin (wide : 2≤A) (large : 8≤m) : 4*m*m≤A^m := by
  apply le_trans _ (Nat.pow_le_pow_left wide m)
  induction m,large using Nat.le_induction with
  | base => decide
  | succ i le ih =>
    rw [pow_succ]
    nlinarith

theorem arithmetic_margin (large : 8≤m) (mass : 4*m*m≤T) :
    (m+2)*(2*m+3*T)≤4*m*(T-2) := by
  have h := Nat.mul_le_mul_right T large
  have a : T=T-2+2 := by
    have := Nat.mul_le_mul_left (4*m) large
    omega
  nlinarith [congrArg (fun x => m*x) a]

theorem small_peak (wide : 2≤A) (large : 8≤m) (start : A^m≤T)
    (pay : T-2≤c*(m+2)) (short : r≤m)
    (width : 4*d≤2*r+3*A^r) : d≤c*r := by
  by_cases z : r=0
  · rw [z,pow_zero] at width
    omega
  have lo := (power_ratio wide (show 0<r by omega) short).trans (Nat.mul_le_mul_left r start)
  have bill : 4*m*d≤r*(2*m+3*T) := by
    have h := Nat.mul_le_mul_left m width
    nlinarith
  have h := (arithmetic_margin large ((square_margin wide large).trans start)).trans
    (Nat.mul_le_mul_left (4*m) pay)
  apply Nat.le_of_mul_le_mul_left (c:=(m+2)*(4*m)) _ (by positivity)
  calc
    (m+2)*(4*m)*d = (m+2)*(4*m*d) := by ring
    _ ≤ (m+2)*(r*(2*m+3*T)) := Nat.mul_le_mul_left _ bill
    _ = r*((m+2)*(2*m+3*T)) := by ring
    _ ≤ r*(4*m*(c*(m+2))) := Nat.mul_le_mul_left _ h
    _ = (m+2)*(4*m)*(c*r) := by ring

theorem twice (large : 8≤m) (mass : 4*m*m≤T) (pay : T-2≤c*(m+2)) :
    2≤c ∧ 2*(m+2)≤T := by
  have g := Nat.mul_le_mul_left (4*m) large
  constructor
  · by_contra! small
    have f := Nat.mul_le_mul_right (m+2) (show c≤1 by omega)
    omega
  omega

theorem large_peak (large : 8≤m) (mass : 4*m*m≤T) (pay : T-2≤c*(m+2))
    (late : m+2≤r) (time : r≤T) :
    fractionNeed (T-r) r≤c*r := by
  obtain ⟨g,b⟩ := twice large mass pay
  by_cases e : r=m+2
  · subst r
    unfold fractionNeed
    split_ifs <;> omega
  have h := Nat.mul_le_mul_left c (show m+2+1≤r by omega)
  rw [Nat.mul_add c (m+2) 1,Nat.mul_one] at h
  unfold fractionNeed
  split_ifs <;> omega

#print axioms square_margin
#print axioms arithmetic_margin
#print axioms small_peak
#print axioms twice
#print axioms large_peak
end Reveal
