import Phase
namespace AutonomousHorizon
set_option maxHeartbeats 3000000

def firstHigh (q low high : Rat) : Nat → Rat
  | 0 => low
  | t+1 => q*high+(1-q)*firstHigh q low high t

theorem firstHigh_closed (q low high : Rat) (t : Nat) :
    firstHigh q low high t = high-(1-q)^t*(high-low) := by
  induction t with
  | zero => simp [firstHigh]; grind
  | succ t ih => rw [firstHigh,ih,Rat.pow_succ]; grind

theorem deterministic_125 : firstHigh (1/8) (1/10) (3/10) 1 = 1/8 := by decide +kernel

theorem adaptive16 : (27:Rat)/100 < firstHigh (1/8) (1/10) (3/10) 16 := by
  decide +kernel


theorem histProduct (q : Rat) (n : Nat) :
    firstHigh q 0 1 n = 1-(1-q)^n := by
  rw [firstHigh_closed]; grind

theorem Bernoulli (q : Rat) (_hq : 0 ≤ q) (hr : q ≤ 1) (n : Nat) :
    1-(n:Rat)*q ≤ (1-q)^n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ n ih =>
    have hm := Rat.mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ 1-q)
    have ha := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (sq_nonneg q)
    rw [Rat.pow_succ,Rat.natCast_add]
    unfold sq at *
    grind

theorem renewed_decay (q : Rat) (_hq : 0 ≤ q) (hr : q ≤ 1) (n : Nat) :
    (1-q)^n*(1+(n:Rat)*q) ≤ 1 := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ n ih =>
    have hterm := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (sq_nonneg q)
    have hk := sq_nonneg q
    have hj : (1-q)*(1+((n+1:Nat):Rat)*q) ≤ 1+(n:Rat)*q := by 
      rw [Rat.natCast_add]; unfold sq at hterm hk; grind
    have hm := Rat.mul_le_mul_of_nonneg_left hj (Rat.pow_nonneg (n:=n) (by grind : 0 ≤ 1-q))
    rw [Rat.pow_succ]
    grind

theorem strictly_positive_short (n : Nat) :
    ∃ q : Rat, 0 < q ∧ q ≤ 1 ∧ firstHigh q 0 1 n ≤ 1/4 := by
  let d : Rat := 4*((n:Rat)+1)
  have hp : 0 < d := by
    have hn := Rat.natCast_nonneg (a:=n)
    unfold d; grind
  let q := d⁻¹
  have hi : 0 < q := Rat.inv_pos.mpr hp
  have hx : d*q = 1 := Rat.mul_inv_cancel d (Rat.ne_of_gt hp)
  have h1 : q ≤ 1 := by
    have hm := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (Rat.le_of_lt hi)
    unfold d at hx
    grind
  refine ⟨q,hi,h1,?_⟩
  have hB := Bernoulli q (Rat.le_of_lt hi) h1 n
  rw [histProduct]
  unfold d at hx
  grind

theorem wide_prefix_failure (q : Rat) (hq : 0 ≤ q) (h1 : q ≤ 1) (n : Nat)
    (hh : 1 ≤ (n:Rat)*q) : (1:Rat)/2 ≤ firstHigh q 0 1 n := by
  have ht := renewed_decay q hq h1 n
  have hm := Rat.mul_le_mul_of_nonneg_left (by grind : 2 ≤ 1+(n:Rat)*q)
    (Rat.pow_nonneg (n:=n) (by grind : 0 ≤ 1-q))
  rw [histProduct]
  grind

end AutonomousHorizon
