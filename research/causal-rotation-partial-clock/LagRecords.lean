import Lag
import Certificates

/-! Exact periodic nonmonotonicity for a four-word Cartesian restriction,
at T=6 and uniformly at all sufficiently large denominators. -/
noncomputable section
namespace PhaseCost.Lag
open PhaseCost.Rotation PhaseCost.Angles Real Finset
open scoped ComplexConjugate

variable {T d q : ℕ} {a : Input}

theorem pulse_axis (j : Bool) (a : Input) (T t : ℕ) :
    |proj j (pulse T t a)| = |proj j (frame T t)| * a.val / T := by
  have aux : proj j (pulse T t a) = proj j (frame T t) * a.val / T := by
    unfold pulse
    rw [← Complex.ofReal_natCast]
    cases j <;> simp [proj,Complex.mul_re,Complex.mul_im]
  rw [aux,abs_div,abs_mul,abs_of_nonneg a.property.1,abs_of_nonneg (Nat.cast_nonneg T : 0 ≤ (T:ℝ))]

theorem geometry_by_axes (pos : 0 < a.val) (later : 0 < d) (time : d < T)
    (first : ∃ j, 2*noise T < |proj j (frame T 1)| * a.val)
    (second : ∀ j, |proj j (frame T (d+1))| * a.val ≤ 2*noise T) :
    Geometric T d a := by
  have ht := later.trans time
  have rt : 0 < (T:ℝ) := by exact_mod_cast ht
  have unit : 2*noise T^3 * T = 2*noise T := by
    rw [mul_assoc, pow_succ' (noise T),mul_assoc (noise T),noise_sq ht,mul_one]
  obtain ⟨j,h⟩ := first
  refine ⟨pos,later,time,⟨j,?_⟩,?_⟩
  · rw [A,pulse_axis,lt_div_iff₀ rt,unit]; exact h
  · intro k
    rw [B,pulse_axis,div_le_iff₀ rt,unit]; exact second k

def fiveSixths : Input := ⟨5/6,by norm_num⟩

theorem at_six : Geometric 6 3 fiveSixths := by
  have sq := noise_sq (by decide : 0 < 6)
  norm_num at sq
  have pos : 0 < noise 6 := by unfold noise; positivity
  apply geometry_by_axes (by norm_num [fiveSixths]) (by decide) (by decide)
  · refine ⟨false,?_⟩
    norm_num [frame,R,proj,pow_succ,Complex.mul_im,Complex.mul_re,fiveSixths]
    nlinarith
  · intro j
    cases j <;> norm_num [frame,R,proj,pow_succ,Complex.mul_im,Complex.mul_re,fiveSixths] <;>
      nlinarith

theorem at_six_optimal (p : ℕ) :
    Optimal (restriction 6 3 fiveSixths) 6 p (if p ∣ 3 then 3 else 2) := lag_optimum at_six p

theorem record_small (record : StrictRecord q) (large : 1 < q) :
    gap q * q ≤ 1 := by
  obtain ⟨u,hu,v,hv,ne,k,small⟩ :=
    circular (range q) (fun r => r*β) 1 zero_lt_one (by simpa using large)
  rw [card_range,mul_one] at small
  replace hu := mem_range.mp hu
  replace hv := mem_range.mp hv
  have bd : gap q ≤ |u*β-v*β-(k:ℝ)| := by
    rcases lt_or_gt_of_ne ne with h|h
    · apply (record (v-u) (by omega) (by omega)).le.trans
      apply (round_le _ (-k)).trans
      rw [Nat.cast_sub h.le,Int.cast_neg,← abs_neg (u*β-v*β-(k:ℝ))]
      exact le_of_eq (congrArg _ (by ring))
    · apply (record (u-v) (by omega) (by omega)).le.trans
      apply (round_le _ k).trans
      rw [Nat.cast_sub h.le,sub_mul]
  exact (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg q)).trans small

theorem almost_return (record : StrictRecord q) (large : 400 ≤ q) :
    ‖R^(2*q)-1‖ < 1/50 := by
  let j := round (q*β)
  have close : gap q * π = |q*θ-j*π| := error_scale q j
  have one : cis (2*(j*π)) = 1 := by
    unfold cis
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I j using 2
    ring
  have e := cis_lip ((↑(2*q:ℕ):ℝ)*θ) (2*(j*π))
  rw [cis_nat,one,← R_as_angle] at e
  apply e.trans_lt
  rw [Nat.cast_mul,Nat.cast_ofNat, mul_assoc, ← mul_sub,abs_mul,← close,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : gap q ≤ 1/400 := by
    have l : (400:ℝ) ≤ q := by exact_mod_cast large
    have m := mul_le_mul_of_nonneg_left l (show 0 ≤ gap q from abs_nonneg _)
    linarith [record_small record (by omega)]
  linarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le,pi_bounds.2]

theorem projection_near (record : StrictRecord q) (large : 400 ≤ q) (j : Bool)
    {k : ℕ} (hk : k ≤ 2*q) :
    |proj j (frame (2*q) k) - proj j (conj (R^k))| < 1/50 := by
  have h : (frame (2*q) k - conj (R^k)) * R^k = R^(2*q)-1 := by
    rw [sub_mul,frame,← pow_add,Nat.sub_add_cancel hk,mul_comm (conj _),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,R_unit,one_pow,one_pow,Complex.ofReal_one]
  have bound := almost_return record large
  rw [← h,norm_mul,norm_pow,R_unit,one_pow,mul_one] at bound
  rw [← proj_sub]
  exact (proj_le _ _).trans_lt bound

def amplitude (q : ℕ) (large : 400 ≤ q) : Input := by
  refine ⟨80*noise (2*q)/31,?_,?_⟩
  · unfold noise; positivity
  · have sq := noise_sq (show 0 < 2*q by omega)
    have low : (800:ℝ) ≤ (↑(2*q:ℕ):ℝ) := by exact_mod_cast (show 800 ≤ 2*q by omega)
    have bound := mul_le_mul_of_nonneg_left low (sq_nonneg (noise (2*q)))
    nlinarith

theorem first_large (record : StrictRecord q) (large : 400 ≤ q) :
    31/40 < |proj false (frame (2*q) 1)| := by
  have h := projection_near record large false (show 1 ≤ 2*q by omega)
  norm_num [proj,R] at h
  rw [abs_lt] at h
  change _ < |(frame (2*q) 1).im|
  linarith [neg_le_abs (frame (2*q) 1).im]

theorem second_small (record : StrictRecord q) (large : 400 ≤ q) (j : Bool) :
    |proj j (frame (2*q) 6)| ≤ 31/40 := by
  have h := projection_near record large j (show 6 ≤ 2*q by omega)
  have b : |proj j (conj (R^6))| ≤ 151/200 := by
    cases j <;> norm_num [R,proj,pow_succ,Complex.mul_re,Complex.mul_im]
  linarith [abs_sub_abs_le_abs_sub (proj j (frame (2*q) 6)) (proj j (conj (R^6)))]

theorem all_large (record : StrictRecord q) (large : 400 ≤ q) :
    Geometric (2*q) 5 (amplitude q large) := by
  have pos : 0 < noise (2*q) := by
    have : 0 < q := by omega
    unfold noise; positivity
  apply geometry_by_axes (by unfold amplitude; dsimp; positivity) (by decide) (by omega)
  · refine ⟨false,?_⟩
    change 2*noise (2*q) < _ * (80*noise (2*q)/31)
    linarith [mul_lt_mul_of_pos_right (first_large record large) pos]
  · intro j
    change |proj j (frame (2*q) 6)| * (80*noise (2*q)/31) ≤ _
    linarith [mul_le_mul_of_nonneg_right (second_small record large j) pos.le]

theorem all_large_optimal (record : StrictRecord q) (large : 400 ≤ q) (p : ℕ) :
    Optimal (restriction (2*q) 5 (amplitude q large)) (2*q) p
      (if p ∣ 5 then 3 else 2) := lag_optimum (all_large record large) p

/-- A different four-word product restriction with the same amplitude.
Here the second varying input occurs six writes before the end. -/
theorem near_end (record : StrictRecord q) (large : 400 ≤ q) :
    Geometric (2*q) (2*q-7) (amplitude q large) := by
  have g := all_large record large
  apply geometry_by_axes g.positive (by omega) (by omega)
  · refine ⟨false,?_⟩
    change 2*noise (2*q) < _ * (80*noise (2*q)/31)
    have pos : 0 < noise (2*q) := by
      have : 0 < q := by omega
      unfold noise; positivity
    linarith [mul_lt_mul_of_pos_right (first_large record large) pos]
  · intro j
    have small : |proj j (frame (2*q) (2*q-7+1))| ≤ 31/40 := by
      rw [frame,show 2*q-(2*q-7+1) = 6 by omega]
      cases j <;> norm_num [R,proj,pow_succ,Complex.mul_re,Complex.mul_im]
    change _ * (80*noise (2*q)/31) ≤ _
    have pos : 0 ≤ noise (2*q) := by unfold noise; positivity
    linarith [mul_le_mul_of_nonneg_right small pos]

theorem near_end_optimal (record : StrictRecord q) (large : 400 ≤ q) (p : ℕ) :
    Optimal (restriction (2*q) (2*q-7) (amplitude q large)) (2*q) p
      (if p ∣ (2*q-7) then 3 else 2) :=
  lag_optimum (near_end record large) p

theorem two_slots {T p : ℕ} (below : p < T) (above : T < 2*p) : slots T p = 2 := by
  have le := slots_ceiling (show 0 < T by omega) (show 0 < p by omega)
  by_contra wrong
  by_cases small : slots T p ≤ 1
  · have := Nat.mul_le_mul_left p small
    omega
  · have := Nat.mul_le_mul_left p (show 3 ≤ slots T p by omega)
    omega

theorem isolated {T p : ℕ} (big : 16 < T) (lo : T < 2*p) :
    p ∣ T-7 ↔ p = T-7 := by
  constructor
  · rintro ⟨k,h⟩
    by_cases bound : 2 ≤ k
    · have := Nat.mul_le_mul_left p bound
      omega
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp at h <;> omega
  · intro h
    rw [h]

theorem high_period_pattern (record : StrictRecord q) (large : 400 ≤ q)
    (p : ℕ) (lo : 2*q < 2*p) (hi : p < 2*q) :
    slots (2*q) p = 2 ∧
    Optimal (restriction (2*q) (2*q-7) (amplitude q large)) (2*q) p
      (if p = 2*q-7 then 3 else 2) := by
  have opts := near_end_optimal record large p
  simp only [isolated (by omega) lo] at opts
  exact ⟨two_slots hi lo,opts⟩

def companion (q : ℕ) := if q%2 = 0 then q+7 else q+14

theorem same_gcd (large : 400 ≤ q) :
    Nat.gcd (2*q) (companion q) = Nat.gcd (2*q) (2*q-7) ∧
    Nat.gcd q (companion q) = Nat.gcd q (2*q-7) := by
  have odd1 : Nat.Coprime 2 (companion q) :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by unfold companion; split <;> omega))
  have odd2 : Nat.Coprime 2 (2*q-7) :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have first : Nat.gcd q (companion q) = Nat.gcd q 7 := by
    unfold companion
    split
    · exact Nat.gcd_self_add_right _ _
    · rw [Nat.gcd_self_add_right]
      have cop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      exact cop.gcd_mul_left_cancel_right 7
  have second : Nat.gcd (2*q) (2*q-7) = Nat.gcd q 7 := by
    calc
      _ = Nat.gcd (2*q-7) (2*q) := Nat.gcd_comm _ _
      _ = Nat.gcd (2*q-7) 7 := by
        rw [← Nat.gcd_sub_self_right (show 2*q-7 ≤ 2*q by omega),
          Nat.sub_sub_self (show 7 ≤ 2*q by omega)]
      _ = Nat.gcd (2*q) 7 := Nat.gcd_sub_self_left (by omega)
      _ = _ := Nat.Coprime.gcd_mul_left_cancel _ (by decide)
  have done := (odd1.gcd_mul_left_cancel q).trans (first.trans second.symm)
  exact ⟨done,(odd1.gcd_mul_left_cancel q).symm.trans (done.trans (odd2.gcd_mul_left_cancel q))⟩

/-- Even the two gcd values and the exact number of date-counter layers
together fail to determine the optimum of this four-word restriction. -/
theorem matched_pair (record : StrictRecord q) (large : 400 ≤ q) :
    companion q < 2*q-7 ∧
    Nat.gcd (2*q) (companion q) = Nat.gcd (2*q) (2*q-7) ∧
    Nat.gcd q (companion q) = Nat.gcd q (2*q-7) ∧
    slots (2*q) (companion q) = 2 ∧ slots (2*q) (2*q-7) = 2 ∧
    Optimal (restriction (2*q) (2*q-7) (amplitude q large)) (2*q) (companion q) 2 ∧
    Optimal (restriction (2*q) (2*q-7) (amplitude q large)) (2*q) (2*q-7) 3 := by
  have gt : 2*q < 2*companion q := by unfold companion; split <;> omega
  have lt : companion q < 2*q-7 := by unfold companion; split <;> omega
  obtain ⟨s1,w1⟩ := high_period_pattern record large (companion q) gt (by omega)
  obtain ⟨s2,w2⟩ := high_period_pattern record large (2*q-7) (by omega) (by omega)
  rw [ite_eq_right lt.ne] at w1
  rw [ite_eq_left rfl] at w2
  exact ⟨lt,(same_gcd large).1,(same_gcd large).2,s1,s2,w1,w2⟩

#print axioms pulse_axis
#print axioms geometry_by_axes
#print axioms at_six
#print axioms at_six_optimal
#print axioms record_small
#print axioms almost_return
#print axioms projection_near
#print axioms first_large
#print axioms second_small
#print axioms all_large
#print axioms all_large_optimal
#print axioms near_end
#print axioms near_end_optimal
#print axioms two_slots
#print axioms isolated
#print axioms high_period_pattern
#print axioms same_gcd
#print axioms matched_pair

end PhaseCost.Lag
