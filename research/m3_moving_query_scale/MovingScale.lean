import Std

/-!
Moving-query arithmetic, written with common positive denominators cleared.
This file verifies exact readout identities and the extra scale losses in the
lower-bound arithmetic, not the Gaussian/continuous/graph composite theorem.
-/
namespace M3MovingScale

def u (q t l p w : Int) : Int := (q-t)*l+t*p+q*w
def v (q d p w : Int) : Int := q*w+d*p
def z (q t p w : Int) : Int := q*w+t*p

/-- At action d/q the nominal observation depends only on w and p-l. -/
theorem moving_middle_observation (q d t l p w : Int) :
    q*v q d p w-d*u q t l p w =
      q*(q-d)*w+d*(q-t)*(p-l) := by
  unfold u v
  calc
    q * (q*w+d*p) - d*((q-t)*l+t*p+q*w)
        = q*q*w+q*d*p-(d*(q-t)*l+d*t*p+d*q*w) := by
          simp only [Int.mul_add, ← Int.mul_assoc]
    _ = q*(q-d)*w+d*(q-t)*(p-l) := by
      simp only [Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
      rw [Int.mul_comm q d]
      omega

/-- At query t/q the projected target uses exactly those two recovered digits. -/
theorem moving_middle_target (q t l p w : Int) :
    q*z q t p w-t*u q t l p w =
      (q-t)*(q*w+t*(p-l)) := by
  unfold z u
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, ← Int.mul_assoc]
  rw [Int.mul_comm q t]
  omega

/-- The far target and the far observation differ by the bounded nuisance. -/
theorem moving_far_projection (q d t l p w : Int) :
    z q t p w-u q t l p w = -(q-t)*l ∧
      v q d p w-u q t l p w = -(q-t)*l+(d-t)*p := by
  unfold u v z
  simp only [Int.neg_mul, Int.sub_mul]
  omega

/-- A single d controls both the moving temporal digit and row guard. -/
theorem scaled_guard_gap {q t d K p : Nat}
    (ht : 2*t ≤ d) (hd : 100*(K*d) ≤ q) (hp : p ≤ K) :
    2*(d-t) ≥ d ∧ 200*(p*t) ≤ q := by
  constructor
  · omega
  · calc
      200*(p*t) = 100*(p*(2*t)) := by
        change (100*2)*(p*t) = 100*(p*(2*t))
        ac_rfl
      _ ≤ 100*(p*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
      _ ≤ 100*(K*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
      _ ≤ q := hd

/-- The same scaling controls the omitted far digit. -/
theorem scaled_far_nuisance {q t d K p : Nat}
    (hd : 100*(K*d) ≤ q) (hp : p ≤ K) :
    100*((d-t)*p) ≤ q := by
  calc
    100*((d-t)*p) ≤ 100*(d*p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ ≤ 100*(d*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ = 100*(K*d) := by rw [Nat.mul_comm d K]
    _ ≤ q := hd

/-- At the middle query, the across-row spacing is at least half the
unit scaled spacing, even allowing the two extreme within-row offsets. -/
theorem scaled_cross_row_gap {q t d K : Nat}
    (ht : t ≤ q) (hK : 1 ≤ K) (hd : 100*(K*d) ≤ q) :
    q*q ≤ 2*((q-d)*q-2*(K*d)*(q-t)) := by
  have hKd : d ≤ K*d := by
    simpa using Nat.mul_le_mul_right d hK
  have hq : K*d ≤ q := by omega
  have hdq : d ≤ q := Nat.le_trans hKd hq
  have hA : d*q ≤ (K*d)*q := Nat.mul_le_mul_right q hKd
  have hB : 2*(K*d)*(q-t) ≤ 2*((K*d)*q) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hC : 100*((K*d)*q) ≤ q*q := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right q hd
  have hD : (q-d)*q+d*q=q*q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hdq]
  omega

/-- After clearing denominators, s/t + q/d is at most 2Lq/d. -/
theorem rectangle_extra_scale {q s t d L : Nat}
    (hs : s ≤ t*L) (hd : d ≤ q) (hL : 1 ≤ L) :
    s*d+t*q ≤ 2*(t*q*L) := by
  have hsd : s*d ≤ t*q*L := by
    calc
      s*d ≤ (t*L)*d := Nat.mul_le_mul_right _ hs
      _ ≤ (t*L)*q := Nat.mul_le_mul_left _ hd
      _ = t*q*L := by ac_rfl
  have htq : t*q ≤ t*q*L := by
    simpa using Nat.mul_le_mul_left (t*q) hL
  omega

/-- If endpoints have w separation and c+1 common neighbors, rectangle
area gives cw ≤ R. The extra +1 in the wedge charge is b. -/
theorem wedge_pair_charge {c w b R : Nat} (h : c*w ≤ R) :
    (c+1)*min b w ≤ R+b := by
  rw [Nat.add_mul, Nat.one_mul]
  have hc := Nat.mul_le_mul_left c (Nat.min_le_right b w)
  have hb := Nat.min_le_left b w
  omega

/-- Cubic loss once the loss in density times the old density squared
is bounded; nonnegative integer version, denominators may be cleared. -/
theorem cubic_loss_for_drop {a b H : Nat}
    (hab : b ≤ a) (hH : (a-b)*a*a ≤ H) :
    a*a*a ≤ b*b*b+3*H := by
  have ha : (a-b)+b = a := Nat.sub_add_cancel hab
  have h₁ : (a-b)*a*b ≤ H :=
    Nat.le_trans (Nat.mul_le_mul_left ((a-b)*a) hab) hH
  have h₂ : (a-b)*b*b ≤ H :=
    Nat.le_trans (Nat.mul_le_mul_right b (Nat.mul_le_mul_left (a-b) hab)) h₁
  have hsplit : a*a*a = (a-b)*a*a+(a-b)*a*b+(a-b)*b*b+b*b*b := by
    calc
      a*a*a = a*a*((a-b)+b) := by rw [ha]
      _ = a*a*(a-b)+a*a*b := Nat.mul_add .. 
      _ = a*a*(a-b)+(a*((a-b)+b))*b := by rw [ha]
      _ = a*a*(a-b)+(a*(a-b))*b+(a*b)*b := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
      _ = a*a*(a-b)+(a*(a-b))*b+(((a-b)+b)*b)*b := by rw [ha]
      _ = a*a*(a-b)+(a*(a-b))*b+((a-b)*b)*b+(b*b)*b := by
        simp only [Nat.add_mul]
        ac_rfl
      _ = (a-b)*a*a+(a-b)*a*b+(a-b)*b*b+b*b*b := by ac_rfl
  omega

theorem telescope_cubic_loss (D : Nat → Nat) (H k : Nat)
    (h : ∀ j < k, D j ≤ D (j+1)+3*H) :
    D 0 ≤ D k+k*(3*H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' := ih (fun j hj => h j (by omega))
    have h'' := h k (by omega)
    rw [Nat.succ_mul]
    omega

#print axioms moving_middle_observation
#print axioms moving_middle_target
#print axioms moving_far_projection
#print axioms scaled_guard_gap
#print axioms scaled_far_nuisance
#print axioms scaled_cross_row_gap
#print axioms rectangle_extra_scale
#print axioms wedge_pair_charge
#print axioms cubic_loss_for_drop
#print axioms telescope_cubic_loss
end M3MovingScale
