import Std
set_option autoImplicit false

namespace ProbeBeforeWrite

def gain (r p : Int) : Int := 2*r*p-p*p

theorem larger_residual_keeps_gain (a b p : Int) (h : a ≤ b) (hp : 0 ≤ p) :
    gain a p ≤ gain b p := by
  have hz := Int.mul_nonneg (a := 2*(b-a)) (b := p) (by omega) hp
  unfold gain at *
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm,
      Int.mul_comm] at *
  omega

theorem gain_interval_factor (p lo hi : Int) :
    (lo+hi)*p-p*p-lo*hi = (p-lo)*(hi-p) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm]
  omega

theorem cross_mode_norm_identity (v1 v2 v3 : Int) :
    (v2-v3)*(v2-v3)+2*v1*v1+(v2+v3)*(v2+v3) =
      2*(v1*v1+v2*v2+v3*v3) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  rw [← Int.mul_assoc v2 v2 2, Int.mul_comm (v2*v2) 2,
      ← Int.mul_assoc v3 v3 2, Int.mul_comm (v3*v3) 2]
  omega

def tube (y a r : Int) : Prop := a-r ≤ y ∧ y ≤ a+r

theorem three_reports_overlap_iff (a b c r : Int) (h1 : a ≤ b) (h2 : b ≤ c) :
    (∃ y, tube y a r ∧ tube y b r ∧ tube y c r) ↔ c-a ≤ 2*r := by
  unfold tube
  constructor
  · intro hw
    rcases hw with ⟨y,ha,hb,hc⟩
    omega
  · intro hd
    exact ⟨c-r, by omega, by omega, by omega⟩

theorem two_reports_overlap_iff (a b r : Int) (h : a ≤ b) :
    (∃ y, tube y a r ∧ tube y b r) ↔ b-a ≤ 2*r := by
  unfold tube
  constructor
  · intro hw
    rcases hw with ⟨y,h1,h2⟩
    omega
  · intro hd
    exact ⟨b-r, by omega, by omega⟩

theorem nearest_gap_half_span (a b c : Int) :
    2*(b-a) ≤ c-a ∨ 2*(c-b) ≤ c-a := by omega

def residual (a b : Int) (world edge : Nat) : Int :=
  if edge = world then a else b

theorem same_sum_all_worlds (a b : Int) :
    (∀ w : Fin 3, residual a b w 0 + residual a b w 1 +
      residual a b w 2 = a+2*b) := by
  intro w
  have h : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
  rcases h with h|h|h <;> simp [residual,h] <;> omega

theorem crossed_centers (a b : Int) :
    residual a b 0 0 - residual a b 0 1 = a-b ∧
    residual a b 1 0 - residual a b 1 1 = b-a ∧
    residual a b 2 0 - residual a b 2 1 = 0 := by
  simp [residual]

-- p and r in eighths of τ; gain and cap in (τ/8)².
theorem exact_rational_fixture :
    gain 8 4 = 48 ∧ gain 13 2 = 48 ∧ gain 13 4 ≥ 48 ∧
    (4:Nat)^2+2^2+2^2 = 24 ∧ 4^2+4^2+2^2 = (36:Nat) ∧
    4^2+4^2+4^2 = (48:Nat) := by decide

theorem rational_probe_certificates :
    (2:Nat)*3^2 < 5^2 ∧ 2*3 > (5:Nat) ∧ 8*3^2 > (5:Nat)^2 := by decide

#print axioms larger_residual_keeps_gain
#print axioms gain_interval_factor
#print axioms cross_mode_norm_identity
#print axioms three_reports_overlap_iff
#print axioms two_reports_overlap_iff
#print axioms nearest_gap_half_span
#print axioms same_sum_all_worlds
#print axioms crossed_centers
#print axioms exact_rational_fixture
#print axioms rational_probe_certificates

end ProbeBeforeWrite
