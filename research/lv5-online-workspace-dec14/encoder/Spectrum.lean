import Width

/-! Explicit arithmetic for the small-noise, three-coordinate result.
    All integer work here is done before division by the probability mass. -/
namespace Late
set_option maxHeartbeats 3000000

def etaNum (q : Nat) : Nat :=
  let t := q-32
  t^4 + 118*t^3 + 5220*t^2 + 102588*t + 755628

def etaDen (q : Nat) : Nat := 3*(q-2)^4

theorem eta_interval (q : Nat) (hq : 32 ≤ q) :
    0 < etaNum q ∧ etaNum q < etaDen q := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hh : etaNum (32+t) + (2*t^4 + 242*t^3 + 10980*t^2 + 221412*t + 1674372) =
      etaDen (32+t) := by
    unfold etaNum etaDen
    rw [show 32+t-2=30+t by omega,show 32+t-32=t by omega]
    grind
  exact ⟨by simp [etaNum],by omega⟩

/-- The first coordinate's share, multiplied by three, agrees with
    the sum of shares. The common denominator is 8 q^3 (q-1).
    The asymmetric post-merge table is balanced in expectation. -/
theorem equal_share (q : Nat) (hq : 32 ≤ q) :
    3*(3*q^3 + 7*(q-2)^3) + 4*etaNum q = (3*q^3 + (q-2)^3)*(q-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  unfold etaNum
  rw [show 32+t-2=30+t by omega,show 32+t-1=31+t by omega,
      show 32+t-32=t by omega]
  grind

theorem eta_normalized (q : Nat) (hq : 32 ≤ q) :
    3 * ((3*q^3 + 7*(q-2)^3)*etaDen q + 4*(q-2)^4*etaNum q) =
    (3*q^3 + (q-2)^3)*(q-1)*etaDen q := by
  have ht := equal_share q hq
  rw [← ht]; unfold etaDen; grind

theorem status_count (q : Nat) (hq : 2 ≤ q) :
    q + 2*(q-2) + (q-2)^2 = q*(q-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2+t-2=t by omega, show 2+t-1=1+t by omega]; grind

theorem risk_identity (q : Nat) (hq : 2 ≤ q) :
    6*q^2 + (3*q^3 + (q-2)^3) + 8 = 4*(q^3 + 3*q) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2+t-2=t by omega]; grind

theorem coarse_three (q : Nat) (hq : 32 ≤ q) :
    6*(q^2+2) < 8*q*(q-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 32+t-1=31+t by omega]; grind

theorem two_status_fit (q : Nat) (hq : 32 ≤ q) :
    2*(5*q^2) ≤ q^3 ∧ 2*(5*4*q) ≤ q^3 ∧ 2*(4*4*4) ≤ q^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  constructor
  · grind
  · constructor <;> grind

theorem omitted_gap (q : Nat) (hq : 32 ≤ q) :
    48 * q^2 ≤ 64 * (q-2)^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 32+t-2=30+t by omega]; grind

theorem triple_interior (q d : Nat) (hd : 16*d=q) :
    2*q^3 ≤ 3*(q-2*d)^3 := by
  subst q
  rw [show 16*d-2*d=14*d by omega]; grind

theorem gap_width (q d k cost : Nat) (hd : 16*d=q)
    (hk : 4*k ≤ q^3)
    (h : d*(q-2*d)^3 ≤ 2*cost + d*(2*k)) :
    q^4 ≤ 192*cost := by
  have hc := Nat.mul_le_mul_left d (triple_interior q d hd)
  have hh := Nat.mul_le_mul_left d hk
  have hs : q^4 = 16*d*q^3 := by rw [hd]; grind
  grind

theorem exact_cut {q d K : Nat} (xs : List XYZ) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, inner q d x) (ts : List XYZ) (ht : ∀ t, tests q t → t ∈ ts)
    (e : Bool) (enc : XYZ → Fin K) (dec : Fin K → XYZ → V)
    (hd : 16*d=q) (hnx : xs.length=(q-2*d)^3) (hk : 4*K ≤ q^3) :
    q^4 ≤ 192 * total xs (excess (alternate e) enc dec ts) := by
  apply gap_width q d K _ hd hk
  rw [← hnx]
  exact parity_cut xs hn hi ts ht e enc dec

theorem exact_bits (b l : Nat) (hb : 5 ≤ b)
    (hc : 4*2^l > (2^b)^3) : 3*b-1 ≤ l := by
  have hpow : 2^(b*3) < 2^(l+2) := by
    rw [Nat.pow_mul,Nat.pow_add,Nat.mul_comm]
    exact hc
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

theorem capacity (b : Nat) (hb : 5 ≤ b) :
    2*2^(3*b-1) = (2^b)^3 := by
  rw [← Nat.pow_mul,Nat.mul_comm 2 (2^(3*b-1)),← Nat.pow_succ]
  congr 1; omega

end Late
