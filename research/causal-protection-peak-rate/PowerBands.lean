import FixedRates
import Mathlib.Data.Nat.Log
namespace Reveal
variable {A T m r c q : ℕ}

def Band (A T m : ℕ) := A^m≤T ∧ T<A^(m+1)

def roundRate (T m : ℕ) := (T+m-1)/m

theorem log_band (wide : 2≤A) (pos : 0<T) : Band A T (Nat.log A T) :=
  ⟨Nat.pow_log_le_self A pos.ne',Nat.lt_pow_succ_log_self wide T⟩

theorem round_iff (pos : 0<m) : roundRate T m≤c ↔ T≤c*m := by
  rw [roundRate,Nat.div_le_iff_le_mul pos]
  omega

theorem round_tight (T : ℕ) (pos : 0<m) : roundRate T m*m<T+m := by
  rw [Nat.mul_comm]
  have a := Nat.mul_div_le (T+m-1) m
  unfold roundRate
  omega

theorem power_ratio (wide : 2≤A) (h : 0<r) (le : r≤m) :
    m*A^r≤r*A^m := by
  induction m,le using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have g : i+1≤A*i := by
      have e := Nat.mul_le_mul_right i wide
      omega
    calc
      (i+1)*A^r ≤ (A*i)*A^r := Nat.mul_le_mul_right _ g
      _ = A*(i*A^r) := by ring
      _ ≤ A*(r*A^i) := Nat.mul_le_mul_left _ ih
      _ = r*A^(i+1) := by ring

theorem band_slots (wide : 2≤A) (lo : 2≤m) : m+2≤A^m := by
  apply le_trans _ (Nat.pow_le_pow_left wide m)
  induction m,lo using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ];omega

theorem power_square (wide : 2≤A) (lo : 4≤m) : m*m≤A^m := by
  apply le_trans _ (Nat.pow_le_pow_left wide m)
  induction m,lo using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [pow_succ]
    nlinarith

theorem band_cover (wide : 2≤A) (pos : 0<m) (lower : A^m≤T)
    (cap : T≤c*m) (hr : 0<r) : T≤c*r ∨ A^r≤c*r+1 := by
  rcases le_total m r with le|le
  · exact Or.inl (cap.trans (Nat.mul_le_mul_left c le))
  right
  have h := (power_ratio wide hr le).trans (Nat.mul_le_mul_left r (lower.trans cap))
  rw [show r*(c*m)=m*(c*r) by ring] at h
  exact (Nat.le_of_mul_le_mul_left h pos).trans (Nat.le_succ _)

variable {O : Type} [Fintype O]

theorem upper_band (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (pos : 0<m) (lower : Fintype.card O^m≤T) :
    softRate F wide T≤roundRate T m := by
  apply least_soft
  apply rate_upper wide
  intro r g _
  exact band_cover wide pos lower ((round_iff pos).mp le_rfl) g

theorem lower_band (wide : 2≤Fintype.card O) (lo : 2≤m)
    (band : Band (Fintype.card O) T m) :
    T-2≤hardRate wide T*(m+2) := by
  apply rate_lower wide (hard_attains wide T) (by omega) ((band_slots wide lo).trans band.1)
  rw [show m+2-1=m+1 by omega]
  exact (Nat.sub_le _ _).trans band.2.le

theorem both_bands (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (wide : 2≤Fintype.card O) (lo : 2≤m)
    (band : Band (Fintype.card O) T m) :
    (T-2≤hardRate wide T*(m+2)) ∧ hardRate wide T≤softRate F wide T ∧
    softRate F wide T≤roundRate T m :=
  ⟨lower_band wide lo band,rate_order F wide T,upper_band F wide (by omega) band.1⟩

#print axioms log_band
#print axioms round_iff
#print axioms round_tight
#print axioms power_ratio
#print axioms band_slots
#print axioms power_square
#print axioms band_cover
#print axioms upper_band
#print axioms lower_band
#print axioms both_bands
end Reveal
