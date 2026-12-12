import Threshold
import Mathlib.Analysis.MeanInequalities

namespace Separation
noncomputable section
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000
variable {a b L n : ℕ} {q : ℝ}

/-- Exact AM-GM envelope for any two block lengths, before any rounding. -/
theorem weighted_bound (ha : 0<a) (hb : 0<b) {x : ℝ} (lo : 0≤x) (hi : x≤1) :
    (1-x)^a*x^b ≤ (a/(↑a+↑b):ℝ)^a * (b/(↑a+↑b):ℝ)^b := by
  let A : ℝ := a/(↑a+↑b)
  let B : ℝ := b/(↑a+↑b)
  have ap : 0<A := by unfold A;positivity
  have bp : 0<B := by unfold B;positivity
  have den : 0<(a:ℝ)+b := by positivity
  have h : A+B=1 := by unfold A B;rw [←add_div,div_self den.ne']
  have ax : 0≤(1-x)/A := div_nonneg (sub_nonneg.mpr hi) ap.le
  have bx : 0≤x/B := div_nonneg lo bp.le
  have g := Real.geom_mean_le_arith_mean2_weighted ap.le bp.le ax bx h
  rw [mul_div_cancel₀ _ ap.ne',mul_div_cancel₀ _ bp.ne',sub_add_cancel] at g
  have u := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg ax _) (Real.rpow_nonneg bx _)) g (a+b)
  have r : A*((a+b:ℕ):ℝ)=(a:ℝ) := by rw [Nat.cast_add]; exact div_mul_cancel₀ _ den.ne'
  have s : B*((a+b:ℕ):ℝ)=(b:ℝ) := by rw [Nat.cast_add]; exact div_mul_cancel₀ _ den.ne'
  rw [mul_pow,←Real.rpow_mul_natCast ax,←Real.rpow_mul_natCast bx,r,s,Real.rpow_natCast,
    Real.rpow_natCast,one_pow,div_pow _ A,div_pow _ B,←mul_div_mul_comm,div_le_iff₀ (by positivity),one_mul] at u
  exact u

theorem sharp_integer :
    (100*11392:ℕ)^11392*15^15 < 99^11392*(11392+15)^(11392+15) := by decide +kernel

theorem algebra_upper (ha : 0<a) (hb : 0<b)
    (bad : (100*a)^a*b^b < 99^a*(a+b)^(a+b)) :
    (a/(↑a+↑b):ℝ)^a * (b/(↑a+↑b):ℝ)^b < (99/100:ℝ)^a := by
  have z := (Nat.cast_lt (α:=ℝ)).mpr bad
  push_cast at z
  rw [div_pow,div_pow,←mul_div_mul_comm,←pow_add,div_pow,
      div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow,mul_assoc,mul_comm (100^a)] at z
  exact z

theorem algebra_ratio (ha : 0<a) (hb : 0<b)
    (bad : (100*a)^a*b^b < 99^a*(a+b)^(a+b)) (lo : 0≤q) (hi : q≤1)
    (good : 99/100 ≤ (1-q^L)*q^n) : a*n < b*L := by
  by_contra! le
  obtain ⟨x,x0,x1,ex⟩ := select (n:=b) (x:=q^n) (pow_nonneg lo _) (pow_le_one₀ lo hi) hb
  have ge : x^a ≤ q^L := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hb.ne').mp
    rw [←pow_mul,Nat.mul_comm a,pow_mul,ex,←pow_mul,←pow_mul,
      Nat.mul_comm n,Nat.mul_comm L]
    exact pow_le_pow_of_le_one lo hi le
  have more := good.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ge 1) (pow_nonneg lo n))
  rw [←ex] at more
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) more a
  rw [mul_pow,←pow_mul,Nat.mul_comm b,pow_mul] at p
  have w := weighted_bound (a:=a) (b:=b) ha hb
    (pow_nonneg x0 a) (pow_le_one₀ x0 x1)
  exact (not_le_of_gt (algebra_upper ha hb bad)) (p.trans w)

theorem necessary_ratio (lo : 0≤q) (hi : q≤1)
    (good : 99/100 ≤ (1-q^L)*q^n) : 11392*n < 15*L :=
  algebra_ratio (a:=11392) (b:=15) (by decide) (by decide) sharp_integer lo hi good

def checkWitness (a b : ℕ) : Prop :=
  99*1719^(a+b) + 100*1718^(a+b) < (100:ℕ)*1719^a*1718^b

def above (a b : ℕ) : Prop :=
  99/100 < (1-(1-1/1719:ℝ)^a)*(1-1/1719:ℝ)^b

theorem witness_integer : checkWitness 11393 15 := by unfold checkWitness; decide +kernel

theorem score (ok : checkWitness a b) : above a b := by
  unfold checkWitness at ok
  unfold above
  have u := (Nat.cast_lt (α:=ℝ)).mpr ok
  push_cast at u
  rw [show (1-1/1719:ℝ)=1718/1719 by norm_num,sub_mul,one_mul,←pow_add,div_pow,div_pow]
  have ep : (0:ℝ)<1719^(a+b) := by positivity
  have w : (1718:ℝ)^b/1719^b=1719^a*1718^b/1719^(a+b) := by
    rw [pow_add,mul_div_mul_left _ _ (by positivity)]
  rw [w,←sub_div,div_lt_div_iff₀ (by norm_num) ep]
  rw [mul_comm _ 100,mul_sub,←mul_assoc]
  exact (lt_sub_iff_add_lt).mpr u

attribute [local irreducible] above checkWitness
theorem witness_99 : above 11393 15 := score (a:=11393) (b:=15) witness_integer

#print axioms weighted_bound
#print axioms sharp_integer
#print axioms algebra_upper
#print axioms algebra_ratio
#print axioms necessary_ratio
#print axioms witness_integer
#print axioms score
#print axioms witness_99
end
end Separation
