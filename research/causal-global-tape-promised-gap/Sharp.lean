import Risk
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SharedTape
set_option maxRecDepth 16384
noncomputable section

def score (n d : ℕ) : ℝ := ((n:ℝ)/(n+d))^n * ((d:ℝ)/(n+d))^d

variable {n d m t : ℕ} {x r : ℝ}

theorem max_product (hn : 0<n) (hd : 0<d) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^n * (1-x)^d ≤ score n d := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  let a := (n:ℝ)/(n+d)
  let b := (d:ℝ)/(n+d)
  have pa : 0<a := by unfold a; positivity
  have pb : 0<b := by unfold b; positivity
  have ab : a+b=1 := by unfold a b; field_simp
  have nn : 0 ≤ x/a := div_nonneg hx pa.le
  have dd : 0 ≤ (1-x)/b := div_nonneg (by linarith) pb.le
  have q := Real.geom_mean_le_arith_mean2_weighted pa.le pb.le nn dd ab
  rw [mul_div_cancel₀ _ pa.ne',mul_div_cancel₀ _ pb.ne',add_sub_cancel] at q
  have y := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg nn a) (Real.rpow_nonneg dd b)) q (n+d)
  have ea : a * ↑(n+d) = (n:ℝ) := by unfold a; push_cast; field_simp
  have eb : b * ↑(n+d) = (d:ℝ) := by unfold b; push_cast; field_simp
  rw [one_pow,mul_pow,←Real.rpow_mul_natCast nn,←Real.rpow_mul_natCast dd,ea,eb,
    Real.rpow_natCast,Real.rpow_natCast,div_pow x a n,div_pow (1-x) b d,div_mul_div_comm] at y
  exact (div_le_one (mul_pos (pow_pos pa n) (pow_pos pb d))).mp y

theorem rewrite_score (r : ℝ) (n d : ℕ) :
    (r^n-r^(n+d))^d = (r^d)^n * (1-r^d)^d := by
  rw [pow_add,←mul_one (r^n),mul_one (r^n)]
  have e : r^n-r^n*r^d=r^n*(1-r^d) := by ring
  rw [e,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n d]

theorem max_score (hn : 0<n) (hd : 0<d) (hr : 0≤r) (hr' : r≤1) :
    (r^n-r^(n+d))^d ≤ score n d := by
  rw [rewrite_score]
  exact max_product hn hd (pow_nonneg hr _) (pow_le_one₀ hr hr')

theorem score_witness (hn : 0<n) (hd : 0<d) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ (r^n-r^(n+d))^d = score n d := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  let y := (n:ℝ)/(n+d)
  have py : 0≤y := by unfold y; positivity
  have uy : y≤1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨y^((d:ℝ)⁻¹),Real.rpow_nonneg py _,Real.rpow_le_one py uy (by positivity),?_⟩
  rw [rewrite_score,Real.rpow_inv_natCast_pow py hd.ne']
  have e : 1-y = (d:ℝ)/(n+d) := by unfold y; field_simp; ring
  rw [e]; rfl

theorem integer_low (hn : 0<n) (hd : 0<d) :
    score n d < (99/100:ℝ)^d ↔ n^n*d^d*100^d < 99^d*(n+d)^(n+d) := by
  unfold score
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,←pow_add,div_lt_div_iff₀ (by positivity)
    (by positivity)]
  exact_mod_cast Iff.rfl

theorem integer_high (hn : 0<n) (hd : 0<d) :
    (99/100:ℝ)^d < score n d ↔ 99^d*(n+d)^(n+d) < n^n*d^d*100^d := by
  unfold score
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,←pow_add,div_lt_div_iff₀ (by positivity)
    (by positivity)]
  exact_mod_cast Iff.rfl

theorem under {k : ℕ} (hd : 0<d) (kd : 1+d=k)
    (edge : 1^1*d^d*100^d < 99^d*(1+d)^(1+d))
    (hr : 0≤r) (hr' : r≤1) : r-r^k < 99/100 := by
  subst k
  have lo := max_score (n:=1) (by decide) hd hr hr'
  rw [pow_one] at lo
  have cut := (integer_low (n:=1) (by decide) hd).mpr edge
  have nr : 0 ≤ r-r^(1+d) := by
    have e := pow_le_pow_of_le_one hr hr' (show 1≤1+d by omega)
    rw [pow_one] at e
    exact sub_nonneg.mpr e
  exact (pow_lt_pow_iff_left₀ nr (by norm_num : (0:ℝ)≤99/100) hd.ne').mp
    (lt_of_le_of_lt lo cut)

theorem over {k : ℕ} (hd : 0<d) (kd : 1+d=k)
    (edge : 99^d*(1+d)^(1+d) < 1^1*d^d*100^d) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ 99/100 < r-r^k := by
  subst k
  obtain ⟨z,nz,uz,e⟩ := score_witness (n:=1) (by decide) hd
  rw [pow_one] at e
  have cut := (integer_high (n:=1) (by decide) hd).mpr edge
  have nr : 0 ≤ z-z^(1+d) := by
    have h := pow_le_pow_of_le_one nz uz (show 1≤1+d by omega)
    rw [pow_one] at h
    exact sub_nonneg.mpr h
  exact ⟨z,nz,uz,(pow_lt_pow_iff_left₀ (by norm_num : (0:ℝ)≤99/100) nr hd.ne').mp
    (lt_of_lt_of_eq cut e.symm)⟩

theorem below (hr : 0≤r) (hr' : r≤1) : r-r^760 < 99/100 :=
  under (d:=759) (by decide) (by decide) (by decide +kernel) hr hr'

theorem above : ∃ r : ℝ, 0≤r ∧ r≤1 ∧ 99/100 < r-r^761 :=
  over (d:=760) (by decide) (by decide) (by decide +kernel)

theorem no99 {D : Type} [Fintype D] (μ : Law D) (view : D → Row) (s : Bool)
    (o : Bool → Bool) (nm : n≤m) (mt : m<t) (low : m≤760*n) :
    prob μ view s o t n m < 99/100 := by
  obtain ⟨hr,hr'⟩ := bounds μ view
  have h := pow_le_pow_of_le_one hr hr' low
  rw [Nat.mul_comm 760 n,pow_mul] at h
  exact lt_of_le_of_lt ((upper μ view s o nm mt).trans (sub_le_sub_left h (rate μ view ^ n)))
    (below (r:=rate μ view ^ n) (pow_nonneg hr n) (pow_le_one₀ hr hr'))

theorem yes99 (hn : 0<n) (mt : m<t) (high : 761*n≤m) :
    ∃ (r : ℝ) (hr : 0≤r) (hr' : r≤1),
      99/100 < prob (coin r hr hr') action true id t n m := by
  obtain ⟨z,hz,hz',good⟩ := above
  let r := z ^ (n:ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg hz _
  have hr' : r≤1 := Real.rpow_le_one hz hz' (by positivity)
  refine ⟨r,hr,hr',?_⟩
  rw [bernoulli hr hr' (by omega) mt]
  have e : r^n=z := Real.rpow_inv_natCast_pow hz hn.ne'
  have h := pow_le_pow_of_le_one hr hr' high
  rw [Nat.mul_comm 761 n,pow_mul,e] at h
  rw [e]
  exact lt_of_lt_of_le good (sub_le_sub_left h z)

#print axioms max_product
#print axioms rewrite_score
#print axioms max_score
#print axioms score_witness
#print axioms integer_low
#print axioms integer_high
#print axioms under
#print axioms over
#print axioms below
#print axioms above
#print axioms no99
#print axioms yes99
end
end SharedTape
