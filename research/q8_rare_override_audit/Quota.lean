import Design

namespace Q8RareAudit
noncomputable section

theorem binary_finite_variance_bound (m k : ℕ) (km : k≤m) :
    k*(m-k)≤(m*m)/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : (0:ℕ)<4)).2
  have h : (k:ℝ)≤m := by exact_mod_cast km
  have K : 4*(k:ℝ)*((m:ℝ)-k)≤(m:ℝ)*(m:ℝ) := by nlinarith [sq_nonneg ((m:ℝ)-2*k)]
  have E : ((k*(m-k)*4:ℕ):ℝ)≤((m*m:ℕ):ℝ) := by
    push_cast [Nat.cast_sub km]
    linarith
  exact_mod_cast E

theorem binary_balanced_attainment (m : ℕ) : (m/2)*(m-m/2)=(m*m)/4 := by
  let k := m/2
  change k*(m-k)=(m*m)/4
  have kM : k≤m := by dsimp [k]; omega
  refine le_antisymm (binary_finite_variance_bound m k kM) ?_
  have cases : m=2*k ∨ m=2*k+1 := by dsimp [k]; omega
  have H : m*m < (k*(m-k)+1)*4 := by
    rcases cases with e|e
    · rw [show m-k=k by omega,e]
      nlinarith
    · rw [show m-k=k+1 by omega,e]
      nlinarith
  have h := (Nat.div_lt_iff_lt_mul (by decide : (0:ℕ)<4)).2 H
  omega

def quotaVariance (m b SA SB Sdel : ℝ) : ℝ := SA/(m-b)+SB/b-Sdel/m

theorem neyman_moment_algebra (m b SA SB SC : ℝ) (hb : 0<b) (hM : b<m) :
    (b*(m-b)/m)*(SA/(m-b)^2+SB/b^2+2*SC/((m-b)*b))
      = quotaVariance m b SA SB (SA+SB-2*SC) := by
  unfold quotaVariance
  have hm : m≠0 := by linarith
  have a : m-b≠0 := by linarith
  field_simp [hb.ne',hm,a]
  ring

theorem fixed_quota_variance_ceiling (m b SA SB Sdel C : ℝ)
    (hb : 0<b) (hM : b<m) (hA : SA≤C) (hB : SB≤C) (hd : 0≤Sdel) :
    quotaVariance m b SA SB Sdel ≤ C*(1/(m-b)+1/b) := by
  have e := div_le_div_of_nonneg_right hA (show 0≤m-b by linarith)
  have f := div_le_div_of_nonneg_right hB hb.le
  have d : 0≤Sdel/m := div_nonneg hd (by linarith)
  unfold quotaVariance
  ring_nf at *
  linarith

theorem fixed_quota_tied_attainment (m b C : ℝ) :
    quotaVariance m b C C 0 = C*(1/(m-b)+1/b) := by
  unfold quotaVariance
  ring

theorem quota_binary_bound (m b k l : ℕ) (hm : 1<m) (hB : 0<b ∧ b<m)
    (hk : k≤m) (hl : l≤m) (sDelta : ℝ) (hd : 0≤sDelta) :
    quotaVariance m b
      ((k*(m-k):ℕ)/((m:ℝ)*(m-1))) ((l*(m-l):ℕ)/((m:ℝ)*(m-1))) sDelta
      ≤ ((m*m/4:ℕ)/((m:ℝ)*(m-1)))*(1/((m:ℝ)-b)+1/(b:ℝ)) := by
  have MM : (1:ℝ)<m := by exact_mod_cast hm
  have hM : (0:ℝ)≤m := by positivity
  have d : 0≤(m:ℝ)*(m-1) := mul_nonneg hM (by linarith)
  exact fixed_quota_variance_ceiling _ _ _ _ _ _
    (by exact_mod_cast hB.1) (by exact_mod_cast hB.2)
    (div_le_div_of_nonneg_right (by exact_mod_cast binary_finite_variance_bound m k hk) d)
    (div_le_div_of_nonneg_right (by exact_mod_cast binary_finite_variance_bound m l hl) d)
    hd

theorem fixed_quota_and_independent_ratio (m b C : ℝ) (hb : 0<b) (hM : b<m) :
    C*(1/(m-b)+1/b) =
      4*C * (1/(4*m*(b/m)*(1-b/m))) := by
  have hm : m≠0 := by linarith
  have a : m-b≠0 := by linarith
  have w : 1-b/m≠0 := by
    intro x
    have h : b/m=1 := by linarith
    have H := (div_eq_iff hm).mp h
    linarith
  field_simp [hb.ne',hm,a,w]
  ring

#print axioms binary_finite_variance_bound
#print axioms binary_balanced_attainment
#print axioms neyman_moment_algebra
#print axioms fixed_quota_variance_ceiling
#print axioms fixed_quota_tied_attainment
#print axioms quota_binary_bound
#print axioms fixed_quota_and_independent_ratio
end
end Q8RareAudit
