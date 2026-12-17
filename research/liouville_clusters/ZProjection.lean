import SmallBase
import LiouvilleTail
import YParameters
import TranslationCover

namespace LiouvilleProjection
noncomputable section
open SmallBase Finset

def shifted (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => a n

def projected (q p e : ℤ) (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  q*a i-p*b i-q*(e*shifted b i)

theorem value_scale (β : ℝ) (n : ℕ) (q : ℤ) (a : ℕ → ℤ) :
    value β n (fun i => q*a i)=(q:ℝ)*value β n a := by
  simp only [value,Int.cast_mul,mul_assoc,mul_sum]

theorem value_shift (β : ℝ) (n : ℕ) (a : ℕ → ℤ) :
    value β (n+1) (shifted a)=β*value β n a := by
  rw [value_succ]
  simp [shifted]

theorem value_pad (β : ℝ) (n : ℕ) (a : ℕ → ℤ) (ha : a n=0) :
    value β (n+1) a=value β n a := by simp [value,sum_range_succ,ha]

/-- True-query multiplication, including the rational and irrational pieces. -/
theorem projected_identity (β : ℝ) (n : ℕ) (q p e : ℤ) (hq : q≠0)
    (a b : ℕ → ℤ) (ha : a n=0) (hb : b n=0) :
    value β (n+1) (projected q p e a b)=
      (q:ℝ)*(value β n a-((p:ℝ)/q+e*β)*value β n b) := by
  unfold projected
  rw [value_sub,value_sub,value_scale,value_scale,value_scale,value_scale,
    value_shift,value_pad β n a ha,value_pad β n b hb]
  have hqr : (q:ℝ)≠0 := by exact_mod_cast hq
  field_simp
  <;> ring

theorem projected_budget (q p e : ℤ) (hq : 0≤q) (hp : |(p:ℝ)|≤q)
    (he : |(e:ℝ)|≤1) (N : ℝ) (hN : 0≤N) (a b : ℕ → ℤ)
    (ha : ∀ i, |(a i:ℝ)|≤N) (hb : ∀ i, |(b i:ℝ)|≤N) (i : ℕ) :
    |((projected q p e a b i:ℤ):ℝ)|≤3*(q:ℝ)*N := by
  have hqR : (0:ℝ)≤q := by exact_mod_cast hq
  have hs : |(shifted b i:ℝ)|≤N := by cases i <;> simp [shifted,hN,hb]
  have hm : |(e:ℝ)*(shifted b i:ℝ)|≤N := by
    rw [abs_mul]
    have h:=mul_le_mul he hs (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa using h
  have h:=coefficient_budget (q:ℝ) (p:ℝ) N (a i:ℝ) (b i:ℝ)
    ((e:ℝ)*(shifted b i:ℝ)) hqR hp hN (ha i) (hb i) hm
  simpa [projected] using h

/-- A full bounded vector, common true query and explicit gap: not a pointwise tangent test. -/
theorem projected_gap (β N : ℝ) (q p e : ℤ) (hq : 0<q)
    (hβ : 0<β) (hβ1 : β<1) (hN : 0≤N) (hp : |(p:ℝ)|≤q)
    (he : |(e:ℝ)|≤1) (hsmall : β*(3*(q:ℝ)*N)/(1-β)≤1/2)
    (n : ℕ) (a b : ℕ → ℤ) (ha0 : a n=0) (hb0 : b n=0)
    (ha : ∀ i, |(a i:ℝ)|≤N) (hb : ∀ i, |(b i:ℝ)|≤N)
    (hne : ∃ i<n+1, projected q p e a b i≠0) :
    β^(n+1)/(2*(q:ℝ))≤|value β n a-((p:ℝ)/q+e*β)*value β n b| := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hg:=nonzero_gap β (3*(q:ℝ)*N) hβ hβ1 (by positivity) hsmall (n+1)
    (projected q p e a b) (fun i _ => projected_budget q p e hq.le hp he N hN a b ha hb i) hne
  rw [projected_identity β n q p e (ne_of_gt hq) a b ha0 hb0,abs_mul,abs_of_pos hqR] at hg
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

/-- Actual Liouville tail and every j>=2 supply the uniform small-base condition. -/
theorem actual_digit_safety (j : ℕ) (hj : 2≤j) :
    FixedLiouville.beta j*(3*(2*(FixedLiouville.denominator j:ℝ))*(FixedLiouville.alphabet j:ℝ)) /
      (1-FixedLiouville.beta j)≤1/2 := by
  apply safe_digit_choice (FixedLiouville.beta j) (2*(FixedLiouville.denominator j:ℝ))
    (FixedLiouville.alphabet j:ℝ) (FixedLiouville.beta_pos j) (FixedLiouville.beta_small j).le
    (by positivity) (by positivity)
  have h:=FixedLiouville.alphabet_product j hj
  linarith

/-- Compact nonlinear reader: one balanced integer digit is recovered exactly. -/
theorem nearest_integer_digit (x : ℝ) (a : ℤ) (h : |x-a|<1/2) :
    (⌊x+1/2⌋:ℤ)=a := by
  apply Int.floor_eq_iff.mpr
  have hh:=abs_lt.mp h
  constructor <;> linarith

theorem reader_digit_guard (a : ℤ) (tail noise : ℝ)
    (ht : |tail|≤1/4) (hn : |noise|<1/4) :
    (⌊(a:ℝ)+tail+noise+1/2⌋:ℤ)=a := by
  apply nearest_integer_digit
  have h:=abs_add_le tail noise
  have he : (a:ℝ)+tail+noise-a=tail+noise := by ring
  rw [he]
  linarith

theorem reader_residual (β head tail noise : ℝ) (hβ : β≠0) :
    ((head+β*tail+noise)-head)/β=tail+noise/β := by field_simp; ring

/-- Honest diagnostic for approximating away a tail in an h-window. -/
theorem transition_interval (u β : ℝ) (hu : 0<u)
    (hlo : 2*u^3<β) (hhi : β<2*u) :
    u^4<β*(u/2) ∧ β*(u/2)<u^2 := by
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hlo hu,mul_lt_mul_of_pos_right hhi hu]

theorem near_rational_merge (u β : ℝ) (hu : 0≤u) (h : β≤2*u^3) :
    β*(u/2)≤u^4 := by nlinarith [mul_le_mul_of_nonneg_right h hu]

theorem rate_dimension (γ : ℝ) (hγ : (2:ℝ)/3≤γ) :
    (9:ℝ)/8-γ/4≤23/24 := by linarith

theorem fixed_truncation_rate (γ j : ℝ) (hj : 0<j+1)
    (hγ : (j-1)/(j+1)≤γ) :
    (9:ℝ)/8-γ/4≤7/8+1/(2*(j+1)) := by
  have hid : (9:ℝ)/8-((j-1)/(j+1))/4=7/8+1/(2*(j+1)) := by
    have hd : j+1≠0 := ne_of_gt hj
    field_simp [hd]
    <;> ring
  linarith

/-- Actual beta_3 and its fixed 10^16-letter alphabet imply dimension >=2/3. -/
theorem actual_third_dimension :
    (2:ℝ)/3≤Real.log (10^16:ℝ)/(-Real.log (FixedLiouville.beta 3)) := by
  have hβ:=FixedLiouville.beta_pos 3
  have hβ1 : FixedLiouville.beta 3<1 := by linarith [FixedLiouville.beta_small 3]
  have hden : 0< -Real.log (FixedLiouville.beta 3) := by linarith [Real.log_neg hβ hβ1]
  have hlo:=FixedLiouville.third_tail.1
  have hlog:=Real.log_le_log (by positivity : (0:ℝ)<1/10^24) hlo
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow] at hlog
  rw [Real.log_pow]
  apply (le_div_iff₀ hden).mpr
  norm_num at hlog ⊢
  linarith

theorem actual_third_rate :
    (9:ℝ)/8-(Real.log (10^16:ℝ)/(-Real.log (FixedLiouville.beta 3)))/4≤23/24 :=
  rate_dimension _ actual_third_dimension

/-- Explicit rate kernel for every actual truncation, not an oracle dimension premise. -/
theorem actual_truncation_rate (j : ℕ) (hj : 2≤j) :
    (9:ℝ)/8-(Real.log (FixedLiouville.alphabet j:ℝ)/(-Real.log (FixedLiouville.beta j)))/4
      ≤7/8+1/(2*((j:ℝ)+1)) :=
  fixed_truncation_rate _ _ (by positivity) (LiouvilleParameters.actual_dimension j hj)

/-- Ordering of quantifiers: each truncation supplies an all-scale bound first. -/
theorem truncation_squeeze (b : ℝ)
    (hb : ∀ j : ℕ, 3≤j → b≤7/8+1/(2*((j:ℝ)+1))) : b≤7/8 := by
  by_contra hh
  have hd : 0<b-7/8 := by linarith
  obtain ⟨j,hj⟩:=exists_nat_gt (max 3 (1/(2*(b-7/8))))
  have hj3 : 3≤j := by
    have h : (3:ℝ)<j := lt_of_le_of_lt (le_max_left _ _) hj
    have : 3<j := by exact_mod_cast h
    omega
  have hlarge : 1/(2*(b-7/8))<(j:ℝ) := lt_of_le_of_lt (le_max_right _ _) hj
  have hmul : 1<(j:ℝ)*(2*(b-7/8)) := (div_lt_iff₀ (by positivity)).mp hlarge
  have hb':=hb j hj3
  have hf : (b-7/8)*(2*((j:ℝ)+1))≤1 :=
    (le_div_iff₀ (by positivity)).mp (by linarith : b-7/8≤1/(2*((j:ℝ)+1)))
  nlinarith

end
end LiouvilleProjection
#print axioms LiouvilleProjection.value_scale
#print axioms LiouvilleProjection.value_shift
#print axioms LiouvilleProjection.value_pad
#print axioms LiouvilleProjection.projected_identity
#print axioms LiouvilleProjection.projected_budget
#print axioms LiouvilleProjection.projected_gap
#print axioms LiouvilleProjection.actual_digit_safety
#print axioms LiouvilleProjection.nearest_integer_digit
#print axioms LiouvilleProjection.reader_digit_guard
#print axioms LiouvilleProjection.reader_residual
#print axioms LiouvilleProjection.transition_interval
#print axioms LiouvilleProjection.near_rational_merge
#print axioms LiouvilleProjection.rate_dimension
#print axioms LiouvilleProjection.fixed_truncation_rate
#print axioms LiouvilleProjection.actual_third_dimension
#print axioms LiouvilleProjection.actual_third_rate
#print axioms LiouvilleProjection.truncation_squeeze

#print axioms LiouvilleProjection.actual_truncation_rate
