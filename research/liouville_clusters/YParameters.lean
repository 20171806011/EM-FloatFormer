import LiouvilleTail
import SmallBase

namespace LiouvilleParameters
noncomputable section
open FixedLiouville Finset

theorem denominator_ge (j : ℕ) (hj : 2≤j) : (100:ℝ)≤denominator j := by
  have hf : 2≤j.factorial := by simpa using Nat.factorial_le hj
  have hp:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) hf
  norm_num [denominator] at hp ⊢
  exact hp

/-- The cached architecture uses an EXACT rational shift, not a replacement question. -/
theorem truncation_rational (j : ℕ) : ∃ p : ℤ, truncation j=(p:ℝ)/(denominator j:ℝ) := by
  obtain ⟨p,hp⟩:=LiouvilleNumber.partialSum_eq_rat (m:=10) (by norm_num) j
  norm_num only [Nat.cast_ofNat] at hp
  let c : ℕ:=10^(j.factorial-1)
  have he : j.factorial-1+1=j.factorial := by have h:=Nat.factorial_pos j; omega
  have hc : (c:ℝ)*10=(denominator j:ℝ) := by
    dsimp [c,denominator]
    push_cast
    rw [← pow_succ,he]
  have hq : (denominator j:ℝ)≠0 := by unfold denominator; positivity
  refine ⟨(p:ℤ)-(c:ℤ),?_⟩
  change LiouvilleNumber.partialSum 10 j-1/10=_
  rw [hp]
  simp only [Int.cast_sub,Int.cast_natCast]
  change (p:ℝ)/(denominator j:ℝ)-1/10=((p:ℝ)-(c:ℝ))/(denominator j:ℝ)
  field_simp [hq]
  nlinarith

theorem truncation_nonneg (j : ℕ) : 0≤truncation j := by
  have h : (1:ℝ)/10≤LiouvilleNumber.partialSum 10 j := by
    have hs:=Finset.single_le_sum (s:=Finset.range (j+1))
      (f:=fun i => 1/(10:ℝ)^(i.factorial)) (fun i _ => by positivity)
      (show 0 ∈ Finset.range (j+1) by simp)
    simpa [LiouvilleNumber.partialSum] using hs
  unfold truncation
  linarith

theorem bounded_numerator (j : ℕ) :
    ∃ p : ℤ, truncation j=(p:ℝ)/(denominator j:ℝ) ∧ |(p:ℝ)|≤denominator j := by
  obtain ⟨p,hp⟩:=truncation_rational j
  have hq : (0:ℝ)<denominator j := by unfold denominator; positivity
  have h0:=truncation_nonneg j
  have h1 : truncation j≤1 := by linarith [exact_decomposition j,beta_pos j,alpha_range.2]
  have he : truncation j*(denominator j:ℝ)=(p:ℝ) := (eq_div_iff (ne_of_gt hq)).mp hp
  have hp0 : (0:ℝ)≤p := by nlinarith
  refine ⟨p,hp,?_⟩
  rw [abs_of_nonneg hp0]
  nlinarith

theorem alphabet_lower (j : ℕ) (hj : 2≤j) :
    (denominator j:ℝ)^(j-1)≤(alphabet j:ℝ) := by
  have hq:=denominator_ge j hj
  have ha:=alphabet_exact j hj
  have he : j-1+1=j := by omega
  have hp : (denominator j:ℝ)^j=(denominator j:ℝ)^(j-1)*(denominator j:ℝ) := by
    rw [← pow_succ,he]
  have hn : 0≤(denominator j:ℝ)^(j-1) := by positivity
  nlinarith

theorem actual_dimension (j : ℕ) (hj : 2≤j) :
    ((j:ℝ)-1)/((j:ℝ)+1)≤Real.log (alphabet j:ℝ)/(-Real.log (beta j)) := by
  have hq:=denominator_ge j hj
  have hqp : (0:ℝ)<denominator j := by linarith
  have hβ:=beta_pos j
  have hβ1 : beta j<1 := by linarith [beta_small j]
  have hL : 0< -Real.log (beta j) := by linarith [Real.log_neg hβ hβ1]
  have hn:=alphabet_lower j hj
  have hlogN:=Real.log_le_log (pow_pos hqp _) hn
  rw [Real.log_pow] at hlogN
  have hjcast : ((j-1:ℕ):ℝ)=(j:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [hjcast] at hlogN
  have hlower : 1/(denominator j:ℝ)^(j+1)≤beta j :=
    (div_le_iff₀ (by positivity)).mpr (scaled_tail_bounds j).1
  have hlogβ:=Real.log_le_log (by positivity : (0:ℝ)<1/(denominator j:ℝ)^(j+1)) hlower
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_pow] at hlogβ
  push_cast at hlogβ
  have hj0 : (0:ℝ)≤(j:ℝ)-1 := by exact_mod_cast (show 0≤(j:ℤ)-1 by omega)
  have hh1:=mul_le_mul_of_nonneg_left (show -Real.log (beta j)≤((j:ℝ)+1)*Real.log (denominator j:ℝ) by linarith) hj0
  have hh2:=mul_le_mul_of_nonneg_right hlogN (show (0:ℝ)≤(j:ℝ)+1 by positivity)
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(j:ℝ)+1) hL).mpr
  nlinarith

theorem actual_reader_safety (j : ℕ) (hj : 2≤j) :
    beta j*(6*(denominator j:ℝ)*(alphabet j:ℝ))/(1-beta j)≤1/4 := by
  have hp:=alphabet_product j hj
  have hb:=beta_small j
  have hd : 0<1-beta j := by linarith
  apply (div_le_iff₀ hd).mpr
  nlinarith
end
end LiouvilleParameters
#print axioms LiouvilleParameters.denominator_ge
#print axioms LiouvilleParameters.truncation_rational
#print axioms LiouvilleParameters.truncation_nonneg
#print axioms LiouvilleParameters.bounded_numerator
#print axioms LiouvilleParameters.alphabet_lower
#print axioms LiouvilleParameters.actual_dimension
#print axioms LiouvilleParameters.actual_reader_safety
