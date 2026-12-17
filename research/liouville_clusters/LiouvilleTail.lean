import Mathlib.Tactic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-! Actual fixed constant sum_{k>=1} 10^(-k!), not a decimal proxy.
Mathlib starts its sum at k=0; the definition below removes that extra 1/10. -/
namespace FixedLiouville
noncomputable section
open Finset LiouvilleNumber

def alpha : ℝ := liouvilleNumber 10-1/10
def truncation (j : ℕ) : ℝ := partialSum 10 j-1/10
def beta (j : ℕ) : ℝ := remainder 10 j
def denominator (j : ℕ) : ℕ := 10^(j.factorial)
def alphabet (j : ℕ) : ℕ := 10^(j*j.factorial-2)

theorem actual_series : alpha=∑' k : ℕ, 1/(10:ℝ)^((k+1).factorial) := by
  have h:=(LiouvilleNumber.summable (m:=10) (by norm_num)).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,Nat.factorial_zero,pow_one] at h
  change 1/10+(∑' k : ℕ, 1/(10:ℝ)^((k+1).factorial))=liouvilleNumber 10 at h
  unfold alpha
  linarith

theorem exact_decomposition (j : ℕ) : alpha=truncation j+beta j := by
  have h:=partialSum_add_remainder (m:=10) (by norm_num) j
  unfold alpha truncation beta
  linarith

theorem beta_pos (j : ℕ) : 0<beta j := remainder_pos (by norm_num) j

theorem tail_lower (j : ℕ) : 1/(10:ℝ)^((j+1).factorial)≤beta j := by
  have h:=(remainder_summable (m:=10) (by norm_num) j).le_tsum 0 (fun _ _ => by positivity)
  simpa [beta,remainder] using h

theorem tail_upper (j : ℕ) : beta j<2/(10:ℝ)^((j+1).factorial) := by
  have h:=remainder_lt' j (m:=10) (by norm_num)
  change beta j<_ at h
  norm_num at h
  have hp : 0<1/(10:ℝ)^((j+1).factorial) := by positivity
  simp only [one_div,div_eq_mul_inv] at hp ⊢
  linarith

theorem denominator_power (j : ℕ) :
    ((denominator j:ℕ):ℝ)^(j+1)=(10:ℝ)^((j+1).factorial) := by
  simp only [denominator,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.factorial_succ]
  congr 1
  exact Nat.mul_comm _ _

theorem scaled_tail_bounds (j : ℕ) :
    1≤beta j*(denominator j:ℝ)^(j+1) ∧ beta j*(denominator j:ℝ)^(j+1)<2 := by
  rw [denominator_power]
  have hp : (0:ℝ)<10^((j+1).factorial) := by positivity
  exact ⟨(div_le_iff₀ hp).mp (tail_lower j),(lt_div_iff₀ hp).mp (tail_upper j)⟩

theorem alpha_range : alpha ∈ Set.Icc (0:ℝ) 1 := by
  have hd:=exact_decomposition 1
  have hb:=beta_pos 1
  have hu:=tail_upper 1
  norm_num [truncation,partialSum,sum_range_succ,Nat.factorial] at hd hu
  constructor <;> linarith

theorem beta_small (j : ℕ) : beta j<1/2 := by
  have h:=tail_upper j
  have he : 1≤(j+1).factorial := Nat.factorial_pos _
  have hp : (10:ℝ)≤10^((j+1).factorial) := le_self_pow₀ (by norm_num) (by omega)
  have hh : 2/(10:ℝ)^((j+1).factorial)≤1/5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith

theorem alphabet_exact (j : ℕ) (hj : 2≤j) :
    100*(alphabet j:ℝ)=(denominator j:ℝ)^j := by
  have hf : 1≤j.factorial := Nat.factorial_pos _
  have he : 2≤j*j.factorial := by nlinarith
  have hn : 2+(j*j.factorial-2)=j*j.factorial := by omega
  have hi : (100:ℕ)*alphabet j=(denominator j)^j := by
    unfold alphabet denominator
    calc
      100*10^(j*j.factorial-2)=10^(2+(j*j.factorial-2)) := by rw [pow_add]; norm_num
      _=10^(j*j.factorial) := by rw [hn]
      _=(10^j.factorial)^j := by rw [← pow_mul,Nat.mul_comm]
  exact_mod_cast hi

theorem alphabet_product (j : ℕ) (hj : 2≤j) :
    (2*(denominator j:ℝ))*(alphabet j:ℝ)*beta j<1/25 := by
  have ha:=alphabet_exact j hj
  have ht:=(scaled_tail_bounds j).2
  rw [pow_succ] at ht
  have he : 100*((denominator j:ℝ)*(alphabet j:ℝ)*beta j)=
      beta j*(denominator j:ℝ)^j*(denominator j:ℝ) := by rw [← ha]; ring
  nlinarith

/-- Explicit first useful alphabet; actual infinite tail, not a surrogate beta. -/
theorem third_truncation : truncation 3=(110001:ℝ)/1000000 := by
  norm_num [truncation,partialSum,sum_range_succ,Nat.factorial]

theorem third_constants : denominator 3=1000000 ∧ alphabet 3=10000000000000000 := by
  norm_num [denominator,alphabet,Nat.factorial]

theorem third_tail : (1:ℝ)/10^24≤beta 3 ∧ beta 3<2/10^24 := by
  have hl:=tail_lower 3
  have hu:=tail_upper 3
  norm_num [Nat.factorial] at hl hu ⊢
  exact ⟨hl,hu⟩
end
end FixedLiouville
#print axioms FixedLiouville.actual_series
#print axioms FixedLiouville.exact_decomposition
#print axioms FixedLiouville.beta_pos
#print axioms FixedLiouville.tail_lower
#print axioms FixedLiouville.tail_upper
#print axioms FixedLiouville.denominator_power
#print axioms FixedLiouville.scaled_tail_bounds
#print axioms FixedLiouville.alpha_range
#print axioms FixedLiouville.beta_small
#print axioms FixedLiouville.alphabet_exact
#print axioms FixedLiouville.alphabet_product
#print axioms FixedLiouville.third_truncation
#print axioms FixedLiouville.third_constants
#print axioms FixedLiouville.third_tail
