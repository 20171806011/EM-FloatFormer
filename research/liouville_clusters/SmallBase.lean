import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.GeomSum

/-! Bounded digits in a small REAL base: degree is unrestricted.
No transcendence assumption and no external transcendence-measure axiom. -/
namespace SmallBase
noncomputable section
open Finset

def value (β : ℝ) (n : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑ i ∈ range n, (a i:ℝ)*β^i

theorem value_succ (β : ℝ) (n : ℕ) (a : ℕ → ℤ) :
    value β (n+1) a=(a 0:ℝ)+β*value β n (fun i => a (i+1)) := by
  have hs : (∑ i ∈ range n, (a (i+1):ℝ)*β^(i+1))=
      β*(∑ i ∈ range n, (a (i+1):ℝ)*β^i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring
  unfold value
  rw [sum_range_succ',hs]
  simp only [pow_zero,mul_one]
  ring

theorem value_bound (β C : ℝ) (hβ : 0≤β) (hβ1 : β<1) (hC : 0≤C)
    (n : ℕ) (a : ℕ → ℤ) (ha : ∀ i<n, |(a i:ℝ)|≤C) :
    |value β n a|≤C/(1-β) := by
  induction n generalizing a with
  | zero =>
    simp only [value,sum_range_zero,abs_zero]
    exact div_nonneg hC (by linarith)
  | succ n ih =>
    rw [value_succ]
    have ht:=ih (fun i => a (i+1)) (fun i hi => ha (i+1) (by omega))
    have h0:=ha 0 (by omega)
    have hh:=abs_add_le (a 0:ℝ) (β*value β n (fun i => a (i+1)))
    rw [abs_mul,abs_of_nonneg hβ] at hh
    have hm:=mul_le_mul_of_nonneg_left ht hβ
    have hid : C+β*(C/(1-β))=C/(1-β) := by
      have hd : 1-β≠0 := by linarith
      field_simp [hd]
      <;> ring
    linarith

/-- Integer leading digit dominates every subsequent digit, however many there are. -/
theorem leading_gap (β C : ℝ) (hβ : 0≤β) (hβ1 : β<1) (hC : 0≤C)
    (hsmall : β*C/(1-β)≤1/2) (n : ℕ) (a : ℕ → ℤ) (ha0 : a 0≠0)
    (ha : ∀ i<n, |(a (i+1):ℝ)|≤C) : 1/2≤|value β (n+1) a| := by
  have ht:=value_bound β C hβ hβ1 hC n (fun i => a (i+1)) ha
  have h0 : (1:ℝ)≤|(a 0:ℝ)| := by exact_mod_cast Int.one_le_abs ha0
  have hb : |β*value β n (fun i => a (i+1))|≤1/2 := by
    rw [abs_mul,abs_of_nonneg hβ]
    calc
      β*|value β n (fun i => a (i+1))|≤β*(C/(1-β)) := mul_le_mul_of_nonneg_left ht hβ
      _ ≤ 1/2 := by simpa [mul_div_assoc] using hsmall
  have hh:=abs_sub (value β (n+1) a) (β*value β n (fun i => a (i+1)))
  have hid : value β (n+1) a-β*value β n (fun i => a (i+1))=(a 0:ℝ) := by rw [value_succ]; ring
  rw [hid] at hh
  linarith

/-- Uniform over ALL lengths; an extra factor beta is harmless for each fixed base. -/
theorem nonzero_gap (β C : ℝ) (hβ : 0<β) (hβ1 : β<1) (hC : 0≤C)
    (hsmall : β*C/(1-β)≤1/2) (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i<n, |(a i:ℝ)|≤C) (hne : ∃ i<n, a i≠0) :
    β^n/2≤|value β n a| := by
  induction n generalizing a with
  | zero => obtain ⟨i,hi,_⟩:=hne; omega
  | succ n ih =>
    by_cases h0 : a 0=0
    · have htail : ∃ i<n, a (i+1)≠0 := by
        obtain ⟨i,hi,hni⟩:=hne
        cases i with
        | zero => exact False.elim (hni h0)
        | succ i => exact ⟨i,by omega,hni⟩
      have ht:=ih (fun i => a (i+1)) (fun i hi => ha (i+1) (by omega)) htail
      rw [value_succ,h0,Int.cast_zero,zero_add,abs_mul,abs_of_pos hβ,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ht hβ.le]
    · have hh:=leading_gap β C hβ.le hβ1 hC hsmall n a h0 (fun i hi => ha (i+1) (by omega))
      have hp : β^(n+1)≤1 := pow_le_one₀ hβ.le hβ1.le
      linarith

theorem value_sub (β : ℝ) (n : ℕ) (a b : ℕ → ℤ) :
    value β n (fun i => a i-b i)=value β n a-value β n b := by
  simp [value,Int.cast_sub,sub_mul,sum_sub_distrib]

/-- Gives actual digit-vector injectivity, without assuming transcendence. -/
theorem digit_injective (β C : ℝ) (hβ : 0<β) (hβ1 : β<1) (hC : 0≤C)
    (hsmall : β*C/(1-β)≤1/2) (n : ℕ) (a b : ℕ → ℤ)
    (hb : ∀ i<n, |((a i-b i:ℤ):ℝ)|≤C)
    (he : value β n a=value β n b) : ∀ i<n, a i=b i := by
  by_contra hn
  push_neg at hn
  obtain ⟨i,hi,hneq⟩:=hn
  have hh:=nonzero_gap β C hβ hβ1 hC hsmall n (fun i => a i-b i) hb
    ⟨i,hi,sub_ne_zero.mpr hneq⟩
  rw [value_sub,he,sub_self,abs_zero] at hh
  have hp : 0<β^n/2 := by positivity
  linarith

/-- A rational shift of the exact base implements the true query. -/
theorem exact_query_identity (q p β A B C : ℝ) (hq : q≠0) :
    q*(A-(p/q+β)*B)=(q*A-p*B)-q*β*B := by field_simp; ring

theorem coefficient_budget (q p N x y z : ℝ) (hq : 0≤q)
    (hp : |p|≤q) (hN : 0≤N) (hx : |x|≤N) (hy : |y|≤N) (hz : |z|≤N) :
    |q*x-p*y-q*z|≤3*q*N := by
  have h1:=abs_sub (q*x) (p*y)
  have h2:=abs_sub (q*x-p*y) (q*z)
  rw [abs_mul,abs_of_nonneg hq,abs_mul] at h1
  rw [abs_mul,abs_of_nonneg hq] at h2
  have hqx:=mul_le_mul_of_nonneg_left hx hq
  have hqz:=mul_le_mul_of_nonneg_left hz hq
  have hpy:=mul_le_mul hp hy (abs_nonneg y) hq
  nlinarith

theorem safe_digit_choice (β q N : ℝ) (hβ : 0<β) (hβu : β≤1/2)
    (hq : 0≤q) (hN : 0≤N) (hprod : q*N*β≤1/20) :
    β*(3*q*N)/(1-β)≤1/2 := by
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith

/-- Formalizes a deliberate cluster allowance, as distinct from exact collisions. -/
theorem clustered_rounding (a b aq bq D Δ : ℝ) (hcluster : |a-b|≤D)
    (ha : |aq-a|≤Δ) (hb : |bq-b|≤Δ) : |aq-bq|≤D+2*Δ := by
  have h1:=abs_sub_le aq a bq
  have h2:=abs_sub_le a b bq
  rw [abs_sub_comm b bq] at h2
  linarith
end
end SmallBase
#print axioms SmallBase.value_succ
#print axioms SmallBase.value_bound
#print axioms SmallBase.leading_gap
#print axioms SmallBase.nonzero_gap
#print axioms SmallBase.value_sub
#print axioms SmallBase.digit_injective
#print axioms SmallBase.exact_query_identity
#print axioms SmallBase.coefficient_budget
#print axioms SmallBase.safe_digit_choice
#print axioms SmallBase.clustered_rounding
