import Cover
namespace Probe
open Dimension Finset TapeGap Weave
noncomputable section
variable {R U : Type} [Fintype R] {m j n d r : ℕ} {F : Word → Bool}
variable (μ : Law R) (f : R → Mask d)

def skip (μ : Law R) (f : R → Mask d) := ∑ x, μ.p x * bit (f x=∅)

theorem split_sum (g : R → ℝ) (u v : ℝ) (yes : ∀ x, f x=∅ → g x=u)
    (no : ∀ x, f x≠∅ → g x=v) :
    (∑ x, μ.p x * g x)=skip μ f * u+(1-skip μ f)*v := by
  unfold skip
  rw [←μ.total,←sum_sub_distrib,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : f i=∅
  · rw [yes i h,Dimension.yes h];ring
  · rw [no i h,Dimension.no h];ring

theorem skip_bounds : 0≤skip μ f ∧ skip μ f≤1 := by
  constructor
  · apply sum_nonneg
    intro x _
    apply mul_nonneg (μ.ok x)
    unfold bit;split <;> norm_num
  · rw [←μ.total]
    apply sum_le_sum
    intro x _
    by_cases h : f x=∅
    · rw [Dimension.yes h,mul_one]
    · rw [Dimension.no h,mul_zero];exact μ.ok x

def emptyMass (n : ℕ) := mass μ n (fun t => pulses f t=0)
def fewMass (n : ℕ) := mass μ n (fun t => pulses f t≤1)

theorem empty_eq (n : ℕ) : emptyMass μ f n=skip μ f^n := by
  induction n with
  | zero => simp [emptyMass,mass,E,pulses,bit]
  | succ n ih =>
    unfold emptyMass mass
    rw [E,pow_succ']
    calc
      _ = skip μ f*emptyMass μ f n+(1-skip μ f)*0 := by
        apply split_sum
        · intro x h
          apply Dimension.same
          intro t _
          simp [pulses,active,h]
        · intro x h
          simp [pulses,active,h,bit,constant]
      _ = _ := by rw [ih];ring

theorem few_step (n : ℕ) :
    fewMass μ f (n+1)=skip μ f*fewMass μ f n+(1-skip μ f)*skip μ f^n := by
  rw [←empty_eq μ f n]
  unfold fewMass mass
  rw [E]
  apply split_sum
  · intro x h
    apply Dimension.same
    intro t _
    simp [pulses,active,h]
  · intro x h
    apply Dimension.same
    intro t _
    have e : pulses f (x::t)≤1 ↔ pulses f t=0 := by rw [pulses,active,ite_eq_right h];omega
    exact congrArg bit (propext e)

theorem few_eq (n : ℕ) :
    fewMass μ f n=skip μ f^n+n*(1-skip μ f)*skip μ f^(n-1) := by
  induction n with
  | zero => simp [fewMass,mass,E,pulses,bit]
  | succ n ih =>
    rw [few_step,ih,Nat.cast_succ,Nat.succ_sub_one,pow_succ']
    cases n with
    | zero => norm_num
    | succ t => rw [Nat.succ_sub_one,pow_succ' _ t];ring

theorem two_eq (n : ℕ) :
    mass μ n (fun t => 1<pulses f t)=1-fewMass μ f n := by
  unfold fewMass mass
  rw [←constant μ n 1,←minus]
  apply Dimension.same
  intro x _
  by_cases h : 1<pulses f x
  · rw [yes h,no (not_le_of_gt h)];ring
  · rw [no h,yes (not_lt.mp h)];ring

theorem binomial_bound (e : Core U m F) (w : Witness e j) (u : m≤j) (n : ℕ)
    (cap : ∀ x, (f x).card≤r) (short : r<d) :
    mass μ ((j+n)*d) (win e f (j+n)) ≤ (1-fewMass μ f (j*d))*skip μ f^(n*d) := by
  rw [Nat.add_mul,←two_eq,←empty_eq]
  unfold emptyMass
  rw [←prod]
  unfold mass
  rw [combine]
  apply Dimension.mono
  intro a la
  apply Dimension.mono
  intro b lb
  by_cases q : win e f (j+n) (a++b)
  · rw [yes q,yes (two_hits _ _ w u q la lb cap short)]
  · rw [no q];unfold bit;split <;> norm_num

#print axioms split_sum
#print axioms skip_bounds
#print axioms empty_eq
#print axioms few_step
#print axioms few_eq
#print axioms two_eq
#print axioms binomial_bound
end
end Probe
