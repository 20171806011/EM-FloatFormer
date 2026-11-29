import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace ProbeLower
open Finset Real

/-- With all independent random tapes fixed, a K-call policy has ternary transcripts.
The factorization is supplied by the operational simulation, not assumed independent queries. -/
theorem ternary_success_capacity {N K : ℕ} (code : Fin N → (Fin K → Fin 3))
    (decode : (Fin K → Fin 3) → Fin N) :
    (univ.filter (fun theta => decode (code theta)=theta)).card ≤ 3^K := by
  let A := univ.filter (fun theta => decode (code theta)=theta)
  have hi : (A:Set (Fin N)).InjOn code := by
    intro x hx y hy hxy
    have hx' : decode (code x)=x := (mem_filter.mp hx).2
    have hy' : decode (code y)=y := (mem_filter.mp hy).2
    rw [←hx',←hy',hxy]
  have hh := card_le_card_of_injOn (s:=A) (t:=univ) code (by intro x hx; exact mem_univ _) hi
  simpa [A] using hh

/-- Uniform success >=1-delta forces the fixed-budget capacity lower. -/
theorem fixed_budget_count_lower {N C delta success : ℝ} (hN : 0<N)
    (hs : 1-delta≤success) (hc : success≤C/N) : (1-delta)*N≤C := by
  exact (le_div_iff₀ hN).mp (hs.trans hc)

/-- Adaptive affinity recursion after integrating the next Gaussian, with no iid transcript claim. -/
theorem affinity_iteration (A : ℕ→ℝ) (c : ℝ) (hc : 0≤c) (h0 : A 0=1)
    (hs : ∀n,c*A n≤A (n+1)) (K : ℕ) : c^K≤A K := by
  induction K with
  | zero => simpa using h0.ge
  | succ K ih =>
    calc
      c^(K+1)=c*c^K := by rw [pow_succ];ring
      _ ≤ c*A K := mul_le_mul_of_nonneg_left ih hc
      _ ≤ A (K+1) := hs K

/-- Binary testing partition bound, after actual Cauchy-Schwarz on the two events. -/
theorem test_partition_bound {p q delta : ℝ} (hp0 : 0≤p) (hp1 : p≤1)
    (hq0 : 0≤q) (hq1 : q≤1) (hp : 1-delta≤p) (hq : q≤delta) :
    sqrt (p*q)+sqrt ((1-p)*(1-q))≤2*sqrt delta := by
  have h1 : p*q≤delta := (mul_le_mul_of_nonneg_right hp1 hq0).trans (by simpa using hq)
  have h2 : (1-p)*(1-q)≤delta := by
    calc
      _ ≤ (1-p)*1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ delta := by linarith
  have s1 := sqrt_le_sqrt h1
  have s2 := sqrt_le_sqrt h2
  linarith

/-- Fixed K, positive noise variance: high confidence has a logarithmic cost. -/
theorem confidence_lower {A K v delta : ℝ} (hv : 0<v) (hd : 0<delta)
    (hl : exp (-K/(2*v))≤A) (hu : A≤2*sqrt delta) :
    v*log (1/(4*delta)) ≤ K := by
  have he0 : 0<exp (-K/(2*v)) := exp_pos _
  have hA0 : 0≤A := le_trans he0.le hl
  have hsq : exp (-K/v)≤4*delta := by
    have hid : exp (-K/v)=(exp (-K/(2*v)))^2 := by
      rw [pow_two,←exp_add]
      congr 1
      ring
    rw [hid]
    calc
      _ ≤ A^2 := by nlinarith
      _ ≤ (2*sqrt delta)^2 := by nlinarith [sqrt_nonneg delta]
      _ = 4*delta := by rw [mul_pow,sq_sqrt hd.le];ring
  have hh := log_le_log (exp_pos (-K/v)) hsq
  rw [log_exp] at hh
  have hm := mul_le_mul_of_nonneg_left hh hv.le
  have he : v*(-K/v) = -K := by field_simp
  rw [he] at hm
  rw [one_div,log_inv]
  nlinarith

/-- A wrong nearest-one-hot decision costs at least one half in squared patch risk. -/
theorem wrong_support_half {u v : ℝ} (huv : u≤v) : (1/2:ℝ)≤(u-1)^2+v^2 := by
  nlinarith [sq_nonneg (u+v-1),sq_nonneg (u-v)]

/-- Positive finite Markov kernels propagate a certified sub-probability mass at every time. -/
theorem propagate_submass {S : Type*} [Fintype S]
    (actual lower : ℕ → S → ℝ) (P : ℕ → S → S → ℝ)
    (h0 : ∀j,lower 0 j≤actual 0 j) (hp : ∀t i j,0≤P t i j)
    (ha : ∀t j,actual (t+1) j=∑i,actual t i*P t i j)
    (hl : ∀t j,lower (t+1) j≤∑i,lower t i*P t i j) :
    ∀t j,lower t j≤actual t j := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro j
    rw [ha t j]
    apply (hl t j).trans
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ih i) (hp t i j))

end ProbeLower
#print axioms ProbeLower.ternary_success_capacity
#print axioms ProbeLower.fixed_budget_count_lower
#print axioms ProbeLower.affinity_iteration
#print axioms ProbeLower.test_partition_bound
#print axioms ProbeLower.confidence_lower
#print axioms ProbeLower.wrong_support_half

#print axioms ProbeLower.propagate_submass
