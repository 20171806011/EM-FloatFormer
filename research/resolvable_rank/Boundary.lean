import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open Real
namespace ResolvableBoundary

/-- The finite-smoothness amplitude stays within its localization width. -/
theorem power_amplitude_width {h : ℝ} (hh : 0≤h) (h1 : h≤1) {m : ℕ} (hm : 1≤m) :
    0≤h^m ∧ h^m≤h := by
  constructor
  · positivity
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,pow_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=k) hh h1) hh).trans_eq (mul_one h)

theorem power_amplitude_monotone {h h0 : ℝ} (hh0 : 0≤h0) (hh : h0≤h) (m : ℕ) :
    h0^m≤h^m := pow_le_pow_left₀ hh0 hh m

/-- Explicit logarithmic guard, with no informal 'small enough' hidden here. -/
theorem log_window {eta : ℝ} (he : 0<eta) (hs : eta≤1/32) :
    0<log (32/eta) ∧ sqrt (log (32/eta))≤1/eta := by
  have hratio : 1<(32:ℝ)/eta := (lt_div_iff₀ he).mpr (by linarith)
  have hlog := log_pos hratio
  constructor
  · exact hlog
  · have h1 : (32:ℝ)≤1/eta := (le_div_iff₀ he).mpr (by linarith)
    have h2 : (32:ℝ)/eta≤(1/eta)^2 := by
      calc
        _ ≤ (1/eta)/eta := div_le_div_of_nonneg_right h1 he.le
        _ = _ := by ring
    have h3 : log (32/eta)≤(1/eta)^2 :=
      (log_le_sub_one_of_pos (by positivity : 0<(32:ℝ)/eta)).trans (by linarith)
    have hh := sq_sqrt hlog.le
    have hi : 0<1/eta := by positivity
    have hn := sqrt_nonneg (log (32/eta))
    nlinarith

/-- nu=(eta/128)^m/(16 sqrt(log(32/eta))) has a polynomial lower.
Constants and integer powers are explicit; this is not the flat-amplitude curve. -/
theorem power_noise_floor {eta : ℝ} (m : ℕ) (he : 0<eta)
    (hs : eta≤1/32) (hc : eta≤1/(16*(128:ℝ)^m)) :
    eta^(m+2)≤(eta/128)^m/(16*sqrt (log (32/eta))) := by
  obtain ⟨hlog,hsqrt⟩ := log_window he hs
  have hd : 0<16*sqrt (log (32/eta)) := by positivity
  have hd' : 16*sqrt (log (32/eta))≤16/eta := by
    calc
      _ ≤ 16*(1/eta) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = _ := by ring
  calc
    _ = eta^(m+1)*eta := by rw [pow_succ]
    _ ≤ eta^(m+1)*(1/(16*(128:ℝ)^m)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (eta/128)^m/(16/eta) := by
      rw [pow_succ,div_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd hd'

/-- Both guards, the full-width discarded mass, and full Gaussian tails fit the budget. -/
theorem normalized_two_read_risk {eta risk : ℝ} (he : 0≤eta) (hs : eta≤1/4)
    (hr : risk≤(eta/2+eta^2/64)/4) : risk≤eta/4 := by nlinarith

/-- The same full-source miss lower, normalized to a loss in [0,1]. -/
theorem normalized_preselected_cost {eta K risk : ℝ}
    (he : 0<eta) (hK : 0<K) (hl : 1/(2*K)≤risk) (hu : risk≤eta) :
    1/(2*eta)≤K := by
  have hh := (div_le_iff₀ (by positivity : 0<2*K)).mp (hl.trans hu)
  apply (div_le_iff₀ (by positivity : 0<2*eta)).mpr
  nlinarith

/-- A fixed nonnegative loss can have a unit expectation gap at arbitrarily small TV.
The two atoms are at 0 and 1/e; the loss is the same function x -> max(x,0). -/
theorem escaping_mass {e : ℝ} (he : 0<e) (he1 : e≤1) :
    (|1-(1-e)|+|0-e|)/2=e ∧
    (1-e)*max (0:ℝ) 0+e*max (1/e) 0=1 := by
  constructor
  · rw [show (1:ℝ)-(1-e)=e by ring,zero_sub,abs_neg,abs_of_pos he]
    ring
  · rw [max_self,max_eq_left (by positivity : (0:ℝ)≤1/e)]
    field_simp
    ring

/-- A uniform moment condition can replace literal boundedness after truncation. -/
theorem moment_transfer_budget {gap T tv M eta : ℝ} {p : ℕ}
    (hg : gap≤T*tv+2*M/T^p)
    (h1 : T*tv≤eta/2) (h2 : 2*M/T^p≤eta/2) : gap≤eta := by linarith

end ResolvableBoundary
#print axioms ResolvableBoundary.power_amplitude_width
#print axioms ResolvableBoundary.power_amplitude_monotone
#print axioms ResolvableBoundary.log_window
#print axioms ResolvableBoundary.power_noise_floor
#print axioms ResolvableBoundary.normalized_two_read_risk
#print axioms ResolvableBoundary.normalized_preselected_cost
#print axioms ResolvableBoundary.escaping_mass
#print axioms ResolvableBoundary.moment_transfer_budget
