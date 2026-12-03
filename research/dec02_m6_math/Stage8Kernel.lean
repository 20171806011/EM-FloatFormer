module
public import OscillatoryKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit oscillatory kernel for the two-ridge phase. Integration on
[-1,2] includes a polynomial window majorizing the whole source s interval.
Both the window and its first derivative vanish at the endpoints. -/

public section
open Set
namespace M6.Stage8Kernel
open Oscillatory
noncomputable section

private def base (u : ℝ) := (u+1)*(2-u)
def window (u : ℝ) := (base u)^2
private def wind₁ (u : ℝ) := 2*(base u)*(1-2*u)
private def wind₂ (u : ℝ) := 2*(1-2*u)^2 - 4*(base u)
def phase (ω η u : ℝ) := ω*(u+Real.exp u)+η*u
def K (ω η : ℝ) := kernel window (phase ω η) (-1) 2

private theorem base_deriv (x : ℝ) : HasDerivAt base (1-2*x) x := by
  convert (((hasDerivAt_id x).add_const 1).mul ((hasDerivAt_const x (2:ℝ)).sub
    (hasDerivAt_id x))) using 1
  simp only [id_eq]; ring

private theorem window_deriv (x : ℝ) : HasDerivAt window (wind₁ x) x := by
  convert (base_deriv x).pow 2 using 1
  dsimp [wind₁]; ring

private theorem wind₁_deriv (x : ℝ) : HasDerivAt wind₁ (wind₂ x) x := by
  convert (((base_deriv x).const_mul 2).mul ((hasDerivAt_const x (1:ℝ)).sub
    ((hasDerivAt_id x).const_mul 2))) using 1
  dsimp [wind₂]; ring

private theorem wind₁_cont : Continuous wind₁ := continuous_iff_continuousAt.mpr
  (fun x => (wind₁_deriv x).continuousAt)
private theorem wind₂_cont : Continuous wind₂ := by unfold wind₂ base; fun_prop
private theorem window_cont : Continuous window := continuous_iff_continuousAt.mpr
  (fun x => (window_deriv x).continuousAt)

private theorem abs_sub_sum (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [Real.norm_eq_abs] using norm_sub_le x y

private theorem window_bounds (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 2) :
    |window x| ≤ 81 ∧ |wind₁ x| ≤ 54 ∧ |wind₂ x| ≤ 54 := by
  have h1 : |x+1| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : |2-x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h3 : |1-2*x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hB : |base x| ≤ 9 := by
    rw [base, abs_mul]; nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)]
  constructor
  · rw [window,abs_pow]; nlinarith [sq_le_sq' (by linarith [abs_nonneg (base x)]) hB]
  constructor
  · simp only [wind₁,abs_mul,abs_ofNat]
    nlinarith [mul_le_mul hB h3 (abs_nonneg _) (by norm_num)]
  · apply (abs_sub_sum _ _).trans
    simp only [abs_mul,abs_pow,abs_ofNat]
    nlinarith [sq_le_sq' (by linarith [abs_nonneg (1-2*x)]) h3]

theorem window_dominates {u : ℝ} (hu : u ∈ Icc 0 1) : 1 ≤ window u := by
  have hb : 1 ≤ base u := by dsimp [base]; nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  dsimp [window]
  nlinarith [sq_nonneg (base u-1)]

theorem window_nonneg (u : ℝ) : 0 ≤ window u := sq_nonneg _

theorem window_dominates_source {u : ℝ} (hu : u ∈ Icc 0 (Real.log 2)) : 1 ≤ window u := by
  apply window_dominates ⟨hu.1, hu.2.trans ?_⟩
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private def slope (t x : ℝ) := 1+Real.exp x+t
private theorem slope_deriv (t x : ℝ) : HasDerivAt (slope t) (Real.exp x) x := by
  simpa using (((Real.hasDerivAt_exp x).const_add 1).add_const t)
private theorem slope_cont (t : ℝ) : Continuous (slope t) := by unfold slope; fun_prop
private theorem phase_deriv (ω η x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (phase ω η) (ω*slope (η/ω) x) x := by
  convert ((((hasDerivAt_id x).add (Real.hasDerivAt_exp x)).const_mul ω).add
    ((hasDerivAt_id x).const_mul η)) using 1
  dsimp [slope]; field_simp; ring

private theorem slope_growth (t x y : ℝ) (hx : -1 ≤ x) (hxy : x ≤ y) :
    Real.exp (-1)*(y-x) ≤ slope t y - slope t x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, show x+(y-x) = y by ring] at h
  dsimp [slope]
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr hxy)]

def highConstant : ℝ := 2*(4*81+3*54)+162/Real.exp (-1)
theorem uniform_bound (ω η : ℝ) : ‖K ω η‖ ≤ 243 := by
  simpa [K] using kernel_trivial (φ := phase ω η) (a := (-1:ℝ)) (b := 2) (by norm_num)
    (fun x hx => (window_bounds x hx).1)

/-- Uniform in η, including the freely placed stationary point. -/
theorem high_frequency (ω η : ℝ) (hω : ω ≠ 0) :
    ‖K ω η‖ ≤ highConstant / Real.sqrt |ω| := by
  let r := Real.sqrt |ω|
  have hr : 0 < r := Real.sqrt_pos.mpr (abs_pos.mpr hω)
  have hrw : r^2 = |ω| := Real.sq_sqrt (abs_nonneg _)
  have h := second_derivative_bound (a := (-1:ℝ)) (b := 2) (q := r⁻¹) (by norm_num)
    hω (inv_pos.mpr hr) (Real.exp_pos (-1)) (fun x => phase_deriv ω η x hω)
    (slope_deriv (η/ω)) Real.continuous_exp (fun x _ => Real.exp_nonneg x)
    (fun x hx y _ hxy => slope_growth _ x y hx.1 hxy) window_deriv wind₁_cont
    (by norm_num : (0:ℝ) ≤ 81) (by norm_num : (0:ℝ) ≤ 54)
    (fun x hx => (window_bounds x hx).1) (fun x hx => (window_bounds x hx).2.1)
  apply h.trans_eq
  change _ = highConstant/r
  rw [← hrw]
  dsimp [highConstant]
  field_simp [hr.ne', (Real.exp_pos (-1)).ne']; ring

def lowConstant : ℝ :=
  let E := Real.exp 2
  3*(54*4 + 3*54*E*8 + 81*E*8 + 3*81*E^2*16)

/-- In the nonstationary cone the quotient p=window/d vanishes at both
ends, as does q=p'/d. The last derivative is integrated absolutely. -/
theorem low_frequency (ω η : ℝ) (hω : ω ≠ 0) (hη : |η| ≤ |ω|/2) :
    ‖K ω η‖ * |ω|^2 ≤ lowConstant := by
  let t := η/ω
  let d := slope t
  let R (x : ℝ) := (d x)⁻¹
  let p (x : ℝ) := window x*R x
  let p' (x : ℝ) := wind₁ x*R x - window x*Real.exp x*(R x)^2
  let q (x : ℝ) := wind₁ x*(R x)^2 - window x*Real.exp x*(R x)^3
  let q' (x : ℝ) := wind₂ x*(R x)^2 - 3*wind₁ x*Real.exp x*(R x)^3 -
    window x*Real.exp x*(R x)^3 + 3*window x*(Real.exp x)^2*(R x)^4
  have ht : |t| ≤ 1/2 := by
    rw [show |t| = |η|/|ω| from abs_div ..]
    apply (div_le_iff₀ (abs_pos.mpr hω)).mpr
    linarith
  have hd (x : ℝ) : 1/2 ≤ d x := by
    dsimp [d,slope]
    linarith [(abs_le.mp ht).1,Real.exp_pos x]
  have hn (x : ℝ) : d x ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hd x))
  have hrB (x : ℝ) : |R x| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (hd x)))]
    change (d x)⁻¹ ≤ 2
    simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (hd x)
  have hr (x : ℝ) : HasDerivAt R (-Real.exp x*(R x)^2) x := by
    convert (slope_deriv t x).inv (hn x) using 1
    simp [R,d,div_eq_mul_inv]
  have hrC : Continuous R := (slope_cont t).inv₀ hn
  have hp (x : ℝ) : HasDerivAt p (p' x) x := by
    convert (window_deriv x).mul (hr x) using 1
    dsimp [p']; ring
  have hq (x : ℝ) : HasDerivAt q (q' x) x := by
    convert (((wind₁_deriv x).mul ((hr x).pow 2)).sub
      (((window_deriv x).mul (Real.hasDerivAt_exp x)).mul ((hr x).pow 3))) using 1
    dsimp [q']; ring
  have hp'C : Continuous p' :=
    (wind₁_cont.mul hrC).sub ((window_cont.mul Real.continuous_exp).mul (hrC.pow 2))
  have hq'C : Continuous q' := by
    dsimp only [q']
    fun_prop (disch := assumption)
  have hwb (x : ℝ) : window x = p x*d x := by dsimp [p,R]; field_simp [hn x]
  have hpb (x : ℝ) : p' x = q x*d x := by dsimp [p',q,R]; field_simp [hn x]; ring
  have hB (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 2) :
      |q' x| ≤ 54*4 + 3*54*(Real.exp 2)*8 + 81*(Real.exp 2)*8 + 3*81*(Real.exp 2)^2*16 := by
    obtain ⟨h₀,h₁,h₂⟩ := window_bounds x hx
    have he := Real.exp_le_exp.mpr hx.2
    have hs := hrB x
    dsimp only [q']
    apply (abs_add_le _ _).trans
    apply (add_le_add_right (abs_sub_sum _ _) _).trans
    apply (add_le_add_right (add_le_add_right (abs_sub_sum _ _) _) _).trans
    simp only [abs_mul,abs_pow,abs_ofNat, abs_of_pos (Real.exp_pos x)]
    gcongr <;> norm_num
  have h := kernel_ibp_twice (a := (-1:ℝ)) (b := 2) (by norm_num)
    (fun x => phase_deriv ω η x hω) (slope_cont t) (fun x _ => hp x) hp'C.continuousOn
    (fun x _ => hq x) hq'C.continuousOn (fun x _ => hwb x) (fun x _ => hpb x)
    (by norm_num [p,window,base]) (by norm_num [p,window,base])
    (by norm_num [q,wind₁,window,base]) (by norm_num [q,wind₁,window,base]) hB
  apply h.trans_eq
  dsimp [lowConstant]
  ring

#print axioms window_dominates
#print axioms uniform_bound
#print axioms high_frequency
#print axioms low_frequency
end
end M6.Stage8Kernel
