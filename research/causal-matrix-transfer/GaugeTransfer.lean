import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace GaugeTransfer
open Real MeasureTheory Set

/- Common-law regression geometry after projection on constants and the
   components of the whitened receipt. Conditional Gaussian facts are written. -/
open scoped RealInnerProductSpace
section Core
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def regret (m p : ℝ) (k : V) (d : ℝ) (u : V) :=
  (m-p)^2 + sin d^2 + ‖k-cos d • u‖^2

theorem expand {u : V} (hu : ‖u‖=1) (m p : ℝ) (k : V) (d : ℝ) :
    regret m p k d u = (m-p)^2 + 1 + ‖k‖^2 - 2*cos d*⟪k,u⟫ := by
  unfold regret
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,Real.norm_eq_abs,mul_one,
    sq_abs,sin_sq]
  ring

theorem mean_identity {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (m n p : ℝ)
    (k : V) (d b : ℝ) :
    let f := (1/2:ℝ) • (cos (d+b) • u + cos (d-b) • v)
    (regret m p k (d+b) u + regret n p k (d-b) v)/2 =
      ((m-n)/2)^2+1-‖f‖^2+(p-(m+n)/2)^2+‖k-f‖^2 := by
  intro f
  rw [expand hu, expand hv,norm_sub_sq_real]
  unfold f
  rw [real_inner_smul_right, inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem effective_gain {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (d b : ℝ) :
    let t := ‖u-v‖^2/4
    ‖(1/2:ℝ) • (cos (d+b) • u + cos (d-b) • v)‖^2 =
      cos d^2 * (cos b^2*(1-t)) + sin d^2*(sin b^2*t) := by
  intro t
  unfold t
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,hu,hv,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,cos_add,cos_sub]
  ring

omit [InnerProductSpace ℝ V] in
theorem separation {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    0≤‖u-v‖^2/4 ∧ ‖u-v‖^2/4≤1 := by
  have h := norm_sub_le u v
  constructor
  · positivity
  · nlinarith [norm_nonneg (u-v)]

theorem pair_bound {u v : V} {m n p d b E : ℝ} {k : V}
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h₁ : regret m p k (d+b) u ≤ E)
    (h₂ : regret n p k (d-b) v ≤ E) :
    let t := ‖u-v‖^2/4
    ((m-n)/2)^2+1-max (cos b^2*(1-t)) (sin b^2*t) ≤ E := by
  intro t
  have h := mean_identity hu hv m n p k d b
  dsimp only at h
  rw [effective_gain hu hv] at h
  let x := cos b^2*(1-t)
  let y := sin b^2*t
  have hh : cos d^2*x+sin d^2*y ≤ max x y := by
    have hx := mul_le_mul_of_nonneg_left (le_max_left x y) (sq_nonneg (cos d))
    have hy := mul_le_mul_of_nonneg_left (le_max_right x y) (sq_nonneg (sin d))
    linarith only [hx,hy,congrArg (fun z => z*max x y) (sin_sq_add_cos_sq d)]
  unfold x y t at hh
  unfold t
  linarith only [h₁,h₂,h,hh,sq_nonneg (p-(m+n)/2),
    sq_nonneg ‖k-(1/2:ℝ) • (cos (d+b) • u + cos (d-b) • v)‖]

theorem gain_step {u w : V} (hu : ‖u‖=1) (hw : ‖w‖=1) (m p d : ℝ) :
    regret m p w d u =
      (m-p)^2+sin d^2+(1-cos d)^2+cos d*‖u-w‖^2 := by
  unfold regret
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,hu,hw,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm u w]
  ring
end Core


section Projection
variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem marginal_sq {f : Ω → ℝ} {L : V → Ω → ℝ} (w : V) (m : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hL : Integrable (L w) μ) (hL2 : Integrable (fun x => (L w x)^2) μ)
    (hfl : Integrable (fun x => f x * L w x) μ)
    (h₀ : (∫ x, L w x ∂μ)=0) (h₂ : (∫ x, (L w x)^2 ∂μ)=‖w‖^2) :
    (∫ x, (f x-m-L w x)^2 ∂μ) =
    (∫ x, f x^2 ∂μ)+m^2+‖w‖^2-2*m*(∫ x, f x ∂μ)-2*(∫ x, f x*L w x ∂μ) := by
  have he : (fun x => (f x-m-L w x)^2) =
      fun x => f x ^ 2 + m^2 + (L w x)^2 - (2*m)*f x - 2*(f x*L w x) + (2*m)*L w x := by
    funext x;ring
  have ha : Integrable (fun x => f x^2+m^2) μ := hf2.add (integrable_const _)
  have hb : Integrable (fun x => f x^2+m^2+(L w x)^2) μ := ha.add hL2
  have hc : Integrable (fun x => f x^2+m^2+(L w x)^2-(2*m)*f x) μ :=
    hb.sub (hf.const_mul _)
  have hd : Integrable (fun x => f x^2+m^2+(L w x)^2-(2*m)*f x-2*(f x*L w x)) μ :=
    hc.sub (hfl.const_mul _)
  rw [he,integral_add hd (hL.const_mul _),integral_sub hc (hfl.const_mul _),
      integral_sub hb (hf.const_mul _),integral_add ha hL2,
      integral_add hf2 (integrable_const _),integral_const,probReal_univ,one_smul,
      integral_const_mul,integral_const_mul,integral_const_mul,h₀,h₂]
  ring

theorem projected {f : Ω → ℝ} {L : V → Ω → ℝ} {k : V}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hL : ∀ w, Integrable (L w) μ) (hL2 : ∀ w, Integrable (fun x => (L w x)^2) μ)
    (hfl : ∀ w, Integrable (fun x => f x * L w x) μ)
    (h₀ : ∀ w, (∫ x, L w x ∂μ)=0) (h₂ : ∀ w, (∫ x, (L w x)^2 ∂μ)=‖w‖^2)
    (hk : ∀ w, (∫ x, f x * L w x ∂μ)=⟪k,w⟫) (m d : ℝ) (u : V) :
    let p := ∫ x, f x ∂μ
    sin d^2 + (∫ x, (f x-m-L (cos d • u) x)^2 ∂μ) =
      regret m p k d u + (∫ x, (f x-p-L k x)^2 ∂μ) ∧
    regret m p k d u ≤ sin d^2 + (∫ x, (f x-m-L (cos d • u) x)^2 ∂μ) := by
  intro p
  have h : sin d^2 + (∫ x, (f x-m-L (cos d • u) x)^2 ∂μ) =
      regret m p k d u + (∫ x, (f x-p-L k x)^2 ∂μ) := by
    have hr := fun w a => marginal_sq w a hf hf2 (hL w) (hL2 w) (hfl w) (h₀ w) (h₂ w)
    unfold regret p
    rw [hr,hr,hk,hk,real_inner_self_eq_norm_sq,norm_sub_sq_real]
    ring
  exact ⟨h,by rw [h]; exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)⟩
end Projection

/- One-fourth power width. δ=w⁴ and w≤1. No post-read side information. -/
theorem cosine_scale {x : ℝ} (hx : |x|≤1) :
    x^2/4 ≤ 1-cos x ∧ 1-cos x ≤ 3*x^2/5 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (cos_bound hx)
  have hh : |x|^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hk : |x|^4≤x^2 := by
    rw [show (4:ℕ)=2+2 by rfl,pow_add,←sq_abs x]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans (le_of_eq (mul_one _))
  constructor <;> linarith only [h₁,h₂,hk,sq_nonneg x]

theorem sin_diff (x z : ℝ) :
    sin (x-z)^2 - sin z^2 = sin x*sin (x-2*z) := by
  rw [show x=(x-z)+z by ring,
    show x-z+z-2*z=(x-z)-z by ring,show x-z+z-z=x-z by ring,
    sin_add,sin_sub (x-z)]
  linear_combination sin z ^ 2 * sin_sq_add_cos_sq (x-z) -
    sin (x-z)^2 * sin_sq_add_cos_sq z

theorem recenter {x z : ℝ} (hx : |x|≤π/2) (hz : 2*|z|≤|x|) :
    sin (-z)^2 ≤ sin (x-z)^2 := by
  rw [sin_neg,neg_sq,← sub_nonneg,sin_diff]
  obtain ⟨hs,ht⟩ := abs_le.mp hx
  have hu := le_abs_self z
  have hv := neg_le_abs z
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hz
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith [pi_pos]))
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · rw [abs_of_nonpos h] at hz
    exact mul_nonneg_of_nonpos_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [pi_pos]))
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

def tap (w x : ℝ) := if |x|≤2*w/3 then x else 0

theorem retune {x z w : ℝ} (hx : |x|≤π/2) (hz : |z|≤w/3) :
    |tap w x-z|≤w ∧ sin (tap w x-z)^2 ≤ sin (x-z)^2 := by
  unfold tap
  split
  · next h =>
    exact ⟨(abs_sub _ _).trans (by linarith),le_rfl⟩
  · next h =>
    rw [zero_sub,abs_neg]
    exact ⟨by linarith [abs_nonneg z],recenter hx (by linarith)⟩

theorem deploy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : ‖u‖=1) (hv : ‖v‖=1)
    {m p x z w ε : ℝ} (hx : |x|≤π/2) (hz : |z|≤w/3) (hw : w≤1)
    (hc : (m-p)^2+sin (x-z)^2≤ε) (hn : ‖u-v‖≤w^2/2) :
    regret m p v (tap w x-z) u ≤ ε+w^4 := by
  obtain ⟨hd,hs⟩ := retune hx hz
  let y := tap w x-z
  have hy : y^2≤w^2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have hh : (1-cos y)^2≤(3*w^2/5)^2 :=
    pow_le_pow_left₀ (by linarith only [cos_le_one y])
      ((cosine_scale (hd.trans hw)).2.trans (by linarith only [hy])) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h₂ := mul_le_mul_of_nonneg_right (cos_le_one y) (sq_nonneg ‖u-v‖)
  rw [gain_step hu hv]
  unfold y at hh h₂
  linarith only [hc,hs,hh,h₁,h₂,sq_nonneg (w^2)]


section Lower
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem two_forbidden {u v : V} {m p d b ε δ : ℝ} {k : V}
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (sat : m^2+sin b^2=ε) (hb : sin b^2≤1/4) (hd : δ≤1/4)
    (far : 9*δ < ‖u-v‖^2)
    (h₁ : regret m p k (d+b) u ≤ ε+δ)
    (h₂ : regret (-m) p k (d-b) v ≤ ε+δ) : False := by
  have h := pair_bound hu hv h₁ h₂
  dsimp only at h
  rw [show (m- -m)/2 = m by ring] at h
  rcases le_total (sin b^2*(‖u-v‖^2/4)) (cos b^2*(1-‖u-v‖^2/4)) with hx | hx
  · rw [max_eq_left hx] at h
    have hk : 3/4≤cos b^2 := by linarith [sin_sq_add_cos_sq b]
    linarith only [sat,h,far,sin_sq_add_cos_sq b,sq_nonneg ‖u-v‖,
      mul_le_mul_of_nonneg_right hk (sq_nonneg ‖u-v‖)]
  · rw [max_eq_right hx] at h
    linarith only [sat,h,hb,hd,mul_le_mul_of_nonneg_left (separation hu hv).2 (sq_nonneg (sin b))]

def penalty (X Y p m c s : ℝ) := p^2-2*m*p+(X-c)^2+2*Y*s

theorem per_point {u k : V} (hu : ‖u‖=1) {m p ε d D : ℝ}
    (h : m^2+sin d^2=ε) :
    ε+penalty (⟪k,u⟫*cos D) (⟪k,u⟫*sin D) p m (cos d) (sin d)
      ≤ regret m p k (D+d) u := by
  have h₁ := sq_nonneg ‖k-⟪k,u⟫ • u‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (le_of_eq (cos_sq' D)) (sq_nonneg ⟪k,u⟫)
  rw [expand hu,cos_add]
  unfold penalty
  linarith only [h,h₁,h₂,sin_sq_add_cos_sq d,sq_nonneg (⟪k,u⟫*sin D)]
end Lower

theorem mix_identity (X Y p m n c d s t w : ℝ) :
    w*penalty X Y p m c s+(1-w)*penalty X Y p n d t =
      penalty X Y p (w*m+(1-w)*n) (w*c+(1-w)*d) (w*s+(1-w)*t)
        +w*(1-w)*(c-d)^2 := by
  unfold penalty; ring

theorem mix_le {X Y p m n c d s t w δ : ℝ} (hw : 0≤w) (hw' : w≤1)
    (h₁ : penalty X Y p m c s≤δ) (h₂ : penalty X Y p n d t≤δ) :
    penalty X Y p (w*m+(1-w)*n) (w*c+(1-w)*d) (w*s+(1-w)*t)
      +w*(1-w)*(c-d)^2 ≤ δ := by
  rw [←mix_identity]
  linarith only [mul_le_mul_of_nonneg_left h₁ hw,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hw')]

theorem outer_mix {d e m n r c : ℝ} (hd : 0<sin d) (he : sin e<0)
    (h₁ : -r≤m) (h₂ : m≤ -r/2) (h₃ : -r≤n) (h₄ : n≤ -r/2)
    (hc : cos d≤c) (hc' : cos e≤c) :
    ∃ w, 0≤w ∧ w≤1 ∧ w*sin d+(1-w)*sin e=0 ∧
      -r≤w*m+(1-w)*n ∧ w*m+(1-w)*n≤ -r/2 ∧ w*cos d+(1-w)*cos e≤c := by
  let w := -sin e/(sin d-sin e)
  have hp : 0<sin d-sin e := by linarith
  have h : 0≤w := div_nonneg (by linarith) hp.le
  have k : w≤1 := (div_le_iff₀ hp).mpr (by linarith)
  have j : 0≤1-w := sub_nonneg.mpr k
  refine ⟨w,h,k,?_,?_,?_,?_⟩
  · unfold w;field_simp;ring
  · linarith only [mul_le_mul_of_nonneg_left h₁ h,mul_le_mul_of_nonneg_left h₃ j]
  · linarith only [mul_le_mul_of_nonneg_left h₂ h,mul_le_mul_of_nonneg_left h₄ j]
  · linarith only [mul_le_mul_of_nonneg_left hc h,mul_le_mul_of_nonneg_left hc' j]

theorem center_mix {r m : ℝ} (hr : 0<r) (h₁ : -r≤m) (h₂ : m≤ -r/2) :
    ∃ w, 1/3≤w ∧ w≤1/2 ∧ w*r+(1-w)*m=0 ∧ 2/9≤w*(1-w) := by
  let w := -m/(r-m)
  have h : 0<r-m := by linarith
  have hl : 1/3≤w := (le_div_iff₀ h).mpr (by linarith)
  have hu : w≤1/2 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨w,hl,hu,?_,?_⟩
  · unfold w;field_simp;ring
  · nlinarith

theorem three_forbidden {X Y p m n r d e z : ℝ}
    (hr : 0<r) (hz : 0<z) (hd : 0<sin d) (he : sin e<0)
    (h₁ : -r≤m) (h₂ : m≤ -r/2) (h₃ : -r≤n) (h₄ : n≤ -r/2)
    (hd₁ : 3*z≤|d|) (hd₂ : |d|≤1) (he₁ : 3*z≤|e|) (he₂ : |e|≤1)
    (left : penalty X Y p m (cos d) (sin d)≤z^4)
    (mid : penalty X Y p r 1 0≤z^4)
    (right : penalty X Y p n (cos e) (sin e)≤z^4) : False := by
  have hc : cos d≤1-9*z^2/4 := by
    have h := pow_le_pow_left₀ (show 0≤3*z by positivity) hd₁ 2
    rw [sq_abs] at h
    linarith only [h,(cosine_scale hd₂).1]
  have hc' : cos e≤1-9*z^2/4 := by
    have h := pow_le_pow_left₀ (show 0≤3*z by positivity) he₁ 2
    rw [sq_abs] at h
    linarith only [h,(cosine_scale he₂).1]
  obtain ⟨w,hw₀,hw₁,hs,hb,ht,hc₁⟩ := outer_mix hd he h₁ h₂ h₃ h₄ hc hc'
  let v := w*cos d+(1-w)*cos e
  have hv : penalty X Y p (w*m+(1-w)*n) v 0≤z^4 := by
    have h := mix_le hw₀ hw₁ left right
    rw [hs] at h
    unfold v
    exact le_trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg hw₀ (sub_nonneg.mpr hw₁)) (sq_nonneg _))) h
  obtain ⟨t,ht₀,ht₁,hz',hl⟩ := center_mix hr hb ht
  have hu := mix_le (by linarith : 0≤t) (by linarith : t≤1) mid hv
  rw [hz',mul_zero,mul_zero,zero_add] at hu
  have hn : 0 ≤ penalty X Y p 0 (t*1+(1-t)*v) 0 := by
    unfold penalty; nlinarith [sq_nonneg (X-(t*1+(1-t)*v))]
  have hh : 9*z^2/4≤1-v := by unfold v; linarith
  have hk := pow_le_pow_left₀ (show 0≤9*z^2/4 by positivity) hh 2
  linarith only [hu,hn,mul_le_mul_of_nonneg_right hl (sq_nonneg (1-v)),hk,
    show 0<z^4 by positivity]


theorem three_regrets {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u k : V} (hu : ‖u‖=1) {p m n r D d e z : ℝ}
    (hr : 0<r) (hz : 0<z) (hd : 0<sin d) (he : sin e<0)
    (h₁ : -r≤m) (h₂ : m≤ -r/2) (h₃ : -r≤n) (h₄ : n≤ -r/2)
    (hd₁ : 3*z≤|d|) (hd₂ : |d|≤1) (he₁ : 3*z≤|e|) (he₂ : |e|≤1)
    (hf : m^2+sin d^2=r^2) (hf' : n^2+sin e^2=r^2)
    (left : regret m p k (D+d) u≤r^2+z^4)
    (mid : regret r p k D u≤r^2+z^4)
    (right : regret n p k (D+e) u≤r^2+z^4) : False := by
  apply three_forbidden (p:=p) (X:=⟪k,u⟫*cos D) (Y:=⟪k,u⟫*sin D)
    hr hz hd he h₁ h₂ h₃ h₄ hd₁ hd₂ he₁ he₂
  · linarith only [left,per_point (k:=k) (p:=p) (D:=D) hu hf]
  · have hm := per_point (k:=k) (p:=p) (D:=D) hu
      (show r^2+sin 0^2=r^2 by simp)
    rw [cos_zero,sin_zero,add_zero] at hm
    linarith only [mid,hm]
  · linarith only [right,per_point (k:=k) (p:=p) (D:=D) hu hf']

/- Exact distance-product cardinal interpolation. The d_i are squared
   distances to finitely many distinct sites in any Euclidean embedding. -/
section Interpolation
variable {I : Type*} [Fintype I] [DecidableEq I]

def weight (d : I → ℝ) (i : I) := ∏ j ∈ Finset.univ.erase i, d j
def blend (d v : I → ℝ) := (∑ i, weight d i * v i) / (∑ i, weight d i)

theorem nonnegative {d : I → ℝ} (h : ∀ i, 0≤d i) (i : I) :
    0≤weight d i :=
  Finset.prod_nonneg fun j _ => h j

theorem single {d : I → ℝ} {i : I} (h : d i=0) (v : I → ℝ) :
    (∑ j, weight d j * v j)=weight d i*v i := by
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    have hw : weight d j=0 := Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ i⟩) h
    rw [hw,zero_mul]
  · simp

theorem positive [Nonempty I] {d : I → ℝ}
    (h : ∀ i, 0≤d i) (hu : ∀ i j, d i=0 → d j=0 → i=j) :
    0<∑ i, weight d i := by
  apply Finset.sum_pos' (fun i _ => nonnegative h i)
  by_cases h₀ : ∃ i, d i=0
  · obtain ⟨i,hi⟩ := h₀
    refine ⟨i,Finset.mem_univ _, Finset.prod_pos ?_⟩
    intro j hj
    exact lt_of_le_of_ne (h _) (fun he => (Finset.mem_erase.mp hj).1 (hu _ _ he.symm hi))
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i,Finset.mem_univ _, Finset.prod_pos fun j _ =>
      lt_of_le_of_ne (h _) (fun he => h₀ ⟨j,he.symm⟩)⟩

theorem exact_node {d : I → ℝ} {i : I} (h : d i=0) (hs : 0<∑ j, weight d j) (v : I → ℝ) :
    blend d v = v i := by
  have hu := single h (fun _ => 1)
  simp only [mul_one] at hu
  unfold blend
  rw [div_eq_iff hs.ne',single h,hu,mul_comm]

theorem bounded {d v : I → ℝ} {L H : ℝ}
    (h : ∀ i, 0≤d i) (hs : 0<∑ j, weight d j) (hv : ∀ i, L≤v i ∧ v i≤H) :
    L≤blend d v ∧ blend d v≤H := by
  unfold blend
  rw [le_div_iff₀ hs,div_le_iff₀ hs,mul_comm L,mul_comm H,
    Finset.sum_mul,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).1 (nonnegative h i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (nonnegative h i)⟩
end Interpolation

theorem uniform_cert {v x ε : ℝ} (hv : |v|≤1) (h : sin x^2≤ε) :
    (√(ε-sin x^2)*v)^2+sin x^2≤ε := by
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr h)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,one_pow] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

theorem labels {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] (f : I → J → K)
    (hp : ∀ i i' x y, f i x=f i' y → i=i')
    (ht : ∀ i x y z, x≠y → x≠z → y≠z → f i x=f i y → f i y=f i z → False) :
    Fintype.card I*((Fintype.card J+1)/2)≤Fintype.card K := by
  let U := fun i => Finset.univ.image (f i)
  have h : ∀ i, (Fintype.card J+1)/2≤(U i).card := by
    intro i
    have hc : Set.MapsTo (f i) (↑(Finset.univ : Finset J)) (↑(U i)) :=
      fun x hx => Finset.mem_image_of_mem _ hx
    have hh := Finset.card_eq_sum_card_fiberwise hc
    have hh' : ∀ k ∈ U i, (Finset.univ.filter (fun x => f i x = k)).card ≤ 2 := by
      intro k _
      by_contra! hn
      obtain ⟨x,y,z,hx,hy,hz,hn₁,hn₂,hn₃⟩ := Finset.two_lt_card_iff.mp hn
      have he := (Finset.mem_filter.mp hy).2
      exact ht i x y z hn₁ hn₂ hn₃ (((Finset.mem_filter.mp hx).2).trans he.symm)
        (he.trans (Finset.mem_filter.mp hz).2.symm)
    have h₁ := Finset.sum_le_card_nsmul _ _ _ hh'
    rw [←hh,Finset.card_univ,smul_eq_mul] at h₁
    omega
  have hg : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint U := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro k hi hj
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hj
    exact hn (hp i j x y (hx.trans hy.symm))
  have hh := Finset.card_le_univ (Finset.univ.biUnion U)
  rw [Finset.card_biUnion hg] at hh
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using he.trans hh


/- Restricting to the forcing grid yields a matching execution program:
   any pair within a fixed frame is executable at the original C budget. -/
theorem pair_cert {m n p D b ε : ℝ} (hb : 0≤cos (2*b))
    (h₁ : (m-p)^2+sin (D+b)^2≤ε)
    (h₂ : (n-p)^2+sin (D-b)^2≤ε) :
    ((m-n)/2)^2+sin b^2≤ε := by
  have he (x : ℝ) : sin x^2=(1-cos (2*x))/2 := by rw [sin_sq,cos_two_mul];ring
  have hs : (sin (D+b)^2+sin (D-b)^2)/2 = sin b^2 + sin D^2*cos (2*b) := by
    rw [he,he,he,he,mul_add,mul_sub,cos_add,cos_sub];ring
  linarith only [h₁,h₂,hs,sq_nonneg (m+n-2*p),mul_nonneg (sq_nonneg (sin D)) hb]

theorem grid_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : V) {m n p D b ε : ℝ} (hb : 0≤cos (2*b))
    (h₁ : (m-p)^2+sin (D+b)^2≤ε)
    (h₂ : (n-p)^2+sin (D-b)^2≤ε) :
    regret m ((m+n)/2) (cos b • u) b u≤ε ∧
      regret n ((m+n)/2) (cos b • u) (-b) u≤ε := by
  have h := pair_cert hb h₁ h₂
  unfold regret
  rw [cos_neg,sin_neg,sub_self,norm_zero];constructor <;> linarith

end GaugeTransfer
end
#print axioms GaugeTransfer.expand
#print axioms GaugeTransfer.mean_identity
#print axioms GaugeTransfer.effective_gain
#print axioms GaugeTransfer.separation
#print axioms GaugeTransfer.pair_bound
#print axioms GaugeTransfer.gain_step
#print axioms GaugeTransfer.marginal_sq
#print axioms GaugeTransfer.projected
#print axioms GaugeTransfer.cosine_scale
#print axioms GaugeTransfer.sin_diff
#print axioms GaugeTransfer.recenter
#print axioms GaugeTransfer.retune
#print axioms GaugeTransfer.deploy
#print axioms GaugeTransfer.two_forbidden
#print axioms GaugeTransfer.per_point
#print axioms GaugeTransfer.mix_identity
#print axioms GaugeTransfer.mix_le
#print axioms GaugeTransfer.outer_mix
#print axioms GaugeTransfer.center_mix
#print axioms GaugeTransfer.three_forbidden
#print axioms GaugeTransfer.three_regrets
#print axioms GaugeTransfer.nonnegative
#print axioms GaugeTransfer.single
#print axioms GaugeTransfer.positive
#print axioms GaugeTransfer.exact_node
#print axioms GaugeTransfer.bounded
#print axioms GaugeTransfer.uniform_cert
#print axioms GaugeTransfer.labels
#print axioms GaugeTransfer.pair_cert
#print axioms GaugeTransfer.grid_pair
