import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace GeometryKinetics

theorem detailedBalance (p k : ℝ) : (1-p)*(k*p)=p*(k*(1-p)) := by ring
theorem observedFlux (p q k : ℝ) : (1-q)*(k*p)-q*(k*(1-p))=k*(p-q) := by ring

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def eigX (p : ℝ) (x _y : Bool) : ℝ := bit x-p
noncomputable def eigY (_x y : Bool) : ℝ := bit y-1/2
noncomputable def eigXY (p : ℝ) (x y : Bool) : ℝ := eigX p x y*eigY x y
noncomputable def G (p k m : ℝ) (f : Bool → Bool → ℝ) (x y : Bool) : ℝ :=
    k * (if x then 1-p else p) * (f (!x) y-f x y) +
    m/2 * (f x (!y)-f x y)

theorem eigenX (p k m : ℝ) (x y : Bool) :
    G p k m (eigX p) x y = -k * eigX p x y := by
  cases x <;> cases y <;> simp [G,eigX,bit] <;> ring

theorem eigenY (p k m : ℝ) (x y : Bool) :
    G p k m eigY x y = -m * eigY x y := by
  cases x <;> cases y <;> simp [G,eigY,bit] <;> ring

theorem eigenXY (p k m : ℝ) (x y : Bool) :
    G p k m (eigXY p) x y = -(k+m) * eigXY p x y := by
  cases x <;> cases y <;> simp [G,eigXY,eigX,eigY,bit] <;> ring

theorem midActivity (a b : ℝ) :
    2*a*(1/2:ℝ)*(1-1/2)+b/2 = 2*b*(1/2:ℝ)*(1-1/2)+a/2 := by ring

theorem scoreVariance (p : ℝ) (h0 : 0<p) (h1 : p<1) :
    p*(1/p)^2 + (1-p)*(-1/(1-p))^2 = 1/(p*(1-p)) := by
  have h' : 1-p≠0 := by linarith
  field_simp [h0.ne',h']
  ring

theorem scoreSlopeBounds (r : ℝ) (hl : 1/8≤r) (hh : r≤7/8) :
    4 ≤ 1/(r*(1-r)) ∧ 1/(r*(1-r)) ≤ (64/7:ℝ) := by
  have d : 0<r*(1-r) := mul_pos (by linarith) (by linarith)
  constructor
  · apply (le_div_iff₀ d).2
    nlinarith [sq_nonneg (r-1/2)]
  · apply (div_le_iff₀ d).2
    nlinarith [mul_nonneg (show 0≤r-1/8 by linarith) (show 0≤7/8-r by linarith)]

noncomputable def logit (r : ℝ) := Real.log r - Real.log (1-r)

theorem logitHasDeriv (r : ℝ) (h0 : 0<r) (h1 : r<1) :
    HasDerivAt logit (1/(r*(1-r))) r := by
  have h' : 1-r≠0 := by linarith
  have hd : HasDerivAt (fun t : ℝ => 1-t) (-1) r := by
    simpa using ((hasDerivAt_id r).const_sub (1:ℝ))
  have h := (Real.hasDerivAt_log h0.ne').sub ((Real.hasDerivAt_log h').comp r hd)
  convert h using 1
  · rfl
  · field_simp [h0.ne',h']
    ring

theorem reachFraction (k D : ℝ) :
    ((3/4:ℝ)≤7/8-(5/8)*Real.exp (-k*D)) ↔ Real.log 5≤k*D := by
  have ht : (1/5:ℝ) = Real.exp (-Real.log 5) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<5)]
    norm_num
  have hh : ((3/4:ℝ)≤7/8-(5/8)*Real.exp (-k*D)) ↔ Real.exp (-k*D)≤(1/5:ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hh,ht,Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem fixedMaxHits (k D : ℝ) (h : k*D=Real.log 5) :
    (7/8:ℝ)-(5/8)*Real.exp (-k*D)=3/4 := by
  rw [neg_mul,h,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<5)]
  norm_num

theorem linearAdmissible (q k D : ℝ) (hk : 0<k) (hd : 0<D)
    (h : 4≤k*D) (hq₀ : 1/4≤q) (hq₁ : q≤3/4) :
    (1/8:ℝ)≤q+(1/2)/(k*D) ∧ q+(1/2)/(k*D)≤7/8 := by
  have kd := mul_pos hk hd
  have z : (0:ℝ)≤(1/2)/(k*D) := by positivity
  have u : (1/2)/(k*D)≤(1/8:ℝ) := (div_le_iff₀ kd).2 (by linarith)
  constructor <;> linarith

theorem secantFlux (k r s : ℝ) (hk : 0≤k) (h₀ : 4≤s) (h₁ : s≤64/7) :
    4*k*r*r ≤ k*r*(s*r) ∧ k*r*(s*r) ≤ (64/7)*k*r*r := by
  have h : 0≤k*r^2 := mul_nonneg hk (sq_nonneg r)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h₀ h]
  · nlinarith [mul_le_mul_of_nonneg_right h₁ h]

theorem separation (a b D slow fast : ℝ) (ha : 0<a) (hb : 0<b) (hd : 0<D)
    (hl : 1/(b*D)≤slow) (hu : fast≤(16/7)/(a*D)) :
    (7/16)*(a/b)*fast ≤ slow := by
  have hm : 0≤(7/16:ℝ)*(a/b) := by positivity
  apply (mul_le_mul_of_nonneg_left hu hm).trans
  convert hl using 1
  field_simp

theorem sampleRatio : (175/4:ℝ)*((16/7)/(100*4)) = 1/(1*4) := by norm_num

theorem eraseCopy (x : Bool) : xor x x = false := by cases x <;> decide

end GeometryKinetics
#print axioms GeometryKinetics.detailedBalance
#print axioms GeometryKinetics.observedFlux
#print axioms GeometryKinetics.eigenX
#print axioms GeometryKinetics.eigenY
#print axioms GeometryKinetics.eigenXY
#print axioms GeometryKinetics.midActivity
#print axioms GeometryKinetics.scoreVariance
#print axioms GeometryKinetics.scoreSlopeBounds
#print axioms GeometryKinetics.logitHasDeriv
#print axioms GeometryKinetics.reachFraction
#print axioms GeometryKinetics.fixedMaxHits
#print axioms GeometryKinetics.linearAdmissible
#print axioms GeometryKinetics.secantFlux
#print axioms GeometryKinetics.separation
#print axioms GeometryKinetics.sampleRatio
#print axioms GeometryKinetics.eraseCopy
