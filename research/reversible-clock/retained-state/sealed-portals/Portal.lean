import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace SealedPortal

theorem group_work {ι : Type*} (S : Finset ι) (w t : ι → ℝ)
    (T W : ℝ) (hT : 0<T) (h : ∀ i ∈ S, 0<t i)
    (hwt : ∑ i ∈ S,w i=W) (htt : ∑ i ∈ S,t i=T) :
    W^2/T ≤ ∑ i ∈ S,(w i)^2/t i := by
  let r := W/T
  have hs (i : ι) (hi : i∈S) : 2*r*w i ≤ (w i)^2/t i + r^2*t i := by
    apply (le_of_mul_le_mul_right ?_ (h i hi))
    have hh := sq_nonneg (w i-r*t i)
    have id : ((w i)^2/t i+r^2*t i)*t i=(w i)^2+r^2*(t i)^2 := by
      field_simp [ne_of_gt (h i hi)]
    rw [id]
    nlinarith only [hh]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hwt,htt] at hsum
  have hh : 2*r*W-r^2*T=W^2/T := by
    dsimp [r]; field_simp; ring
  rw [← hh]
  linarith

theorem group_attains {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (T W : ℝ) (hW : W≠0) (hT : T≠0)
    (hw : ∀ i ∈ S,w i≠0) (h : ∑ i ∈ S, w i=W) :
    (∑ i ∈ S, (w i)^2/(T*w i/W))=W^2/T := by
  have hh : (∑ i ∈ S,(w i)^2/(T*w i/W)) =
      ∑ i ∈ S,(W/T)*w i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hw i hi]
  rw [hh,← Finset.mul_sum,h]
  ring

theorem extend_rounded_group (u U w next q Q : ℝ)
    (hu : u ≤ U) (hU : U ≤ Q*u) (hq : 0≤q) (hQ : 1≤Q)
    (hw : 0≤w) (hl : U+w≤next) (hh : next≤q*(U+w)) :
    u+w≤next ∧ next≤q*Q*(u+w) := by
  constructor
  · linarith
  · have hp : U+w≤Q*(u+w) := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ) hw]
    calc
      next ≤ q*(U+w) := hh
      _ ≤ q*(Q*(u+w)) := mul_le_mul_of_nonneg_left hp hq
      _ = q*Q*(u+w) := by ring

theorem same_update (sig : Type*) (f : sig → sig) (x y : sig)
    (a b e : ℝ) (heq : x=y) (h : a≤b) :
    f x=f y ∧ a+e≤b+e := ⟨congrArg f heq,(by linarith)⟩

theorem parked_agnostic (b R base ρ : ℝ)
    (h : R≤ρ*b) (hb : 0≤base) (hρ : 1≤ρ) :
    R+base≤ρ*(b+base) := by nlinarith [mul_nonneg (sub_nonneg.mpr hρ) hb]

theorem conservative_coefficients (W Wup b bup s t f : ℝ)
    (hw : 0≤W) (hW : W≤Wup) (hb : b≤bup) (ht : 0<t) :
    W^2/t + (b+s)*t+f ≤ Wup^2/t+(bup+s)*t+f := by
  have h2 : W^2≤Wup^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hW) (show 0≤Wup+W by linarith)]
  have h3 := div_le_div_of_nonneg_right h2 (le_of_lt ht)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (le_of_lt ht)]

theorem ratio_clock (W Wup F b bup s t e eup : ℝ)
    (hF : 1≤F) (hclock : Wup^2≤F*W^2)
    (hhold : bup+s≤F*(b+s)) (hfee : eup≤e) (he : 0≤e) (ht : 0<t) :
    Wup^2/t + (bup+s)*t + eup ≤ F*(W^2/t + (b+s)*t + e) := by
  have hh := div_le_div_of_nonneg_right hclock (le_of_lt ht)
  have hm := mul_le_mul_of_nonneg_right hhold (le_of_lt ht)
  have id : (F*W^2)/t = F*(W^2/t) := by ring
  rw [id] at hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hF) he]

theorem context_add (x y e δ : ℝ) (hx : x≤(1+δ)*y) (hδ : 0≤δ) (he : 0≤e) :
    x+e≤(1+δ)*(y+e) := by nlinarith [mul_nonneg hδ he]

#print axioms group_work
#print axioms group_attains
#print axioms extend_rounded_group
#print axioms same_update
#print axioms parked_agnostic
#print axioms conservative_coefficients
#print axioms ratio_clock
#print axioms context_add
end SealedPortal
