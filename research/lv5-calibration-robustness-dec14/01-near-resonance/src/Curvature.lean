import Binary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace Near
open Real QueryFrontier

def d0 (s : ℝ) := ((1+s)*log (1+s)+(1-s)*log (1-s))/2
def d1 (s : ℝ) := (log (1+s)-log (1-s))/2

theorem cmp0 {f g f' g' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h : f 0 = g 0)
    (ha : ∀ x ∈ Set.Icc 0 t, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc 0 t, HasDerivAt g (g' x) x)
    (hc : ∀ x ∈ Set.Icc 0 t, f' x ≤ g' x) : f t ≤ g t := by
  have hm : MonotoneOn (fun x => g x - f x) (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g' x - f' x)
      (convex_Icc 0 t)
      (fun x hx => ((hb x hx).sub (ha x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((hb x (interior_subset hx)).sub (ha x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hc x (interior_subset hx)))
  have e : g 0 - f 0 ≤ g t - f t := hm ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  linarith only [e,h]

theorem d0_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt d0 (d1 x) x := by
  have a := (hasDerivAt_id' x).const_add 1
  have b := (hasDerivAt_id' x).const_sub 1
  have pa : 0 < 1+x := by linarith
  have pb : 0 < 1-x := by linarith
  have h := ((a.mul (a.log pa.ne')).add (b.mul (b.log pb.ne'))).div_const 2
  unfold d0 d1
  convert h using 1
  field_simp
  ring

theorem d1_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt d1 (1/(1-x^2)) x := by
  have a := (hasDerivAt_id' x).const_add 1
  have b := (hasDerivAt_id' x).const_sub 1
  have pa : 0 < 1+x := by linarith
  have pb : 0 < 1-x := by linarith
  have pc : 0 < 1-x^2 := by nlinarith
  have h := ((a.log pa.ne').sub (b.log pb.ne')).div_const 2
  unfold d1
  convert h using 1
  field_simp
  ring

theorem curve_low {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    s^2/2 ≤ d0 s := by
  have hl : ∀ x ∈ Set.Icc 0 s, x ≤ d1 x := by
    intro x hx
    refine cmp0 (f := fun z => z) (f' := fun _ => 1) (g' := fun z => 1/(1-z^2))
      hx.1 (by norm_num [d1]) (fun z _ => hasDerivAt_id' z)
      (fun z hz => d1_deriv hz.1 (lt_of_le_of_lt (hz.2.trans hx.2) hs')) ?_
    intro z hz
    have hz' := lt_of_le_of_lt (hz.2.trans hx.2) hs'
    have hp : 0 < 1-z^2 := by nlinarith [hz.1]
    rw [le_div_iff₀ hp]; nlinarith
  refine cmp0 (f := fun x => x^2/2) (f' := fun x => x) (g' := d1) hs
    (by norm_num [d0]) ?_ (fun x hx => d0_deriv hx.1 (lt_of_le_of_lt hx.2 hs')) hl
  intro x _
  convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
  ring

theorem curve_high {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    d0 s ≤ s^2/2 + s^4/(12*(1-s^2)) := by
  have hp : 0 < 1-s^2 := by nlinarith
  have hl : ∀ x ∈ Set.Icc 0 s, d1 x ≤ x+x^3/(3*(1-s^2)) := by
    intro x hx
    refine cmp0 (g := fun z => z+z^3/(3*(1-s^2)))
      (g' := fun z => 1+z^2/(1-s^2)) (f' := fun z => 1/(1-z^2))
      hx.1 (by norm_num [d1])
      (fun z hz => d1_deriv hz.1 (lt_of_le_of_lt (hz.2.trans hx.2) hs')) ?_ ?_
    · intro z _
      have a := hasDerivAt_id' z
      convert a.add ((a.pow 3).div_const (3*(1-s^2))) using 1
      field_simp
      ring
    · intro z hz
      have hz' := lt_of_le_of_lt (hz.2.trans hx.2) hs'
      have hz0 : 0 < 1-z^2 := by nlinarith [hz.1]
      have hh : 1-s^2 ≤ 1-z^2 := by nlinarith [hz.1,hz.2.trans hx.2]
      calc
        1/(1-z^2) = 1+z^2/(1-z^2) := by field_simp; ring
        _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hp hh) _
  refine cmp0 (g := fun x => x^2/2+x^4/(12*(1-s^2)))
    (g' := fun x => x+x^3/(3*(1-s^2))) (f' := d1) hs (by norm_num [d0])
    (fun x hx => d0_deriv hx.1 (lt_of_le_of_lt hx.2 hs')) ?_ hl
  intro x _
  have a := hasDerivAt_id' x
  convert ((a.pow 2).div_const 2).add ((a.pow 4).div_const (12*(1-s^2))) using 1
  field_simp
  ring

theorem curve_fair {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    fair ((1+s)/2) = d0 s := by
  have ha : 0 < 1+s := by linarith
  have hb : 0 < 1-s := by linarith
  rw [fair_expand, show 1-(1+s)/2 = (1-s)/2 by ring]
  simp only [d0, massTerm, log_div ha.ne' (by norm_num : (2:ℝ) ≠ 0),
    log_div hb.ne' (by norm_num : (2:ℝ) ≠ 0),
    log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one]
  ring

theorem J_fixed : 1/128 ≤ fair (9/16) ∧ fair (9/16) ≤ 7834/1000000 := by
  rw [show (9/16:ℝ) = (1+1/8)/2 by norm_num,curve_fair (by norm_num) (by norm_num)]
  constructor
  · have h := curve_low (s := 1/8) (by norm_num) (by norm_num)
    norm_num at h
    linarith only [h]
  · exact le_trans (curve_high (by norm_num) (by norm_num)) (by norm_num)

theorem tilted_witness :
    fair (321/640) + 79/800*fair (9/16) < 39/50000 := by
  rw [show (321/640:ℝ) = (1+1/320)/2 by norm_num,curve_fair (by norm_num) (by norm_num)]
  linarith only [curve_high (s := 1/320) (by norm_num) (by norm_num),J_fixed.2]

end Near

