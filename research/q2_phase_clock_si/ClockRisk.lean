import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

namespace Q2PhaseClock

noncomputable def secRisk (K eta h : ℝ) := K*h/2+eta/h
noncomputable def sideRisk (K eta h : ℝ) := K*h/2+2*eta/h

theorem symmetric_estimate_bound (K eta h v bp bm ep em : ℝ) (hh : 0<h)
    (hb : |bp|≤K*h^2/2) (hm : |bm|≤K*h^2/2)
    (he : |ep|≤eta) (hf : |em|≤eta) :
    |((v*h+bp+ep)-(-v*h+bm+em))/(2*h)-v|≤secRisk K eta h := by
  have hp : 0<2*h := by linarith
  have h0 : ((v*h+bp+ep)-(-v*h+bm+em))/(2*h)-v=(bp-bm+ep-em)/(2*h) := by
    field_simp [ne_of_gt hh]; ring
  rw [h0,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have H : secRisk K eta h*(2*h)=K*h^2+2*eta := by unfold secRisk; field_simp [ne_of_gt hh]
  rw [H]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1,(abs_le.mp hm).2,(abs_le.mp he).1,(abs_le.mp hf).2],
    by linarith [(abs_le.mp hb).2,(abs_le.mp hm).1,(abs_le.mp he).2,(abs_le.mp hf).1]⟩

theorem one_sided_estimate_bound (K eta h v b e0 e1 : ℝ) (hh : 0<h)
    (hb : |b|≤K*h^2/2) (he : |e0|≤eta) (hf : |e1|≤eta) :
    |((v*h+b+e1)-e0)/h-v|≤sideRisk K eta h := by
  have h0 : ((v*h+b+e1)-e0)/h-v=(b+e1-e0)/h := by
    field_simp [ne_of_gt hh]; ring
  rw [h0,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  have H : sideRisk K eta h*h=K*h^2/2+2*eta := by unfold sideRisk; field_simp [ne_of_gt hh]
  rw [H]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1,(abs_le.mp he).2,(abs_le.mp hf).1],
    by linarith [(abs_le.mp hb).2,(abs_le.mp he).1,(abs_le.mp hf).2]⟩

noncomputable def optH (K eta L : ℝ) := min L (Real.sqrt (2*eta/K))

theorem optimal_tap_properties (K eta L : ℝ) (hK : 0<K) (hη : 0<eta) (hL : 0<L) :
    0<optH K eta L ∧ optH K eta L≤L ∧ K*(optH K eta L)^2≤2*eta ∧
    (optH K eta L=L ∨ K*(optH K eta L)^2=2*eta) := by
  have hz : 0<2*eta/K := div_pos (by linarith) hK
  have hx : 0<Real.sqrt (2*eta/K) := Real.sqrt_pos.2 hz
  have q : K*(Real.sqrt (2*eta/K))^2=2*eta := by
    rw [Real.sq_sqrt hz.le]
    field_simp
  unfold optH
  refine ⟨lt_min hL hx,min_le_left _ _,?_,?_⟩
  · have H : 0≤min L (Real.sqrt (2*eta/K)) := (lt_min hL hx).le
    have M := min_le_right L (Real.sqrt (2*eta/K))
    have e : (min L (Real.sqrt (2*eta/K)))^2≤(Real.sqrt (2*eta/K))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr M) (show 0≤Real.sqrt (2*eta/K)+min L (Real.sqrt (2*eta/K)) by linarith)]
    exact (mul_le_mul_of_nonneg_left e hK.le).trans_eq q
  · rcases le_total L (Real.sqrt (2*eta/K)) with h|h
    · left; exact min_eq_left h
    · right; rw [min_eq_right h,q]

theorem optimized_secRisk (K eta L g : ℝ) (hK : 0<K) (he : 0<eta)
    (hL : 0<L) (hg : 0<g) (hgL : g≤L) :
    secRisk K eta (optH K eta L)≤secRisk K eta g := by
  let h := optH K eta L
  obtain ⟨hh,hlim,bb,branch⟩ := optimal_tap_properties K eta L hK he hL
  change 0<h at hh
  change K*h^2≤2*eta at bb
  change h=L ∨ K*h^2=2*eta at branch
  have e : secRisk K eta g-secRisk K eta h=(g-h)*(K/2-eta/(g*h)) := by
    unfold secRisk; field_simp [ne_of_gt hh,ne_of_gt hg]; ring
  have H : 0<g*h := mul_pos hg hh
  have F : 0≤(g-h)*(K/2-eta/(g*h)) := by
    rcases branch with hl|hx
    · have l : g≤h := hl ▸ hgL
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
      apply sub_nonpos.mpr
      rw [le_div_iff₀ H]
      nlinarith [mul_nonneg hK.le (mul_nonneg hh.le (sub_nonneg.mpr l))]
    · have eq : (g-h)*(K/2-eta/(g*h))=K*(g-h)^2/(2*g) := by
        have hxy : eta=K*h^2/2 := by linarith
        rw [hxy]
        field_simp [ne_of_gt hh,ne_of_gt hg]
      rw [eq]
      exact div_nonneg (mul_nonneg hK.le (sq_nonneg _)) (by linarith)
  change secRisk K eta h≤secRisk K eta g
  linarith

theorem extremizer_parameters (K eta L : ℝ) (hK : 0<K) (he : 0<eta) (hL : 0<L) :
    let h := optH K eta L
    let r := secRisk K eta h
    0<h ∧ h≤L ∧ K*h≤r ∧ r*h-K*h^2/2=eta ∧ (h=L ∨ r=K*h) := by
  dsimp only
  obtain ⟨hh, hl, h, H⟩ := optimal_tap_properties K eta L hK he hL
  have I : secRisk K eta (optH K eta L)*optH K eta L=K*(optH K eta L)^2/2+eta := by
    unfold secRisk; field_simp [ne_of_gt hh]
  refine ⟨hh,hl,?_,by linarith,?_⟩
  · apply le_of_mul_le_mul_right _ hh
    nlinarith
  · rcases H with p|p
    · exact Or.inl p
    · apply Or.inr
      apply mul_right_cancel₀ (ne_of_gt hh)
      nlinarith

theorem reciprocal_midpoint_amplitude (l a b v r : ℝ) (hl : 0<l) (ha : l≤a)
    (hv : a≤v ∧ v≤b) (hr : 0≤r) (hab : b-a≤2*r) :
    |1/v-(1/a+1/b)/2|≤r/(l*(l+2*r)) := by
  have hp : 0<a := hl.trans_le ha
  have hb : 0<b := hp.trans_le (hv.1.trans hv.2)
  have h1 := one_div_le_one_div_of_le hp hv.1
  have h0 := one_div_le_one_div_of_le (hp.trans_le hv.1) hv.2
  have bound : (1/a-1/b)/2≤r/(l*(l+2*r)) := by
    have q : 1/b≥1/(a+2*r) := one_div_le_one_div_of_le hb (by linarith)
    have HS : (1/a-1/(a+2*r))/2=r/(a*(a+2*r)) := by
      field_simp [ne_of_gt hp,ne_of_gt (show 0<a+2*r by linarith)]
      ring
    have hpp : 0≤a*(a+2*r) := by positivity
    have hqq : 0<l*(l+2*r) := by positivity
    have denom : l*(l+2*r)≤a*(a+2*r) := mul_le_mul ha (by linarith) (by linarith) hp.le
    have hden : r/(a*(a+2*r))≤r/(l*(l+2*r)) := div_le_div_of_nonneg_left hr hqq denom
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem hz_extremal_half_gap (l r : ℝ) (hl : 0<l) (hr : 0≤r) :
    (1/l-1/(l+2*r))/2=r/(l*(l+2*r)) := by
  field_simp [ne_of_gt hl,ne_of_gt (show 0<l+2*r by linarith)]
  ring

theorem no_answer_better_than_half (a b y r : ℝ) (h : 2*r < a-b) :
    r < |a-y| ∨ r < |b-y| := by
  by_contra! e
  have A := abs_le.mp e.1
  have B := abs_le.mp e.2
  linarith [A.2,B.1]

theorem one_sided_cost_strict (K eta L h : ℝ) (hK : 0<K) (hη : 0<eta)
    (hL : 0<L) (hh : 0<h) (hlim : h≤L) :
    secRisk K eta (optH K eta L)<sideRisk K eta h := by
  have c := optimized_secRisk K eta L h hK hη hL hh hlim
  have e : 0<eta/h := div_pos hη hh
  have hSide : sideRisk K eta h=secRisk K eta h+eta/h := by
    unfold secRisk sideRisk
    field_simp [ne_of_gt hh]
    ring
  rw [hSide]
  linarith

#print axioms symmetric_estimate_bound
#print axioms one_sided_estimate_bound
#print axioms optimal_tap_properties
#print axioms optimized_secRisk
#print axioms extremizer_parameters
#print axioms reciprocal_midpoint_amplitude
#print axioms hz_extremal_half_gap
#print axioms no_answer_better_than_half
#print axioms one_sided_cost_strict
end Q2PhaseClock
