import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Q7 controlled-dose follow-up. Lean coverage: the physical-mixture probabilities,
exact observable event identities, per-trial variance and chi-square constants,
and the peak-dose allocation inequality. Finite product measures/TV transfer
are justified separately in the notes.
-/

noncomputable section
open scoped BigOperators
namespace PrivateDose

def cp (theta : ℝ) : ℝ := 5/8-3*theta/2
def cm (theta : ℝ) : ℝ := 1/8+theta/2
def lp (theta : ℝ) : ℝ := -1/8+3*theta/2
def lm (theta : ℝ) : ℝ := 3/8-theta/2

theorem slice_valid (theta : ℝ) (hl : 1/8≤theta) (hu : theta≤3/8) :
    0<cp theta ∧ 0<cm theta ∧ 0<lp theta ∧ 0<lm theta ∧
    cp theta+cm theta+lp theta+lm theta=1 := by
  unfold cp cm lp lm
  exact ⟨by linarith,by linarith,by linarith,by linarith,by ring⟩

theorem slice_components (theta : ℝ) :
    (3/4)*lp theta+(1/4)*lm theta=theta ∧
    (1/4)*lp theta+(3/4)*lm theta=1/4 ∧
    cp theta+lp theta=1/2 ∧
    cp theta+cm theta=3/4-theta := by
  unfold lp lm cp cm
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def E (eta xi theta : ℝ) : ℝ := (1-xi)*eta*theta+xi*(1-eta)/4
def F (eta xi theta : ℝ) : ℝ := xi*eta*theta+(1-xi)*(1-eta)/4

theorem E_witness_mixture (eta xi Lplus Lminus : ℝ) :
    (1-xi)*(eta*Lplus)+xi*((1-eta)*Lminus)
      = (1-xi)*eta*Lplus+xi*(1-eta)*Lminus := by ring

theorem E_inverse_general (eta xi Lplus Lminus : ℝ)
    (h : (1-xi)*eta≠0) :
    ((1-xi)*(eta*Lplus)+xi*((1-eta)*Lminus)-xi*(1-eta)*Lminus)/((1-xi)*eta)=Lplus := by
  apply (div_eq_iff h).2
  ring

theorem probabilistic_thinning_unbiased (eta xi theta rho : ℝ) (hr : rho≠0)
    (hd : (1-xi)*eta≠0) :
    ((rho*E eta xi theta)/rho-xi*(1-eta)/4)/((1-xi)*eta)=theta := by
  rw [mul_div_cancel_left₀ _ hr]
  unfold E
  apply (div_eq_iff hd).2
  ring

theorem undisturbed_alias (xi theta theta' : ℝ) :
    E 0 xi theta=E 0 xi theta' ∧ F 0 xi theta=F 0 xi theta' := by
  simp [E,F]

theorem E_lower (eta xi theta : ℝ) (he : 0≤eta) (hE : eta≤1/2)
    (hx : 0≤xi) (hX : xi≤1/2) (ht : 1/8≤theta) :
    (eta+xi)/16 ≤ E eta xi theta := by
  have h1 : (1/2)*eta ≤ (1-xi)*eta := by
    exact mul_le_mul_of_nonneg_right (by linarith) he
  have hh : 0≤(1-xi)*eta := mul_nonneg (by linarith) he
  have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ)≤1/8)
  have h3 := mul_le_mul_of_nonneg_left ht hh
  have h4 : xi*(1/2) ≤ xi*(1-eta) := mul_le_mul_of_nonneg_left (by linarith) hx
  unfold E
  linarith

theorem EF_upper (eta xi theta : ℝ) (he : 0≤eta) (hE : eta≤1/2)
    (hx : 0≤xi) (hX : xi≤1/2) (ht : theta≤3/8) :
    E eta xi theta ≤ 1/4 ∧ F eta xi theta ≤ 1/4 := by
  have ha := mul_le_mul_of_nonneg_left ht he
  have hA : eta*theta≤1/4 := by linarith
  have hB : (1-eta)/4≤1/4 := by linarith
  have hh : 0≤1-xi := by linarith
  have a0 := mul_le_mul_of_nonneg_left hA hh
  have a1 := mul_le_mul_of_nonneg_left hA hx
  have b0 := mul_le_mul_of_nonneg_left hB hh
  have b1 := mul_le_mul_of_nonneg_left hB hx
  unfold E F
  constructor <;> linarith

theorem F_lower (eta xi theta : ℝ) (he : 0≤eta) (hE : eta≤1/2)
    (hx : 0≤xi) (hX : xi≤1/2) (ht : 0≤theta) :
    1/16 ≤ F eta xi theta := by
  have hp : 0≤xi*eta*theta := by positivity
  have h1 : (1/2)*(1/2)≤(1-xi)*(1/2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (1-xi)*(1/2)≤(1-xi)*(1-eta) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold F
  linarith

theorem E_upper_small_dose (eta xi theta : ℝ) (he : 0≤eta)
    (hx : 0≤xi) (ht : 0≤theta) (hT : theta≤3/8) :
    E eta xi theta≤(3/8)*(eta+xi) := by
  have ha := mul_le_mul_of_nonneg_left hT he
  have hb : (1-xi)*(eta*theta)≤1*(eta*theta) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hh : xi*(1-eta)≤xi*1 := mul_le_mul_of_nonneg_left (by linarith) hx
  unfold E
  linarith

def chisq (eta xi t0 t1 : ℝ) : ℝ :=
    (E eta xi t1-E eta xi t0)^2/E eta xi t0
  + (E eta xi t1-E eta xi t0)^2/(1/2-E eta xi t0)
  + (F eta xi t1-F eta xi t0)^2/F eta xi t0
  + (F eta xi t1-F eta xi t0)^2/(1/2-F eta xi t0)

theorem chi_identity (eta xi t0 t1 : ℝ) :
    chisq eta xi t0 t1 =
    (eta*(t1-t0))^2 * ((1-xi)^2*(1/E eta xi t0+1/(1/2-E eta xi t0))+
       xi^2*(1/F eta xi t0+1/(1/2-F eta xi t0))) := by
  unfold chisq
  have he : E eta xi t1-E eta xi t0 = (1-xi)*(eta*(t1-t0)) := by unfold E; ring
  have hf : F eta xi t1-F eta xi t0 = xi*(eta*(t1-t0)) := by unfold F; ring
  rw [he,hf]
  ring

theorem chi_crossover (eta xi t0 t1 : ℝ) (he : 0<eta) (hE : eta≤1/2)
    (hx : 0≤xi) (hX : xi≤1/2) (ht : 1/8≤t0) (hT : t0≤3/8) :
    chisq eta xi t0 t1 ≤ 25*eta^2*(t1-t0)^2/(eta+xi) := by
  set s := eta+xi
  have hs : 0<s := by dsimp [s]; linarith
  have hs1 : s≤1 := by dsimp [s]; linarith
  set e := E eta xi t0
  set f := F eta xi t0
  have eh : s/16≤e := E_lower eta xi t0 (le_of_lt he) hE hx hX ht
  have fh : 1/16≤f := F_lower eta xi t0 (le_of_lt he) hE hx hX (by linarith)
  have ⟨eu,fu⟩ := EF_upper eta xi t0 (le_of_lt he) hE hx hX hT
  change e≤1/4 at eu
  change f≤1/4 at fu
  have ep : 0<e := by linarith
  have fp : 0<f := by linarith
  have ea : 1/e≤16/s := (div_le_div_iff₀ ep hs).2 (by linarith)
  have eb : 1/(1/2-e)≤4 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have fa : 1/f≤16 := (div_le_iff₀ fp).2 (by linarith)
  have fb : 1/(1/2-f)≤4 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hx1 : (1-xi)^2≤1 := by nlinarith [mul_nonneg hx (show 0≤2-xi by linarith)]
  have hx2 : xi^2≤1/4 := by nlinarith [mul_nonneg (show 0≤1/2-xi by linarith)
                                                   (show 0≤1/2+xi by linarith)]
  have hh1 : (1-xi)^2*(1/e+1/(1/2-e)) ≤ 16/s+4 := by
    have ha : 0≤(1/e+1/(1/2-e)) := add_nonneg (one_div_nonneg.mpr ep.le)
      (one_div_nonneg.mpr (by linarith))
    calc
      _ ≤ 1*(1/e+1/(1/2-e)) := mul_le_mul_of_nonneg_right hx1 ha
      _ ≤ _ := by linarith
  have hh2 : xi^2*(1/f+1/(1/2-f)) ≤ 5 := by
    have ha : 0≤(1/f+1/(1/2-f)) := add_nonneg (one_div_nonneg.mpr fp.le)
      (one_div_nonneg.mpr (by linarith))
    calc
      _ ≤ (1/4)*(1/f+1/(1/2-f)) := mul_le_mul_of_nonneg_right hx2 ha
      _ ≤ _ := by linarith
  have hfin : 16/s+4+5≤25/s := by
    apply (le_div_iff₀ hs).2
    rw [add_mul,add_mul,div_mul_cancel₀ _ (ne_of_gt hs)]
    linarith
  rw [chi_identity]
  change (eta*(t1-t0))^2*((1-xi)^2*(1/e+1/(1/2-e))+xi^2*(1/f+1/(1/2-f))) ≤ _
  calc
    _ ≤ (eta*(t1-t0))^2*(25/s) :=
      mul_le_mul_of_nonneg_left (le_trans (add_le_add hh1 hh2) hfin) (sq_nonneg _)
    _ = _ := by dsimp [s]; ring

theorem variance_crossover (eta xi theta rho : ℝ) (he : 0<eta)
    (hx : 0≤xi) (hX : xi≤1/2) (ht : 0≤theta) (hT : theta≤3/8) (hr : 0<rho) :
    E eta xi theta * (1-rho*E eta xi theta)/(rho*((1-xi)*eta)^2)
       ≤ ((3/2)*(eta+xi))/(rho*eta^2) := by
  have hp : 0<1-xi := by linarith
  have hden : 0<rho*((1-xi)*eta)^2 := by positivity
  have hden' : 0<rho*eta^2 := by positivity
  have hB := E_upper_small_dose eta xi theta (le_of_lt he) hx ht hT
  have hW : 1/4≤(1-xi)^2 := by
    nlinarith [mul_nonneg (show 0≤1/2-xi by linarith) (show 0≤3/2-xi by linarith)]
  apply (div_le_div_iff₀ hden hden').2
  have h0 : E eta xi theta * (1-rho*E eta xi theta) ≤ E eta xi theta := by
    nlinarith [mul_nonneg (le_of_lt hr) (sq_nonneg (E eta xi theta))]
  have hg := mul_le_mul_of_nonneg_right (le_trans h0 hB) (le_of_lt hden')
  have hgb := mul_le_mul_of_nonneg_right hW
    (show 0≤((3/2)*(eta+xi))*(rho*eta^2) by positivity)
  calc
    _ ≤ ((3/8)*(eta+xi))*(rho*eta^2) := hg
    _ ≤ _ := by nlinarith only [hgb]

theorem paired_loss_overlap (p q center delta estimate : ℝ)
    (hp : 0≤p) (hq : 0≤q) :
    2*delta^2*min p q ≤
      p*(estimate-(center-delta))^2+q*(estimate-(center+delta))^2 := by
  have ham : 0≤min p q := le_min hp hq
  have hA := mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg (estimate-(center-delta)))
  have hB := mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg (estimate-(center+delta)))
  have hp' := mul_nonneg ham (sq_nonneg (estimate-center))
  linarith only [hA,hB,show min p q * (estimate-(center-delta))^2 +
      min p q * (estimate-(center+delta))^2 =
      2*delta^2*min p q + 2*(min p q*(estimate-center)^2) by ring, hp']

theorem finite_overlap_risk {ι : Type*} (rows : Finset ι) (p q estimate : ι→ℝ)
    (center delta : ℝ) (hp : ∀ j ∈ rows,0≤p j) (hq : ∀ j ∈ rows,0≤q j) :
    2*delta^2*(∑ j ∈ rows, min (p j) (q j)) ≤
    (∑ j ∈ rows, p j*(estimate j-(center-delta))^2) +
      (∑ j ∈ rows, q j*(estimate j-(center+delta))^2) := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j hj => paired_loss_overlap (p j) (q j) center delta (estimate j) (hp j hj) (hq j hj))

theorem two_point_exponent (eta xi effort delta : ℝ)
    (he : 0<eta) (hx : 0≤xi) (hn : 0<effort)
    (hd : delta^2 ≤ (eta+xi)/(400*effort*eta^2)) :
    effort * (25*eta^2*((1/4+delta)-(1/4-delta))^2/(eta+xi)) ≤ 1/4 := by
  have hs : 0<eta+xi := add_pos_of_pos_of_nonneg he hx
  have hden : 0 < 400*effort*eta^2 := by positivity
  have hq := (le_div_iff₀ hden).1 hd
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hs).2
  linarith only [hq, show effort*(25*eta^2*(1/4+delta-(1/4-delta))^2)
    = ((delta^2)*(400*effort*eta^2))/4 by ring]

def dose (eta xi : ℝ) : ℝ := eta^2/(eta+xi)

theorem dose_peak_bound (eta cap xi : ℝ) (he : 0≤eta)
    (hc : 0<cap) (hh : eta≤cap) (hx : 0≤xi) :
    dose eta xi ≤ eta*(cap/(cap+xi)) := by
  by_cases h : eta=0
  · simp [dose,h]
  · have hd : 0<eta+xi := by apply add_pos_of_pos_of_nonneg (lt_of_le_of_ne he (Ne.symm h)) hx
    have hc1 : 0<cap+xi := add_pos_of_pos_of_nonneg hc hx
    have hhx := mul_le_mul_of_nonneg_right hh hx
    have hp : eta/(eta+xi)≤cap/(cap+xi) := (div_le_div_iff₀ hd hc1).2 (by linarith only [hhx, mul_add eta cap xi, mul_add cap eta xi, mul_comm eta cap])
    unfold dose
    calc
      _ = eta*(eta/(eta+xi)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp he

theorem total_dose_peak_bound {ι : Type*} (rows : Finset ι) (eta : ι→ℝ) (cap xi : ℝ)
    (h0 : ∀ j ∈ rows,0≤eta j) (h1 : ∀ j ∈ rows,eta j≤cap) (hc : 0<cap) (hx : 0≤xi) :
    (∑ j ∈ rows, dose (eta j) xi) ≤ (∑ j ∈ rows, eta j)*(cap/(cap+xi)) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j hj => dose_peak_bound (eta j) cap xi (h0 j hj) hc (h1 j hj) hx)

#print axioms slice_valid
#print axioms slice_components
#print axioms E_witness_mixture
#print axioms E_inverse_general
#print axioms probabilistic_thinning_unbiased
#print axioms undisturbed_alias
#print axioms E_lower
#print axioms EF_upper
#print axioms F_lower
#print axioms E_upper_small_dose
#print axioms chi_identity
#print axioms chi_crossover
#print axioms variance_crossover
#print axioms paired_loss_overlap
#print axioms finite_overlap_risk
#print axioms two_point_exponent
#print axioms dose_peak_bound
#print axioms total_dose_peak_bound
end PrivateDose
