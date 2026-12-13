import OneBit
import Mathlib.Tactic.Module

open scoped InnerProductSpace
noncomputable section
namespace Spectral

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def meanSquare (x p q : Z) : ℝ := (‖x-p‖^2 + ‖x-q‖^2)/2

omit [InnerProductSpace ℝ Z] in
theorem mean_nonneg (x p q : Z) : 0 ≤ meanSquare x p q := by
  unfold meanSquare
  positivity

theorem rescaled_mean (x p q : Z) (t : ℝ) :
    meanSquare (t • x) p q = t*meanSquare x p q +
      (1-t)*((‖p‖^2+‖q‖^2)/2) + (t^2-t)*‖x‖^2 := by
  simp only [meanSquare,norm_sub_sq_real,real_inner_smul_left,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- Both signs of a tight endpoint must hit its radial projection. The
    cross-name invariant is only equality of the total squared answer lengths. -/
theorem pinned_end (x y u v p q : Z) {a w : ℝ} (ha : 0 < a)
    (hx : ‖x‖^2 = w) (hy : ‖y‖^2 = a^2*w)
    (same : ‖u‖^2+‖v‖^2 = ‖p‖^2+‖q‖^2)
    (left : meanSquare x u v ≤ w*((a-1)/2)^2)
    (right : meanSquare y p q ≤ w*((a-1)/2)^2) :
    p = ((1+a)/(2*a)) • y ∧ q = ((1+a)/(2*a)) • y := by
  have he : meanSquare (((1+a)/2) • x) u v +
      a * meanSquare (((1+a)/(2*a)) • y) p q =
      ((1+a)/2)*(meanSquare x u v + meanSquare y p q - 2*(w*((a-1)/2)^2)) := by
    rw [rescaled_mean,rescaled_mean,hx,hy,same]
    field_simp
    ring
  have h1 : 0 ≤ meanSquare (((1+a)/2) • x) u v := mean_nonneg _ _ _
  have h2 : meanSquare x u v + meanSquare y p q - 2*(w*((a-1)/2)^2) ≤ 0 := by linarith
  have h3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1+a)/2 by positivity) h2
  have h4 : meanSquare (((1+a)/(2*a)) • y) p q ≤ 0 := by
    by_contra! h
    linarith [mul_pos ha h]
  have eq (c : Z) (ht : meanSquare c p q ≤ 0) : p = c ∧ q = c := by
    unfold meanSquare at ht
    have h₁ : ‖c-p‖=0 := by nlinarith [sq_nonneg ‖c-q‖]
    have h₂ : ‖c-q‖=0 := by nlinarith [sq_nonneg ‖c-p‖]
    exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp h₁)).symm,
      (sub_eq_zero.mp (norm_eq_zero.mp h₂)).symm⟩
  exact eq _ h4

theorem inward_gap (y v : Z) {a w b : ℝ} (ha : 0 < a)
    (hy : ‖y‖^2 = a^2*w) (hv : 0 < ‖v‖^2) (hinner : ⟪y,v⟫_ℝ = ‖v‖^2)
    (hb : 0 < b) (hgap : a-1 < b*a) :
    w*((a-1)/2)^2 < ‖y - b • v - ((1+a)/(2*a)) • y‖^2 := by
  have he : ‖y - b • v - ((1+a)/(2*a)) • y‖^2 =
      w*((a-1)/2)^2 + ‖v‖^2*b*(b-(a-1)/a) := by
    rw [show y - b • v - ((1+a)/(2*a)) • y = (1-(1+a)/(2*a)) • y - b • v by module,
      norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hinner]
    simp only [norm_smul, Real.norm_eq_abs,mul_pow,sq_abs,hy]
    field_simp
    ring
  rw [he]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos hv hb) (sub_pos.mpr ((div_lt_iff₀ ha).mpr hgap)))

theorem plateau_constants (a : ℝ) (ha : 0 < a) (hs : a^2 = 37/36) :
    a - 1 < (1/32)*a ∧ a - 1 < (12/128)*(1/6) := by
  constructor <;> nlinarith


variable {U E M X : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def plate (T : Outer U E Z) (R : Readout M Bool U E) (m : M) (s : Bool) :=
  T.make (probeVec (R.send m))
    (if s then R.quote (R.write m true) else -R.quote (R.write m false))

theorem plate_cost (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (R : Readout M Bool U E) (m : M) (x : X) :
    cost H x (decode R m) =
      meanSquare (feature H T x) (plate T R m true) (plate T R m false) := by
  have he (b : E) : lossPart H x (R.send m) b =
      ‖feature H T x-T.make (probeVec (R.send m)) b‖^2 := by
    obtain ⟨hp,hq⟩ := sandwich H T x (R.send m) b
    simp only [hg,sub_zero,one_mul,add_zero,dist_eq_norm] at hp hq
    exact le_antisymm hq hp
  simp [meanSquare,plate,decode,cost,he]

theorem plate_energy (H : Channel X U E) (T : Outer U E Z)
    (R : Readout M Bool U E) (m : M) (x : X)
    (h : cost H x (decode R m) < ‖feature H T x‖^2) :
    ‖plate T R m true‖^2+‖plate T R m false‖^2 = ‖R.quote false‖^2+‖R.quote true‖^2 := by
  rw [feature,outer_norm] at h
  have he : R.write m true ≠ R.write m false := by
    intro hn
    unfold decode at h
    rw [hn,no_receipt] at h
    linarith [sq_nonneg ‖R.quote (R.write m false)‖]
  simp only [plate,ite_true,Bool.false_eq_true,ite_false,outer_norm,norm_neg]
  cases hp : R.write m true <;> cases hq : R.write m false
  · exact (he (hp.trans hq.symm)).elim
  · rfl
  · rw [add_comm]
  · exact (he (hp.trans hq.symm)).elim

theorem plateau_conflict (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (R : Readout M Bool U E) (m n : M) (x y z : X) (v : Z)
    {a w b : ℝ} (ha : 0 < a)
    (hx : ‖feature H T x‖^2=w) (hy : ‖feature H T y‖^2=a^2*w)
    (hz : feature H T z = feature H T y - b • v)
    (hv : 0 < ‖v‖^2) (hinner : ⟪feature H T y,v⟫_ℝ = ‖v‖^2)
    (hb : 0 < b) (hgap : a-1 < b*a)
    (small : w*((a-1)/2)^2 < min w (a^2*w))
    (left : cost H x (decode R m) ≤ w*((a-1)/2)^2)
    (right : cost H y (decode R n) ≤ w*((a-1)/2)^2) :
    w*((a-1)/2)^2 < cost H z (decode R n) := by
  have h1 := left.trans_lt (lt_min_iff.mp small).1
  have h2 := right.trans_lt (lt_min_iff.mp small).2
  rw [←hx] at h1
  rw [←hy] at h2
  have hs := (plate_energy H T R m x h1).trans (plate_energy H T R n y h2).symm
  rw [plate_cost H T hg] at left right ⊢
  obtain ⟨hl,hr⟩ := pinned_end _ _ _ _ _ _ ha hx hy hs left right
  rw [hl,hr,hz,meanSquare,add_self_div_two]
  exact inward_gap _ _ ha hy hv hinner hb hgap

end Spectral

#print axioms Spectral.mean_nonneg
#print axioms Spectral.rescaled_mean
#print axioms Spectral.pinned_end
#print axioms Spectral.inward_gap
#print axioms Spectral.plateau_constants
#print axioms Spectral.plate_cost
#print axioms Spectral.plate_energy
#print axioms Spectral.plateau_conflict
