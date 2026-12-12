import FarScales
import Liouville
noncomputable section
namespace Reference

variable {w : ℝ}

/-- Strict recurrent upper cuts describe the lower limits without
    selecting a minimizer at every tolerance or a nearest integer. -/
def storageLimit (w : ℝ) := sInf {c : ℝ | SmallPrice w c}
def rotationLimit (w : ℝ) := sInf {c : ℝ | SmallRotation w c}

theorem price_nonempty (h : Cal w) : SmallPrice w 5778 := by
  intro η p
  let ε := min 1 (η/2)
  have t : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨n,u,z⟩ := approx_count h t (min_le_left _ _)
  exact ⟨ε,t,(min_le_right _ _).trans_lt (by linarith),n,u,by linarith⟩

theorem price_lower (w : ℝ) : BddBelow {c : ℝ | SmallPrice w c} :=
  ⟨0,fun _ t => (price_positive t).le⟩

theorem rotation_lower (w : ℝ) : BddBelow {c : ℝ | SmallRotation w c} :=
  ⟨0,fun _ t => (rotation_positive t).le⟩

theorem rotation_nonempty (h : Cal w) : SmallRotation w (4194304*5778) := by
  apply small_price_rotation h
  rw [show (4194304:ℝ)*5778/4194304=5778 by norm_num]
  exact price_nonempty h

theorem liminf_comparison (h : Cal w) :
    rotationLimit w/4194304 ≤ storageLimit w ∧ storageLimit w ≤ 145*rotationLimit w/2 := by
  constructor
  · apply le_csInf (show {c : ℝ | SmallPrice w c}.Nonempty from ⟨_,price_nonempty h⟩)
    intro c t
    have b : SmallPrice w (4194304*c/4194304) := by
      rw [show 4194304*c/4194304=c by ring]
      exact t
    have z : rotationLimit w ≤ 4194304*c :=
      csInf_le (rotation_lower w) (small_price_rotation h b)
    linarith
  have q : 2*storageLimit w/145 ≤ rotationLimit w := by
    apply le_csInf (show {c : ℝ | SmallRotation w c}.Nonempty from ⟨_,rotation_nonempty h⟩)
    intro c t
    have z : storageLimit w ≤ 145*c/2 := csInf_le (price_lower w) (small_rotation_price h t)
    linarith
  linarith

theorem classification (h : Cal w) :
    (Law w ↔ Bad w) ∧ (Dips w ↔ ¬Bad w) ∧ (Peaks w ↔ ¬Rational w) ∧
    (rotationLimit w/4194304 ≤ storageLimit w ∧ storageLimit w ≤ 145*rotationLimit w/2) :=
  ⟨law_iff h,dips_iff h,peaks_iff h,liminf_comparison h⟩

end Reference

#print axioms Reference.price_nonempty
#print axioms Reference.price_lower
#print axioms Reference.rotation_lower
#print axioms Reference.rotation_nonempty
#print axioms Reference.liminf_comparison
#print axioms Reference.classification
