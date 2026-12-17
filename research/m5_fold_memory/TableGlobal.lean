import TableConverse
import TableGaussianUpper
import GaussianCenter

/-! The achievability half of the finite-menu Gaussian thresholds. -/
noncomputable section
namespace M5.TableGlobal
open MeasureTheory ProbabilityTheory Set M5.TableGaussianUpper M5.GaussianFold M5.Scalar
open scoped ENNReal

theorem guarded_upper {H M : Type} [DecidableEq H] (j : H → ℕ) (enc : H → M)
    (gap : M5Grid.Gap j enc 2) (i : H) {s : ℝ} (hs : 0 < s) :
    risk (1/2) j enc s i ≤ ENNReal.ofReal (s^2) + 4*ENNReal.ofReal (tail ((1/2)/s)) := by
  have he : noise s {e : ℝ | 1/2 < |e|} = 2*ENNReal.ofReal (tail ((1/2)/s)) := by
    rw [noise, Measure.map_apply (by fun_prop) (isOpen_lt continuous_const continuous_abs).measurableSet]
    exact M5.GaussianCenter.header_tail_exact hs
  calc
    _ ≤ ∫⁻ _ in Ico (0:ℝ) 1, ENNReal.ofReal (s^2) + 2*noise s {e : ℝ | 1/2 < |e|} := by
      apply setLIntegral_mono' measurableSet_Ico
      intro t ht
      let u : Residual := ⟨t,ht⟩
      apply (M5.TableProtocol.guarded_expected j enc gap clip clip_mem i u (noise s)).trans
      apply add_le_add_left
      rw [← noise_second_moment]
      exact lintegral_mono fun e => ENNReal.ofReal_le_ofReal (clipped_square u e)
    _ = _ := by
      rw [setLIntegral_const, he, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one,
        ← mul_assoc, show (2:ℝ≥0∞)*2 = 4 by norm_num]

theorem menu_upper {H Q A : Type} [DecidableEq H] (j : Q → A → H → ℕ)
    (legal : Q → A → Prop) {K g : ℕ} (hg : g=1 ∨ g=2)
    (cap : M5.TableConverse.capacity j legal K g) {s : ℝ} (hs : 0<s) :
    ∃ (enc : H → Fin K) (act : Fin K → Q → A), (∀ m q, legal q (act m q)) ∧
      ∀ q i, risk (if g=1 then 0 else 1/2) (fun e => j q (act (enc e) q) e) enc s i ≤
        ENNReal.ofReal (s^2) + (if g=1 then 2*ENNReal.ofReal (2*crossing s)
          else 4*ENNReal.ofReal (tail ((1/2)/s))) := by
  obtain ⟨enc,act,ok,gap⟩ := cap
  refine ⟨enc,act,ok,fun q i => ?_⟩
  rcases hg with rfl | rfl
  · simpa using soft_upper _ _ (gap q) i hs
  · simpa using guarded_upper _ _ (gap q) i hs

#print axioms guarded_upper
#print axioms menu_upper
end M5.TableGlobal
