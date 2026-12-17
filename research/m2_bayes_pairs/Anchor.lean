import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Translation of an actual Fourier projection on a full s-anchor.
A local microcell table is specified by the same function b on each anchor. -/
namespace M2PairAnchor

noncomputable def carrier (x : ℝ) : ℂ :=
  Complex.exp ((x:ℂ)*Complex.I)

theorem carrier_add (x y : ℝ) : carrier (x+y) = carrier x * carrier y := by
  simp only [carrier, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The local row is b(s-a); the physical Fourier phase uses s, not s-a. -/
noncomputable def projection (b : ℝ → ℂ) (a h t σ : ℝ) : ℂ :=
  (h:ℂ)⁻¹ * ∫ s in a..a+h, b (s-a) * carrier (t*s/σ)

theorem translate_projection (b : ℝ → ℂ) (a h t σ : ℝ) :
    projection b a h t σ = carrier (t*a/σ) * projection b 0 h t σ := by
  let f := fun s : ℝ => b (s-a) * carrier (t*s/σ)
  have tr := intervalIntegral.integral_comp_add_right (a:=0) (b:=h) f a
  have localEq (x : ℝ) : f (x+a) = carrier (t*a/σ) * (b x * carrier (t*x/σ)) := by
    dsimp only [f]
    rw [add_sub_cancel_right, show t*(x+a)/σ = t*a/σ+t*x/σ by ring, carrier_add]
    ring
  simp only [zero_add, add_comm h a] at tr
  simp_rw [localEq] at tr
  rw [intervalIntegral.integral_const_mul] at tr
  unfold projection
  simp only [sub_zero, zero_add]
  change (h:ℂ)⁻¹*(∫ s in a..a+h, f s) = _
  rw [← tr]
  ring

theorem physical_cancel (b : ℝ → ℂ) (a h t σ v x : ℝ) :
    projection b a h t σ * carrier ((v-t*(a+x))/σ) =
    projection b 0 h t σ * carrier ((v-t*x)/σ) := by
  rw [translate_projection]
  calc
    _ = projection b 0 h t σ *
        (carrier (t*a/σ) * carrier ((v-t*(a+x))/σ)) := by ring
    _ = _ := by rw [← carrier_add, show t*a/σ+(v-t*(a+x))/σ=(v-t*x)/σ by ring]

/-- Any common real-part threshold checked in local coordinates survives
simultaneously at the same v and the translated s=a+x, for all complete anchors. -/
theorem paired_transfer (b : ℝ → ℂ) (a h t u σ v x c : ℝ)
    (ht : c ≤ (projection b 0 h t σ * carrier ((v-t*x)/σ)).re)
    (hu : c ≤ (projection b 0 h u σ * carrier ((v-u*x)/σ)).re) :
    c ≤ (projection b a h t σ * carrier ((v-t*(a+x))/σ)).re ∧
    c ≤ (projection b a h u σ * carrier ((v-u*(a+x))/σ)).re := by
  simpa only [physical_cancel] using And.intro ht hu

#print axioms carrier_add
#print axioms translate_projection
#print axioms physical_cancel
#print axioms paired_transfer
end M2PairAnchor
