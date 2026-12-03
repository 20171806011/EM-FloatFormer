module
public import ModuloExact
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Integrate the wrapped cell converse against the original continuous
uniform prior with no conditioning given to either device. -/
@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def wrapLossAt (p : BlockCode) (a b s x : ℝ) (g : ℝ × ℝ) : ℝ≥0∞ :=
  let w := wrapped a x+s*g.1
  let y := wrapped b x+s*g.2
  ENNReal.ofReal (((y+p.correction (p.encode w) y-x)/s)^2)

def wrapStateLoss (p : BlockCode) (a b s x : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, wrapLossAt p a b s x g ∂(gaussianReal 0 1).prod (gaussianReal 0 1)

def wrapNormalizedRisk (p : BlockCode) (a b s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ico (0 : ℝ) 1, wrapStateLoss p a b s x

theorem measurable_wrap_cell (p : BlockCode) (a b l s : ℝ) (k : ℕ) :
    Measurable (fun ω : ℝ × ℝ × ℝ ↦ wrapLossAt p a b s (l+s*((k : ℝ)+ω.1)) ω.2) := by
  have hc : Measurable (fun z : Bool × ℝ ↦ p.correction z.1 z.2) :=
    measurable_from_prod_countable_right p.correction_measurable
  have he := p.encode_measurable
  have w (d : ℝ) : Measurable (wrapped d) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  let x := fun ω : ℝ × ℝ × ℝ ↦ l+s*((k : ℝ)+ω.1)
  let f := fun ω : ℝ × ℝ × ℝ ↦ wrapped a (x ω)+s*ω.2.1
  let g := fun ω : ℝ × ℝ × ℝ ↦ wrapped b (x ω)+s*ω.2.2
  have hx : Measurable x := by dsimp [x]; fun_prop
  have hf : Measurable f := ((w a).comp hx).add (by fun_prop)
  have hg : Measurable g := ((w b).comp hx).add (by fun_prop)
  have hd := hc.comp ((he.comp hf).prodMk hg)
  exact (((hg.add hd).sub hx).div_const s).pow_const 2 |>.ennreal_ofReal

theorem wrapped_cell_fubini (p : BlockCode) (a b l s : ℝ) (k : ℕ) :
    wrappedCellLoss p a b l s k =
      ∫⁻ t in Ico (0 : ℝ) 1, wrapStateLoss p a b s (l+s*((k : ℝ)+t)) := by
  exact lintegral_prod _ (measurable_wrap_cell p a b l s k).aemeasurable

/-- Positive affine change of variables for a single physical source cell. -/
theorem affine_unit_integral (f : ℝ → ℝ≥0∞) (l s : ℝ) (hs : 0 < s) :
    (∫⁻ x in Ico l (l+s), f x) =
      ENNReal.ofReal s * ∫⁻ t in Ico (0 : ℝ) 1, f (l+s*t) := by
  let g := fun t : ℝ ↦ l+s*t
  have him : g '' Ico (0 : ℝ) 1 = Ico l (l+s) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by dsimp [g]; nlinarith [mul_nonneg hs.le ht.1],
        by dsimp [g]; nlinarith [mul_lt_mul_of_pos_left ht.2 hs]⟩
    · intro hx
      refine ⟨(x-l)/s, ⟨div_nonneg (sub_nonneg.mpr hx.1) hs.le,
        (div_lt_iff₀ hs).mpr (by linarith [hx.2])⟩, ?_⟩
      dsimp [g]
      field_simp
      ring
  have hd (t : ℝ) : HasDerivAt g s t := by
    simpa [g] using (((hasDerivAt_id t).const_mul s).const_add l)
  have hm : MonotoneOn g (Ico (0 : ℝ) 1) := by
    intro u _ v _ huv
    exact add_le_add_left (mul_le_mul_of_nonneg_left huv hs.le) l
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ico
    (fun t _ ↦ (hd t).hasDerivWithinAt) hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem wrap_block_integral (p : BlockCode) (a b l s : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫⁻ x in Ico l (l+s*n), wrapStateLoss p a b s x) =
      ENNReal.ofReal s * ∑ k ∈ Finset.range n, wrappedCellLoss p a b l s k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : l ≤ l+s*n := by
      have : 0 ≤ s*(n : ℝ) := mul_nonneg hs.le (Nat.cast_nonneg _)
      linarith
    have step : l+s*(n : ℝ)+s = l+s*n.succ := by push_cast; ring
    have incr : l+s*n ≤ l+s*n.succ := by linarith
    have disj : Disjoint (Ico l (l+s*n)) (Ico (l+s*n) (l+s*n.succ)) :=
      disjoint_left.mpr (fun _ h₁ h₂ ↦ (not_lt_of_ge h₂.1) h₁.2)
    rw [← Ico_union_Ico_eq_Ico hi incr, lintegral_union measurableSet_Ico disj, ih,
      ← step, affine_unit_integral _ _ _ hs, Finset.sum_range_succ, mul_add, wrapped_cell_fubini]
    congr 2
    apply lintegral_congr
    intro t
    congr 1
    ring

/-- The original Bayes experiment has a uniform source and two independent
Gaussian reads. This lower bound integrates both source pieces directly.
No oracle, encoder-regularity assumption, or per-state supremum is needed. -/
theorem original_wrap_converse (p : BlockCode) (c s : ℝ) (m n : ℕ)
    (hs : 0 < s) (hc : 0 ≤ c) (hch : c ≤ 1/2)
    (hm : s*m ≤ 1/2) (hn : s*n ≤ 1/2-c) :
    ENNReal.ofReal s * (optimalBlockLoss m + optimalBlockLoss n) ≤
      wrapNormalizedRisk p c (1/2) s ∧
    ENNReal.ofReal s * (optimalBlockLoss m + optimalBlockLoss n) ≤
      wrapNormalizedRisk p (1/2) c s := by
  have sub (a b : ℝ) : ENNReal.ofReal s * cutBlockLoss p a b s m n ≤
      wrapNormalizedRisk p a b s := by
    let S := Ico (0 : ℝ) (0+s*m)
    let T := Ico (1/2 : ℝ) (1/2+s*n)
    have hd : Disjoint S T := disjoint_left.mpr (fun x hx hy ↦ by
      have hx' := hx.2
      have hy' := hy.1
      linarith)
    have hi : S ∪ T ⊆ Ico (0 : ℝ) 1 := by
      rintro x (hx | hx)
      · exact ⟨hx.1, by linarith [hx.2]⟩
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [cutBlockLoss, mul_add, ← wrap_block_integral _ _ _ _ _ hs,
      ← wrap_block_integral _ _ _ _ _ hs]
    change (∫⁻ x in S, _) + (∫⁻ x in T, _) ≤ _
    rw [← lintegral_union measurableSet_Ico hd]
    exact lintegral_mono_set hi
  obtain ⟨h₁, h₂⟩ := both_order_cut_converse p c s m n hs hc hch hm hn
  exact ⟨(mul_le_mul_left' h₁ _).trans (sub _ _), (mul_le_mul_left' h₂ _).trans (sub _ _)⟩

#print axioms measurable_wrap_cell
#print axioms wrapped_cell_fubini
#print axioms affine_unit_integral
#print axioms wrap_block_integral
#print axioms original_wrap_converse
end M5.ModuloExact
