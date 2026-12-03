module
public import ModuloExact
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecificLimits.Basic

/-! Integrate the wrapped cell converse against the original continuous
uniform prior with no conditioning given to either device. -/
@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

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
    dsimp [g]
    linarith [mul_le_mul_of_nonneg_left huv hs.le]
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ico
    (fun t _ ↦ (hd t).hasDerivWithinAt) hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem affine_block_integral (f : ℝ → ℝ≥0∞) (l s : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫⁻ x in Ico l (l+s*n), f x) = ENNReal.ofReal s *
      ∑ k ∈ Finset.range n, ∫⁻ t in Ico (0:ℝ) 1, f (l+s*((k:ℝ)+t)) := by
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
      ← step, affine_unit_integral _ _ _ hs, Finset.sum_range_succ, mul_add]
    congr 2
    apply lintegral_congr
    intro t
    congr 1
    ring

theorem wrap_block_integral (p : BlockCode) (a b l s : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫⁻ x in Ico l (l+s*n), wrapStateLoss p a b s x) =
      ENNReal.ofReal s * ∑ k ∈ Finset.range n, wrappedCellLoss p a b l s k := by
  simpa only [wrapped_cell_fubini] using affine_block_integral (wrapStateLoss p a b s) l s hs n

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
  exact ⟨(mul_le_mul_of_nonneg_left h₁ zero_le).trans (sub _ _),
    (mul_le_mul_of_nonneg_left h₂ zero_le).trans (sub _ _)⟩

def completeCells (s : ℝ) : ℕ := ⌊(1/2-s^3)/s⌋₊

theorem complete_cells_bounds (s : ℝ) (hs : 0 < s) (hc : s^3 ≤ 1/2) :
    1/2-s^3-s ≤ s*(completeCells s) ∧ s*(completeCells s) ≤ 1/2-s^3 := by
  have hu := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hc) hs.le))
  have hl := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((1/2-s^3)/s))
  unfold completeCells
  constructor <;> nlinarith

theorem complete_cells_atTop : Tendsto completeCells (𝓝[>] 0) atTop := by
  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun s : ℝ ↦ 1/2-s^3) (𝓝[>] 0) (𝓝 (1/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).sub (h₀.pow 3)
  exact tendsto_nat_floor_atTop.comp (by
    simpa [div_eq_mul_inv] using h₁.pos_mul_atTop (by norm_num : (0:ℝ)<1/2) tendsto_inv_nhdsGT_zero)

theorem complete_cells_mass : Tendsto (fun s : ℝ ↦ s*(completeCells s)) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun s : ℝ ↦ s^3) (𝓝[>] 0) (𝓝 0) := by simpa using h₀.pow 3
  have h₁ : Tendsto (fun s : ℝ ↦ 1/2-s^3) (𝓝[>] 0) (𝓝 (1/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/2 : ℝ))).sub hp
  have h₂ : Tendsto (fun s : ℝ ↦ 1/2-s^3-s) (𝓝[>] 0) (𝓝 (1/2 : ℝ)) := by
    simpa using h₁.sub h₀
  have bounds : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1/2-s^3-s ≤ s*(completeCells s) ∧
      s*(completeCells s) ≤ 1/2-s^3 := by
    filter_upwards [self_mem_nhdsWithin, hp.eventually_lt_const (by norm_num : (0 : ℝ)<1/2)]
      with s hs hc
    exact complete_cells_bounds s hs hc.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁ (bounds.mono fun _ h ↦ h.1)
    (bounds.mono fun _ h ↦ h.2)

theorem scaled_block_limit : Tendsto (fun s : ℝ ↦ 2*s*(optimalBlockLoss (completeCells s)).toReal)
    (𝓝[>] 0) (𝓝 blockConstant) := by
  have h := ((tendsto_const_nhds (x := (2:ℝ))).mul complete_cells_mass).mul
    (block_limit.comp complete_cells_atTop)
  have h' : Tendsto (fun s : ℝ ↦ (2*(s*(completeCells s)))*
      ((optimalBlockLoss (completeCells s)).toReal / (completeCells s))) (𝓝[>] 0)
      (𝓝 blockConstant) := by simpa [Function.comp_def] using h
  refine h'.congr' ?_
  filter_upwards [complete_cells_atTop.eventually (eventually_ne_atTop 0)] with s hs
  have hi : (completeCells s : ℝ) ≠ 0 := by exact_mod_cast hs
  field_simp

def optimalWrapRisk (a b s : ℝ) : ℝ≥0∞ := ⨅ p : BlockCode, wrapNormalizedRisk p a b s

/-- For every constant below the actual unwrapped block limit, every
sufficiently small noise radius gives at least this normalized uniform
Bayes risk in each observation order, even for noise-dependent encoders. -/
theorem original_asymptotic_converse (q : ℝ) (hq : q < blockConstant) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ENNReal.ofReal q ≤ optimalWrapRisk (s^3) (1/2) s ∧
      ENNReal.ofReal q ≤ optimalWrapRisk (1/2) (s^3) s := by
  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun s : ℝ ↦ s^3) (𝓝[>] 0) (𝓝 0) := by simpa using h₀.pow 3
  filter_upwards [self_mem_nhdsWithin, hp.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    scaled_block_limit.eventually_const_lt hq] with s hs hc hv
  have hs' : 0 < s := hs
  have hc' : 0 ≤ s^3 := by positivity
  have hb := (complete_cells_bounds s hs' hc.le).2
  let N := completeCells s
  have eq : ENNReal.ofReal (2*s*(optimalBlockLoss N).toReal) =
      ENNReal.ofReal s * (optimalBlockLoss N + optimalBlockLoss N) := by
    rw [show 2*s*(optimalBlockLoss N).toReal =
      s*((optimalBlockLoss N).toReal+(optimalBlockLoss N).toReal) by ring,
      ENNReal.ofReal_mul hs'.le, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (optimal_block_finite N)]
  have base : ENNReal.ofReal q ≤ ENNReal.ofReal s * (optimalBlockLoss N + optimalBlockLoss N) :=
    (ENNReal.ofReal_le_ofReal hv.le).trans_eq eq
  have allp (p : BlockCode) := original_wrap_converse p (s^3) s N N hs' hc' hc.le
    (by dsimp [N]; linarith) hb
  exact ⟨le_iInf (fun p ↦ base.trans (allp p).1), le_iInf (fun p ↦ base.trans (allp p).2)⟩

#print axioms measurable_wrap_cell
#print axioms wrapped_cell_fubini
#print axioms affine_unit_integral
#print axioms affine_block_integral
#print axioms wrap_block_integral
#print axioms original_wrap_converse
#print axioms complete_cells_bounds
#print axioms complete_cells_atTop
#print axioms complete_cells_mass
#print axioms scaled_block_limit
#print axioms original_asymptotic_converse
end M5.ModuloExact
