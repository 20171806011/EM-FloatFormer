import GaussianMidpoint
import RealAssembly
import ExpGeometry
import Mathlib.MeasureTheory.Integral.Average

/-! A conditional risk fiber of one fixed seed and message, at the three actual query
times. Each reader has its own legal action. Gaussian noise has standard deviation σ. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open M3Assembly M3ExpGeometry

namespace M3TripleFiber

structure Reader where
  action : ℝ
  legal : action ∈ Icc (0 : ℝ) 1
  read : ℝ → ℝ
  measurable_read : Measurable read
  clipped : ∀ y, |read y| ≤ 3

noncomputable def variance (σ : ℝ) : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩

def mean (b : Reader) (x : State) : ℝ := x.2 - b.action * x.1.1

noncomputable def label (t : ℝ) (x : State) := x.1.2 - t * target x.1.1

noncomputable def risk (b : Reader) (σ t : ℝ) (x : State) : ℝ :=
  ∫ y, (b.read y - label t x)^2 ∂gaussianReal (mean b x) (variance σ)

noncomputable def gapConst (L D : ℝ) : ℝ := 2 * L * Real.exp (D^2/2)

noncomputable def finalConst (L : ℝ) : ℝ :=
  gapConst L 1 + gapConst L (1 + 2 * gapConst L 1)

private theorem read_integrable (b : Reader) (a : ℝ) (v : ℝ≥0) :
    Integrable b.read (gaussianReal a v) :=
  Integrable.of_bound b.measurable_read.aestronglyMeasurable 3
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using b.clipped y)

private theorem sq_integrable (b : Reader) (a T : ℝ) (v : ℝ≥0) :
    Integrable (fun y ↦ (b.read y - T)^2) (gaussianReal a v) := by
  have hr := b.measurable_read
  apply Integrable.of_bound (by fun_prop) ((3 + |T|)^2)
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨hl,hu⟩ := abs_le.mp (b.clipped y)
  exact sq_le_sq' (by linarith [le_abs_self T]) (by linarith [neg_abs_le T])

/-- Two good states compared at one observation mean, using the actual clipped reader. -/
theorem comparison (b : Reader) (σ r t L D : ℝ) (hσ : 0 < σ) (hr : 0 < r)
    (hL : 0 < L) (x y : State) (hx : risk b σ t x ≤ (L*r)^2)
    (hy : risk b σ t y ≤ (L*r)^2) (hgap : |mean b x - mean b y| ≤ D*σ) :
    |label t x - label t y| ≤ gapConst L D * r := by
  have hv : variance σ ≠ 0 := by
    intro h
    have hh : σ^2 = 0 := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) h
    nlinarith
  have hsq : (mean b y - mean b x)^2 ≤ D^2*(variance σ : ℝ) := by
    change _ ≤ D^2*σ^2
    rw [← mul_pow]
    rw [abs_sub_comm] at hgap
    exact sq_le_sq' (abs_le.mp hgap).1 (abs_le.mp hgap).2
  have left := M3Gaussian.reader_midpoint b.read (mean b x) (mean b y) (label t x) (L*r) D hv
    (mul_pos hL hr) (read_integrable b _ _) (sq_integrable b _ _ _) hx hsq
  have right := M3Gaussian.reader_midpoint b.read (mean b y) (mean b y) (label t y) (L*r) D hv
    (mul_pos hL hr) (read_integrable b _ _) (sq_integrable b _ _ _) hy (by
      change _ ≤ D^2 * σ^2
      rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
      positivity)
  obtain ⟨hla,hlb⟩ := abs_le.mp left
  obtain ⟨hra,hrb⟩ := abs_le.mp right
  unfold gapConst
  apply abs_le.mpr
  constructor <;> linarith

theorem target_expands (a b : ℝ) : |a-b| ≤ |target a - target b| := by
  rcases le_total b a with h | h
  · have hab := Real.exp_le_exp.mpr h
    unfold target
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith : 0 ≤ a + Real.exp a - (b + Real.exp b))]
    linarith
  · have hab := Real.exp_le_exp.mpr h
    unfold target
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (by linarith : a + Real.exp a - (b + Real.exp b) ≤ 0)]
    linarith

private theorem target_span (x y : State) {t B C : ℝ} (ht : 0 ≤ t)
    (h₀ : |label 0 x - label 0 y| ≤ B) (h₁ : |label t x - label t y| ≤ C) :
    t * |x.1.1 - y.1.1| ≤ B + C := by
  apply (mul_le_mul_of_nonneg_left (target_expands _ _) ht).trans
  rw [← abs_of_nonneg ht, ← abs_mul]
  simp only [label, zero_mul, sub_zero] at h₀ h₁
  obtain ⟨ha,hb⟩ := abs_le.mp h₀
  obtain ⟨hc,hd⟩ := abs_le.mp h₁
  apply abs_le.mpr
  constructor <;> linarith

private theorem far_mean_span (a b : Reader) (x y : State) (σ C : ℝ)
    (h₀ : |mean a x - mean a y| ≤ σ) (h₁ : |x.1.1 - y.1.1| ≤ 2*C*σ) :
    |mean b x - mean b y| ≤ (1+2*C)*σ := by
  have ha := a.legal
  have hb := b.legal
  have hac : |a.action - b.action| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩
  rw [show mean b x - mean b y = (mean a x - mean a y) +
      (a.action-b.action)*(x.1.1-y.1.1) by unfold mean; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hh := mul_le_mul_of_nonneg_right hac (abs_nonneg (x.1.1-y.1.1))
  linarith

private theorem bin_gap {u v p σ : ℝ} (hu : u ∈ Icc p (p+σ)) (hv : v ∈ Icc p (p+σ)) :
    |u-v| ≤ σ :=
  abs_le.mpr ⟨by linarith [hu.1,hv.2], by linarith [hu.2,hv.1]⟩

/-- A completely arbitrary occupied near-bin pair admits a box in the first action's
sheared coordinates. No far bin or source-location bound is supplied as a hypothesis. -/
theorem triple_fiber_box (b₀ bₙ b₁ : Reader) (σ r L p q : ℝ) (hσ : 0 < σ) (hL : 0 < L)
    (ray : r = σ^2) (S : Set State) (hS : S.Nonempty)
    (bins : ∀ x ∈ S, mean b₀ x ∈ Icc p (p+σ) ∧ mean bₙ x ∈ Icc q (q+σ))
    (good : ∀ x ∈ S, risk b₀ σ 0 x ≤ (L*r)^2 ∧ risk bₙ σ σ x ≤ (L*r)^2 ∧
      risk b₁ σ 1 x ≤ (L*r)^2) :
    ∃ anchor : State, S ⊆ shear b₀.action ⁻¹' box anchor
      (2*finalConst L*r) (2*gapConst L 1*r) σ := by
  obtain ⟨y,hy⟩ := hS
  refine ⟨((y.1.1-finalConst L*r, y.1.2-gapConst L 1*r),p), ?_⟩
  intro x hx
  have hr : 0 < r := by rw [ray]; positivity
  obtain ⟨gx,gnx,gfx⟩ := good x hx
  obtain ⟨gy,gny,gfy⟩ := good y hy
  have hb0 := bin_gap (bins x hx).1 (bins y hy).1
  have hbn := bin_gap (bins x hx).2 (bins y hy).2
  have hz := comparison b₀ σ r 0 L 1 hσ hr hL x y gx gy (by simpa using hb0)
  have hn := comparison bₙ σ r σ L 1 hσ hr hL x y gnx gny (by simpa using hbn)
  have hcoarse : |x.1.1-y.1.1| ≤ 2*gapConst L 1*σ := by
    have h := target_span x y hσ.le hz hn
    rw [ray] at h
    apply le_of_mul_le_mul_left (a := σ) _ hσ
    linarith
  have hf := comparison b₁ σ r 1 L (1+2*gapConst L 1) hσ hr hL x y gfx gfy
    (far_mean_span b₀ b₁ x y σ (gapConst L 1) hb0 hcoarse)
  have hs := target_span x y (by norm_num : (0 : ℝ) ≤ 1) hz hf
  rw [one_mul] at hs
  have hs' : |x.1.1-y.1.1| ≤ finalConst L*r := by unfold finalConst; linarith
  simp only [label, zero_mul, sub_zero] at hz
  obtain ⟨sl,su⟩ := abs_le.mp hs'
  obtain ⟨zl,zu⟩ := abs_le.mp hz
  change ((y.1.1-finalConst L*r ≤ x.1.1 ∧ x.1.1 ≤ y.1.1-finalConst L*r+2*finalConst L*r) ∧
    (y.1.2-gapConst L 1*r ≤ x.1.2 ∧ x.1.2 ≤ y.1.2-gapConst L 1*r+2*gapConst L 1*r)) ∧
    mean b₀ x ∈ Icc p (p+σ)
  exact ⟨⟨⟨by linarith only [sl], by linarith only [su]⟩,
    ⟨by linarith only [zl], by linarith only [zu]⟩⟩, (bins x hx).1⟩

/-- Density cap over the actual noise-good fiber of a fixed seed and message. Taking
L = 5 includes the usual Markov threshold 24 r². -/
theorem triple_fiber_mass (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (b₀ bₙ b₁ : Reader) (σ r L p q : ℝ) (hσ : 0 < σ) (hL : 0 < L)
    (ray : r = σ^2) (S : Set State)
    (bins : ∀ x ∈ S, mean b₀ x ∈ Icc p (p+σ) ∧ mean bₙ x ∈ Icc q (q+σ))
    (good : ∀ x ∈ S, risk b₀ σ 0 x ≤ (L*r)^2 ∧ risk bₙ σ σ x ≤ (L*r)^2 ∧
      risk b₁ σ 1 x ≤ (L*r)^2) :
    μ.real S ≤ (4*M*finalConst L*gapConst L 1)*σ*r^2 := by
  have hr : 0 < r := by rw [ray]; positivity
  have hc (D : ℝ) : 0 ≤ gapConst L D := by unfold gapConst; positivity
  have hnear : 0 ≤ gapConst L 1 := hc 1
  have hf : 0 ≤ finalConst L := add_nonneg (hc _) (hc _)
  rcases S.eq_empty_or_nonempty with he | he
  · rw [he, measureReal_empty]
    positivity
  obtain ⟨w,hw⟩ := triple_fiber_box b₀ bₙ b₁ σ r L p q hσ hL ray S he bins good
  apply (measureReal_mono hw).trans
  apply (shear_box_mass μ M hM density b₀.action w
    (h := 2*finalConst L*r) (k := 2*gapConst L 1*r) (w := σ)
    (by positivity) (by positivity) hσ.le).trans
  exact le_of_eq (by ring)

/-- A fourth-moment/degree certificate with the data of the selected bipartite band. -/
structure Band where
  edges : ℕ
  vertices : ℕ
  selected : ℕ
  rows : ℕ
  cols : ℕ
  maxDegree : ℕ

def Band.Valid (b : Band) (n C K T : ℕ) : Prop :=
  b.edges = 0 ∨
    0 < b.selected ∧ 0 < min b.rows b.cols ∧
    b.selected^6 ≤ C*n*b.maxDegree*(b.rows*b.cols)^4 ∧
    b.maxDegree * min b.rows b.cols ≤ 2*K*b.selected ∧
    b.rows ≤ b.vertices ∧ b.cols ≤ b.vertices ∧
    b.edges ≤ K*b.selected ∧ b.edges ≤ T*n

noncomputable def bandScale (n C K T : ℕ) : ℝ :=
  (2*(C : ℝ)*K^6*T^2*n^3)^((7 : ℝ)⁻¹)

private theorem band_bound (b : Band) {n C K T : ℕ} (hv : b.Valid n C K T) :
    (b.edges : ℝ) ≤ bandScale n C K T * b.vertices := by
  rcases hv with h | ⟨he,hij,walk,deg,hr,hc,sel,far⟩
  · rw [h]
    unfold bandScale
    positivity
  exact band_real _ _ _ _ _ _ _ _ _ _ he hij walk deg hr hc sel far

noncomputable def totalRisk {N : ℕ} (msg : State → Fin N) (b₀ bₙ b₁ : Fin N → Reader)
    (σ : ℝ) (x : State) : ℝ :=
  risk (b₀ (msg x)) σ 0 x + risk (bₙ (msg x)) σ σ x + risk (b₁ (msg x)) σ 1 x

private theorem risk_nonneg (b : Reader) (σ t : ℝ) (x : State) : 0 ≤ risk b σ t x :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

/-- Fixed-seed protocol: a bounded-density source, actual Gaussian readers and an
integrated three-query risk budget. A slot is a pair of near sensor bins. Its box
and size are derived from the readers. The remaining geometric input is the slot/bin
assignment and the finite degree/walk certificates controlling the number of slots. -/
theorem reader_protocol_lower (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (σ r : ℝ) (hσ : 0 < σ) (ray : r = σ^2) {N Q : ℕ} (msg : State → Fin N)
    (b₀ bₙ b₁ : Fin N → Reader)
    (hm : Measurable (totalRisk msg b₀ bₙ b₁ σ)) (hi : Integrable (totalRisk msg b₀ bₙ b₁ σ) μ)
    (budget : ∫ x, totalRisk msg b₀ bₙ b₁ σ x ∂μ ≤ 3*r^2)
    (count : Fin N → ℕ)
    (p q : (i : Fin N) → Fin (count i) → ℝ)
    (slots : ∀ᵐ x ∂μ, totalRisk msg b₀ bₙ b₁ σ x < 24*r^2 →
      ∃ j : Fin (count (msg x)), mean (b₀ (msg x)) x ∈ Icc (p (msg x) j) (p (msg x) j + σ) ∧
        mean (bₙ (msg x)) x ∈ Icc (q (msg x) j) (q (msg x) j + σ))
    (n C K T : ℕ) (band : Fin N → Fin Q → Band) (valid : ∀ i j, (band i j).Valid n C K T)
    (counted : ∀ i, count i ≤ ∑ j, (band i j).edges)
    (V : ℝ) (vertices : ∀ i, (∑ j, ((band i j).vertices : ℝ)) ≤ V) :
    (7/8 : ℝ) ≤ N * ((bandScale n C K T * V) *
      ((4*M*finalConst 5*gapConst 5 1)*σ*r^2)) := by
  classical
  let R := totalRisk msg b₀ bₙ b₁ σ
  let fiber (i : Fin N) (j : Fin (count i)) : Set State := {x |
    R x < 24*r^2 ∧ msg x = i ∧ mean (b₀ i) x ∈ Icc (p i j) (p i j+σ) ∧
      mean (bₙ i) x ∈ Icc (q i j) (q i j+σ)}
  have hr : 0 < r := by rw [ray]; positivity
  have hnn (x : State) : 0 ≤ R x := add_nonneg (add_nonneg (risk_nonneg _ _ _ _) (risk_nonneg _ _ _ _))
    (risk_nonneg _ _ _ _)
  have mass := retained_mass μ R hm hi hnn hr budget
  have cell (i : Fin N) (j : Fin (count i)) : ∃ w : State, fiber i j ⊆
      shear (b₀ i).action ⁻¹' box w (2*finalConst 5*r) (2*gapConst 5 1*r) σ := by
    rcases (fiber i j).eq_empty_or_nonempty with he | he
    · exact ⟨0, he ▸ Set.empty_subset _⟩
    apply triple_fiber_box (b₀ i) (bₙ i) (b₁ i) σ r 5 (p i j) (q i j) hσ (by norm_num) ray _ he
    · intro x hx
      exact hx.2.2
    intro x hx
    have small : totalRisk msg b₀ bₙ b₁ σ x < 24*r^2 := hx.1
    have mi : msg x = i := hx.2.1
    unfold totalRisk at small
    rw [mi] at small
    have h0 := risk_nonneg (b₀ i) σ 0 x
    have hn := risk_nonneg (bₙ i) σ σ x
    have h1 := risk_nonneg (b₁ i) σ 1 x
    constructor
    · nlinarith [sq_nonneg r]
    constructor <;> nlinarith [sq_nonneg r]
  choose anchor hbox using cell
  let assigned : Set State := {x | ∃ j : Fin (count (msg x)),
    mean (b₀ (msg x)) x ∈ Icc (p (msg x) j) (p (msg x) j+σ) ∧
      mean (bₙ (msg x)) x ∈ Icc (q (msg x) j) (q (msg x) j+σ)}
  have hmass : μ.real ({x | R x < 24*r^2} ∩ assigned) = μ.real {x | R x < 24*r^2} := by
    apply measureReal_congr
    filter_upwards [slots] with x hslot
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h,hslot h⟩⟩
  rw [← hmass] at mass
  have cover : {x | R x < 24*r^2} ∩ assigned ⊆ ⋃ i, ⋃ j, shear (b₀ i).action ⁻¹'
      box (anchor i j) (2*finalConst 5*r) (2*gapConst 5 1*r) σ := by
    intro x hx
    obtain ⟨j,h₀,hₙ⟩ := hx.2
    exact Set.mem_iUnion.mpr ⟨msg x, Set.mem_iUnion.mpr ⟨j, hbox (msg x) j ⟨hx.1,rfl,h₀,hₙ⟩⟩⟩
  have capacity (i : Fin N) : (count i : ℝ) ≤ bandScale n C K T * V := by
    calc
      (count i : ℝ) ≤ ∑ j, ((band i j).edges : ℝ) := by exact_mod_cast counted i
      _ ≤ ∑ j, bandScale n C K T * (band i j).vertices :=
        Finset.sum_le_sum fun j _ ↦ band_bound _ (valid i j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left (vertices i)
        unfold bandScale
        positivity
  have hc (D : ℝ) : 0 ≤ gapConst 5 D := by unfold gapConst; positivity
  have hnear := hc 1
  have hfar : 0 ≤ finalConst 5 := add_nonneg (hc _) (hc _)
  apply mass.trans
  apply (mass_from_cover μ M hM density count (fun i ↦ (b₀ i).action) anchor
    (h := 2*finalConst 5*r) (k := 2*gapConst 5 1*r) (w := σ)
    (by positivity) (by positivity) hσ.le cover capacity).trans
  exact le_of_eq (by ring)

structure ScheduleCertificate {N : ℕ} (μ : Measure State) (msg : State → Fin N) (b₀ bₙ b₁ : Fin N → Reader)
    (σ r : ℝ) (n C K T : ℕ) (V : ℝ) where
  heights : ℕ
  count : Fin N → ℕ
  p : (i : Fin N) → Fin (count i) → ℝ
  q : (i : Fin N) → Fin (count i) → ℝ
  slots : ∀ᵐ x ∂μ, totalRisk msg b₀ bₙ b₁ σ x < 24*r^2 →
    ∃ j : Fin (count (msg x)), mean (b₀ (msg x)) x ∈ Icc (p (msg x) j) (p (msg x) j+σ) ∧
      mean (bₙ (msg x)) x ∈ Icc (q (msg x) j) (q (msg x) j+σ)
  band : Fin N → Fin heights → Band
  valid : ∀ i j, (band i j).Valid n C K T
  counted : ∀ i, count i ≤ ∑ j, (band i j).edges
  vertices : ∀ i, (∑ j, ((band i j).vertices : ℝ)) ≤ V

/-- Averaging over independent protocol seeds preserves the same finite-scale lower bound
when the graph constants are uniform. The budget is on the joint law, expressed as an
iterated integral. No seed is assumed to meet the risk requirement separately. -/
theorem randomized_reader_lower {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (σ r : ℝ) (hσ : 0 < σ) (ray : r = σ^2) {N : ℕ} (msg : Ω → State → Fin N)
    (b₀ bₙ b₁ : Ω → Fin N → Reader)
    (hm : ∀ ω, Measurable (totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ))
    (hi : ∀ ω, Integrable (totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ) μ)
    (hOuter : Integrable (fun ω ↦ ∫ x, totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ x ∂μ) ν)
    (budget : ∫ ω, (∫ x, totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ x ∂μ) ∂ν ≤ 3*r^2)
    (n C K T : ℕ) (V : ℝ)
    (cert : ∀ ω, ScheduleCertificate μ (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ r n C K T V) :
    (7/8 : ℝ) ≤ N * ((bandScale n C K T * V) *
      ((4*M*finalConst 5*gapConst 5 1)*σ*r^2)) := by
  obtain ⟨ω,hω⟩ := exists_le_integral hOuter
  let c := cert ω
  exact reader_protocol_lower μ M hM density σ r hσ ray (msg ω) (b₀ ω) (bₙ ω) (b₁ ω)
    (hm ω) (hi ω) (hω.trans budget) c.count c.p c.q c.slots n C K T c.band c.valid
    c.counted V c.vertices

/-- Division-free extraction of the earlier degree-bucketing exponent. Taking
the degree-selection factor K = b² exhibits the b^48 loss after taking power 28.
The scale factors nσ and Vσ stay bounded in the written geometric reduction. -/
theorem normalized_reader_lower {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (μ : Measure State) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (σ r ε : ℝ) (hσ : 0 < σ) (ray : r = σ^2) (scale : ε = r^2) {N : ℕ}
    (msg : Ω → State → Fin N) (b₀ bₙ b₁ : Ω → Fin N → Reader)
    (hm : ∀ ω, Measurable (totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ))
    (hi : ∀ ω, Integrable (totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ) μ)
    (hOuter : Integrable (fun ω ↦ ∫ x, totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ x ∂μ) ν)
    (budget : ∫ ω, (∫ x, totalRisk (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ x ∂μ) ∂ν ≤ 3*r^2)
    (n C b T : ℕ) (V : ℝ)
    (cert : ∀ ω, ScheduleCertificate μ (msg ω) (b₀ ω) (bₙ ω) (b₁ ω) σ r n C (b^2) T V) :
    (7/8 : ℝ)^28 ≤ (2*(C:ℝ)*T^2)^4 * (b:ℝ)^48 * ((n:ℝ)*σ)^12 *
      (V*σ)^28 * (4*M*finalConst 5*gapConst 5 1)^28 * (N:ℝ)^28 * ε^25 := by
  have bound := randomized_reader_lower ν μ M hM density σ r hσ ray msg b₀ bₙ b₁
    hm hi hOuter budget n C (b^2) T V cert
  have h7 : (bandScale n C (b^2) T)^7 = 2*(C:ℝ)*(b:ℝ)^12*T^2*n^3 := by
    calc
      _ = 2*(C:ℝ)*((b^2 : ℕ):ℝ)^6*T^2*n^3 :=
        Real.rpow_inv_natCast_pow (n := 7) (by positivity) (by decide)
      _ = _ := by push_cast; ring
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/8) bound 28).trans_eq
  calc
    _ = (N:ℝ)^28 * ((bandScale n C (b^2) T)^7)^4 * V^28 *
        (4*M*finalConst 5*gapConst 5 1)^28 * σ^28 * r^56 := by ring
    _ = _ := by rw [h7, scale, ray]; ring

#print axioms normalized_reader_lower
#print axioms randomized_reader_lower
#print axioms reader_protocol_lower

#print axioms comparison
#print axioms target_expands
#print axioms triple_fiber_box
#print axioms triple_fiber_mass

end M3TripleFiber
