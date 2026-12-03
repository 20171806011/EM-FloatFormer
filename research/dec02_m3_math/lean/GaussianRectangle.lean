import TripleFiber

/-! The four witnesses need only the two physical query risks and their actual
bin midpoints. Row and column order may be independently reversed. -/

open MeasureTheory ProbabilityTheory M3Assembly M3TripleFiber M3ExpGeometry
open scoped NNReal

namespace M3GaussianRectangle

noncomputable def midpointRead (b : Reader) (σ p : ℝ) :=
  ∫ y, b.read y ∂gaussianReal p (variance σ)

noncomputable def errorSlope (L : ℝ) := 1 + 2 * Real.exp 1 + 2 * L * Real.exp (1/2)

/-- An occupied edge retains an actual source state. The physical support
$0\le s\le\log 2$ is relaxed to $0\le s\le1$. -/
structure Witness (b₀ b₁ : Reader) (σ t τ L p q : ℝ) where
  x : State
  lower : 0 ≤ x.1.1
  upper : x.1.1 ≤ 1
  bin₀ : |p - mean b₀ x| ≤ σ/2
  bin₁ : |q - mean b₁ x| ≤ σ/2
  good₀ : risk b₀ σ t x ≤ (L * σ^2)^2
  good₁ : risk b₁ σ (t+τ) x ≤ (L * σ^2)^2

private theorem at_midpoint (b : Reader) (σ t L p : ℝ) (x : State)
    (hσ : 0 < σ) (hL : 0 < L) (bin : |p - mean b x| ≤ σ/2)
    (good : risk b σ t x ≤ (L * σ^2)^2) :
    |midpointRead b σ p - label t x| ≤ (L * σ^2) * Real.exp (1/2) := by
  have hv : variance σ ≠ 0 := by
    intro h
    have hh : σ^2 = 0 := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) h
    nlinarith
  have hi : Integrable b.read (gaussianReal p (variance σ)) :=
    Integrable.of_bound b.measurable_read.aestronglyMeasurable 3
      (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using b.clipped y)
  have hi₂ : Integrable (fun y ↦ (b.read y - label t x)^2)
      (gaussianReal (mean b x) (variance σ)) := by
    have hm := b.measurable_read
    apply Integrable.of_bound (by fun_prop) ((3 + |label t x|)^2)
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨hl,hu⟩ := abs_le.mp (b.clipped y)
    exact sq_le_sq' (by linarith [le_abs_self (label t x)])
      (by linarith [neg_abs_le (label t x)])
  have hgap : (p - mean b x)^2 ≤ (1 : ℝ)^2 * (variance σ : ℝ) := by
    change _ ≤ 1^2 * σ^2
    rw [one_pow, one_mul]
    obtain ⟨hl,hu⟩ := abs_le.mp bin
    exact sq_le_sq' (by linarith) (by linarith)
  simpa [midpointRead] using M3Gaussian.reader_midpoint b.read (mean b x) p (label t x)
    (L * σ^2) 1 hv (by positivity) hi hi₂ good hgap

private theorem compact_target (s t : ℝ) (hs : s ≤ 1) (ht : |t| ≤ 1) :
    |target (s+t) - target s| ≤ (1 + 2 * Real.exp 1) * |t| := by
  have h := Real.abs_exp_sub_one_le ht
  have e := mul_le_mul_of_nonneg_left h (Real.exp_pos s).le
  have a := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (abs_nonneg t)
  rw [show target (s+t) - target s = t + Real.exp s * (Real.exp t-1) by
    simp only [target, Real.exp_add]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (Real.exp_pos s)]
  nlinarith only [e, a]

/-- Displacement of the nominal shear coordinate and approximation to its
scaled difference of two actual Gaussian midpoint readers. -/
theorem edge_label {b₀ b₁ : Reader} {σ t τ L p q : ℝ}
    (w : Witness b₀ b₁ σ t τ L p q) (hσ : 0 < σ) (hL : 0 < L)
    (ht : σ ≤ τ) (hgap : σ < |b₁.action-b₀.action|) :
    -1 ≤ (p-q)/(b₁.action-b₀.action) ∧
    |target ((p-q)/(b₁.action-b₀.action)) - (midpointRead b₀ σ p / τ - midpointRead b₁ σ q / τ)| ≤
      errorSlope L * (σ/|b₁.action-b₀.action|) := by
  let δ := b₁.action-b₀.action
  let s := (p-q)/δ
  change -1 ≤ s ∧ _ ≤ errorSlope L * (σ/|δ|)
  have hd : 0 < |δ| := hσ.trans hgap
  have hd0 := abs_pos.mp hd
  have hd1 : |δ| ≤ 1 := by
    dsimp [δ]
    apply abs_le.mpr
    exact ⟨by linarith [b₀.legal.2,b₁.legal.1], by linarith [b₀.legal.1,b₁.legal.2]⟩
  have distance : |s-w.x.1.1| ≤ σ/|δ| := by
    have ident : s-w.x.1.1 = ((p-mean b₀ w.x)-(q-mean b₁ w.x))/δ := by
      apply (eq_div_iff hd0).mpr
      dsimp only [s]
      rw [sub_mul, div_mul_cancel₀ _ hd0]
      dsimp [mean, δ]
      ring
    rw [ident, abs_div]
    apply div_le_div_of_nonneg_right _ hd.le
    obtain ⟨ha,hb⟩ := abs_le.mp w.bin₀
    obtain ⟨hc,hf⟩ := abs_le.mp w.bin₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have unit : σ/|δ| ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hgap.le)
  have coord := compact_target w.x.1.1 (s-w.x.1.1) w.upper (distance.trans unit)
  rw [show w.x.1.1 + (s-w.x.1.1) = s by ring] at coord
  have curved := coord.trans (mul_le_mul_of_nonneg_left distance (by positivity))
  have hτ := hσ.trans_le ht
  have left := at_midpoint b₀ σ t L p w.x hσ hL w.bin₀ w.good₀
  have right := at_midpoint b₁ σ (t+τ) L q w.x hσ hL w.bin₁ w.good₁
  have data : |target w.x.1.1 - (midpointRead b₀ σ p / τ - midpointRead b₁ σ q / τ)| ≤
      (2*L*Real.exp (1/2))*σ := by
    let A := midpointRead b₀ σ p
    let B := midpointRead b₁ σ q
    change |target w.x.1.1 - (A/τ-B/τ)| ≤ _
    rw [show target w.x.1.1 - (A/τ-B/τ) =
        ((B-label (t+τ) w.x)-(A-label t w.x))/τ by
      apply (eq_div_iff hτ.ne').mpr
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hτ.ne', div_mul_cancel₀ _ hτ.ne']
      dsimp [label]; ring]
    rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    obtain ⟨ha,hb⟩ := abs_le.mp left
    obtain ⟨hc,hf⟩ := abs_le.mp right
    change -(L*σ^2*Real.exp (1/2)) ≤ A-label t w.x at ha
    change A-label t w.x ≤ _ at hb
    change -(L*σ^2*Real.exp (1/2)) ≤ B-label (t+τ) w.x at hc
    change B-label (t+τ) w.x ≤ _ at hf
    have scale : 2 * (L * σ ^ 2 * Real.exp (1 / 2)) ≤ 2 * L * Real.exp (1 / 2) * σ * τ := by
      have hst : σ ^ 2 ≤ σ * τ := by rw [sq]; exact mul_le_mul_of_nonneg_left ht hσ.le
      have hpos : 0 ≤ 2 * L * Real.exp (1 / 2) := by positivity
      calc 2 * (L * σ ^ 2 * Real.exp (1 / 2))
          = (2 * L * Real.exp (1 / 2)) * σ ^ 2 := by ring
        _ ≤ (2 * L * Real.exp (1 / 2)) * (σ * τ) := mul_le_mul_of_nonneg_left hst hpos
        _ = 2 * L * Real.exp (1 / 2) * σ * τ := by ring
    apply abs_le.mpr
    constructor <;> linarith only [ha,hb,hc,hf,scale]
  have base : σ ≤ σ/|δ| := (le_div_iff₀ hd).mpr (by
    simpa using mul_le_mul_of_nonneg_left hd1 hσ.le)
  have data' := data.trans (mul_le_mul_of_nonneg_left base (by positivity))
  refine ⟨by linarith [(abs_le.mp (distance.trans unit)).1,w.lower], ?_⟩
  apply (abs_sub_le (target s) (target w.x.1.1) _).trans
  exact (add_le_add curved data').trans_eq (by unfold errorSlope; ring)

/-- Real physical bin displacements. For centers on a sigma-spaced lattice,
division by sigma squared gives the row-gap times column-gap bound R1. -/
theorem physical_side_product (b₀ b₁ : Reader) (σ t τ L p p' q q' : ℝ)
    (hσ : 0 < σ) (hL : 0 < L) (ht : σ ≤ τ)
    (hgap : σ < |b₁.action-b₀.action|)
    (hX : 0 ≤ (p'-p)/(b₁.action-b₀.action))
    (hY : 0 ≤ (q-q')/(b₁.action-b₀.action))
    (w₀ : Witness b₀ b₁ σ t τ L p q) (w₁ : Witness b₀ b₁ σ t τ L p' q)
    (w₂ : Witness b₀ b₁ σ t τ L p q') (w₃ : Witness b₀ b₁ σ t τ L p' q') :
    Real.exp (-1) * |p'-p| * |q-q'| ≤ 4 * errorSlope L * σ * |b₁.action-b₀.action| := by
  let δ := b₁.action-b₀.action
  let s := (p-q)/δ
  let X := (p'-p)/δ
  let Y := (q-q')/δ
  have hd : 0 < |δ| := hσ.trans hgap
  have hδ := abs_pos.mp hd
  have base := edge_label w₀ hσ hL ht hgap
  have row := (edge_label w₁ hσ hL ht hgap).2
  have col := (edge_label w₂ hσ hL ht hgap).2
  have diag := (edge_label w₃ hσ hL ht hgap).2
  have idX : (p'-q)/(b₁.action-b₀.action) = s+X := by dsimp [s,X,δ]; ring
  have idY : (p-q')/(b₁.action-b₀.action) = s+Y := by dsimp [s,Y,δ]; ring
  have idXY : (p'-q')/(b₁.action-b₀.action) = s+X+Y := by dsimp [s,X,Y,δ]; ring
  rw [idX] at row
  rw [idY] at col
  rw [idXY] at diag
  have curvature := noisy_rectangle s X Y _ _ _ _ _ base.1 hX hY base.2 row col diag
  have xphysical : X * |δ| = |p'-p| := by
    rw [← abs_of_nonneg (show 0 ≤ X from hX), ← abs_mul]
    exact congrArg abs (div_mul_cancel₀ _ hδ)
  have yphysical : Y * |δ| = |q-q'| := by
    rw [← abs_of_nonneg (show 0 ≤ Y from hY), ← abs_mul]
    exact congrArg abs (div_mul_cancel₀ _ hδ)
  calc
    _ = (Real.exp (-1)*X*Y)*|δ|^2 := by rw [← xphysical, ← yphysical]; ring
    _ ≤ (4 * (errorSlope L * (σ/|δ|)))*|δ|^2 :=
      mul_le_mul_of_nonneg_right curvature (sq_nonneg _)
    _ = 4 * errorSlope L * σ * |δ| := by
      have hmul : σ / |δ| * |δ| = σ := div_mul_cancel₀ σ hd.ne'
      calc (4 * (errorSlope L * (σ / |δ|))) * |δ| ^ 2
          = 4 * errorSlope L * (σ / |δ| * |δ|) * |δ| := by ring
        _ = 4 * errorSlope L * σ * |δ| := by rw [hmul]

/-- Unordered form for actual occupied graph rectangles. The four cases
independently orient the two bin axes for either sign of the action gap. -/
theorem side_product (b₀ b₁ : Reader) (σ t τ L p p' q q' : ℝ)
    (hσ : 0 < σ) (hL : 0 < L) (ht : σ ≤ τ)
    (hgap : σ < |b₁.action-b₀.action|)
    (w₀ : Witness b₀ b₁ σ t τ L p q) (w₁ : Witness b₀ b₁ σ t τ L p' q)
    (w₂ : Witness b₀ b₁ σ t τ L p q') (w₃ : Witness b₀ b₁ σ t τ L p' q') :
    Real.exp (-1) * |p'-p| * |q-q'| ≤ 4 * errorSlope L * σ * |b₁.action-b₀.action| := by
  let δ := b₁.action-b₀.action
  have swap (a b : ℝ) (h : ¬ 0 ≤ (a-b)/δ) : 0 ≤ (b-a)/δ := by
    rw [show (b-a)/δ = -((a-b)/δ) by ring]
    linarith
  by_cases X : 0 ≤ (p'-p)/δ
  · by_cases Y : 0 ≤ (q-q')/δ
    · exact physical_side_product b₀ b₁ σ t τ L p p' q q' hσ hL ht hgap X Y w₀ w₁ w₂ w₃
    · simpa only [abs_sub_comm q' q] using physical_side_product b₀ b₁ σ t τ L
        p p' q' q hσ hL ht hgap X (swap _ _ Y) w₂ w₃ w₀ w₁
  · by_cases Y : 0 ≤ (q-q')/δ
    · simpa only [abs_sub_comm p p'] using physical_side_product b₀ b₁ σ t τ L
        p' p q q' hσ hL ht hgap (swap _ _ X) Y w₁ w₀ w₃ w₂
    · simpa only [abs_sub_comm p p', abs_sub_comm q' q] using physical_side_product
        b₀ b₁ σ t τ L p' p q' q hσ hL ht hgap (swap _ _ X) (swap _ _ Y) w₃ w₂ w₁ w₀

#print axioms edge_label
#print axioms physical_side_product
#print axioms side_product

end M3GaussianRectangle
