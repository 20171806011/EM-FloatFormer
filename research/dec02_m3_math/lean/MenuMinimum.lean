import TripleFiber
import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory Set M3Assembly M3TripleFiber M3ExpGeometry
open scoped ENNReal

namespace M3Minimum

structure Code (N : ℕ) where
  message : State → Fin N
  reader : Fin N → ℝ → Reader

noncomputable def loss {N : ℕ} (code : Code N) (σ t : ℝ) (x : State) : ℝ :=
  risk (code.reader (code.message x) t) σ t x

/-- A seed is drawn independently of the state. The displayed iterated integral
averages first over fresh sensor noise, then over the source, then the seed. -/
def Feasible (μ : Measure State) (menu : Set ℝ) (σ r : ℝ) (N : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω) (_ : IsProbabilityMeasure law)
    (codes : Ω → Code N),
    Measurable (fun z : Ω × State ↦ (codes z.1).message z.2) ∧
    (∀ t ∈ menu, ∀ i, Measurable (fun ω ↦ ((codes ω).reader i t).action) ∧
      Measurable (fun z : Ω × ℝ ↦ ((codes z.1).reader i t).read z.2)) ∧
    ∀ t ∈ menu,
      (∀ ω, Measurable (loss (codes ω) σ t)) ∧
      (∀ ω, Integrable (loss (codes ω) σ t) μ) ∧
      Integrable (fun ω ↦ ∫ x, loss (codes ω) σ t x ∂μ) law ∧
      (∫ ω, ∫ x, loss (codes ω) σ t x ∂μ ∂law) ≤ r^2

noncomputable def Nstar (μ : Measure State) (menu : Set ℝ) (σ r : ℝ) : ℕ :=
  sInf {N | Feasible μ menu σ r N}

private theorem bin_exists {x σ : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hs : 0 < σ) :
    ∃ i : Fin (⌈1/σ⌉₊+1), x ∈ Icc ((i:ℝ)*σ) ((i:ℝ)*σ+σ) := by
  let i := ⌊x/σ⌋₊
  have hi : i ≤ ⌈1/σ⌉₊ := (Nat.floor_le_floor (div_le_div_of_nonneg_right hx.2 hs.le)).trans
    (Nat.floor_le_ceil _)
  refine ⟨⟨i, Nat.lt_succ_of_le hi⟩, (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hx.1 hs.le)), ?_⟩
  have h := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (x/σ))
  change x ≤ (i:ℝ)*σ+σ
  dsimp [i]
  linarith

private theorem bin_dist {x y p σ : ℝ} (hx : x ∈ Icc p (p+σ)) (hy : y ∈ Icc p (p+σ)) :
    |x-y| ≤ σ := abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩

private theorem expand (s t : ℝ) : |s-t| ≤ |target s-target t| := by
  have mono : Monotone Real.exp := fun _ _ h ↦ Real.exp_le_exp.mpr h
  unfold target
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (add_le_add h (mono h)))]
    linarith [mono h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (add_le_add h (mono h)))]
    linarith [mono h]

/-- An unconditional two-endpoint packing bound. The support and bounded density
are properties of the source. The code may choose arbitrary legal actions. -/
theorem feasible_endpoint_bound (μ : Measure State) [IsProbabilityMeasure μ]
    {M σ r : ℝ} (hM : 0 ≤ M) (hs : 0 < σ) (hr : 0 < r)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (support : ∀ᵐ x ∂μ, x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1)
    {menu : Set ℝ} (t0 : 0 ∈ menu) (t1 : 1 ∈ menu) {N : ℕ} (ok : Feasible μ menu σ r N) :
    (7/8 : ℝ) ≤ N * ((⌈1/σ⌉₊+1 : ℕ)^2 : ℕ) * (8*M*(gapConst 5 2)^2*σ*r^2) := by
  obtain ⟨Ω,mΩ,law,prob,codes,_,_,legal⟩ := ok
  obtain ⟨hm0,hi0,hf0,he0⟩ := legal 0 t0
  obtain ⟨hm1,hi1,hf1,he1⟩ := legal 1 t1
  obtain ⟨ω,hω⟩ := exists_le_integral (hf0.add hf1)
  simp only [Pi.add_apply] at hω
  rw [integral_add hf0 hf1] at hω
  let C := codes ω
  let R := fun x ↦ loss C σ 0 x + loss C σ 1 x
  have nn (t : ℝ) (x : State) : 0 ≤ loss C σ t x := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hb : (∫ x, R x ∂μ) ≤ 3*r^2 := by
    rw [show (∫ x, R x ∂μ) = _ from integral_add (hi0 ω) (hi1 ω)]
    change (∫ x, loss C σ 0 x ∂μ) + (∫ x, loss C σ 1 x ∂μ) ≤ _ at hω
    linarith [sq_nonneg r]
  have mass := retained_mass μ R ((hm0 ω).add (hm1 ω)) ((hi0 ω).add (hi1 ω))
    (fun x ↦ add_nonneg (nn 0 x) (nn 1 x)) hr hb
  let G : Set State := {x | R x < 24*r^2 ∧ x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1}
  have gm : (7/8 : ℝ) ≤ μ.real G := by
    apply mass.trans_eq
    apply measureReal_congr
    filter_upwards [support] with x hx
    exact ⟨fun h ↦ ⟨h,hx⟩, fun h ↦ h.1⟩
  let B := ⌈1/σ⌉₊+1
  let cell (i : Fin N) (j k : Fin B) : Set State :=
    {x | x ∈ G ∧ C.message x = i ∧ x.1.1 ∈ Icc ((j:ℝ)*σ) ((j:ℝ)*σ+σ) ∧
      x.2 ∈ Icc ((k:ℝ)*σ) ((k:ℝ)*σ+σ)}
  let g := gapConst 5 2
  have hg : 0 ≤ g := by dsimp [g,gapConst]; positivity
  have each (i : Fin N) (j k : Fin B) : μ.real (cell i j k) ≤ 8*M*g^2*σ*r^2 := by
    rcases (cell i j k).eq_empty_or_nonempty with empty | ⟨y,hy⟩
    · rw [empty, measureReal_empty]; positivity
    let base : State := ((y.1.1-2*g*r,y.1.2-g*r),(k:ℝ)*σ)
    have inside : cell i j k ⊆ shear 0 ⁻¹' box base (4*g*r) (2*g*r) σ := by
      intro x hx
      have compare (t : ℝ) (ht : t = 0 ∨ t = 1) : |label t x - label t y| ≤ g*r := by
        let b := C.reader i t
        have near (z : State) (hz : z ∈ cell i j k) : risk b σ t z ≤ (5*r)^2 := by
          have hh : loss C σ 0 z + loss C σ 1 z < 24*r^2 := hz.1.1
          have he : risk b σ t z = loss C σ t z := by simp only [loss, hz.2.1, b]
          rw [he]
          rcases ht with h|h <;> rw [h] <;> nlinarith [nn 0 z, nn 1 z, sq_nonneg r]
        apply comparison b σ r t 5 2 hs hr (by norm_num) x y (near x hx) (near y hy)
        rw [show mean b x-mean b y = (x.2-y.2)-b.action*(x.1.1-y.1.1) by unfold mean; ring]
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_of_nonneg b.legal.1]
        have h := mul_le_mul b.legal.2 (bin_dist hx.2.2.1 hy.2.2.1) (abs_nonneg _) (by norm_num)
        linarith [bin_dist hx.2.2.2 hy.2.2.2]
      have h0 := compare 0 (Or.inl rfl)
      have h1 := compare 1 (Or.inr rfl)
      simp only [label, zero_mul, one_mul, sub_zero] at h0 h1
      have ds : |x.1.1-y.1.1| ≤ 2*g*r := by
        apply (expand _ _).trans
        obtain ⟨lo,hi⟩ := abs_le.mp h0
        obtain ⟨lo',hi'⟩ := abs_le.mp h1
        apply abs_le.mpr; constructor <;> linarith
      obtain ⟨sl,su⟩ := abs_le.mp ds
      obtain ⟨zl,zu⟩ := abs_le.mp h0
      change (((_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)) ∧ _)
      refine ⟨⟨⟨by change y.1.1-2*g*r ≤ x.1.1; linarith,
        by change x.1.1 ≤ y.1.1-2*g*r+4*g*r; linarith⟩,
        ⟨by change y.1.2-g*r ≤ x.1.2; linarith,
        by change x.1.2 ≤ y.1.2-g*r+2*g*r; linarith⟩⟩, ?_⟩
      simpa [shear,base] using hx.2.2.2
    apply (measureReal_mono inside).trans
    apply (shear_box_mass μ M hM density 0 base (h := 4*g*r) (k := 2*g*r) (w := σ)
      (by positivity) (by positivity) hs.le).trans
    exact le_of_eq (by ring)
  have cover : G ⊆ ⋃ i, ⋃ q : Fin B × Fin B, cell i q.1 q.2 := by
    intro x hx
    obtain ⟨j,hj⟩ := bin_exists hx.2.1 hs
    obtain ⟨k,hk⟩ := bin_exists hx.2.2 hs
    exact mem_iUnion.mpr ⟨C.message x, mem_iUnion.mpr ⟨(j,k),hx,rfl,hj,hk⟩⟩
  apply gm.trans ((measureReal_mono cover).trans ((measureReal_iUnion_fintype_le _).trans ?_))
  calc
    _ ≤ ∑ _i : Fin N, ∑ _q : Fin B × Fin B, 8*M*g^2*σ*r^2 :=
      Finset.sum_le_sum fun i _ ↦ (measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun q _ ↦ each i q.1 q.2)
    _ = _ := by simp [B, g, pow_two, mul_assoc]

/-- Applies to {0,σ,1} and every uniform grid with P ≥ 1, even with independent seeds. -/
theorem minimum_endpoint_bound (μ : Measure State) [IsProbabilityMeasure μ]
    {M σ r : ℝ} (hM : 0 ≤ M) (hs : 0 < σ) (hr : 0 < r)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (support : ∀ᵐ x ∂μ, x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1)
    {menu : Set ℝ} (t0 : 0 ∈ menu) (t1 : 1 ∈ menu)
    (attainable : ∃ N, Feasible μ menu σ r N) :
    (7/8 : ℝ) ≤ Nstar μ menu σ r * ((⌈1/σ⌉₊+1 : ℕ)^2 : ℕ) *
      (8*M*(gapConst 5 2)^2*σ*r^2) :=
  feasible_endpoint_bound μ hM hs hr density support t0 t1
    (Nat.sInf_mem (s := {N | Feasible μ menu σ r N}) attainable)

def movingTriple (σ : ℝ) : Set ℝ := {0, σ, 1}

def uniformGrid (P : ℕ) : Set ℝ := {t | ∃ j : ℕ, j ≤ P ∧ t = (j:ℝ)/P}

/-- Explicit minima at the two actual menus, with no graph or packing hypotheses. -/
theorem triple_and_grid_minima (μ : Measure State) [IsProbabilityMeasure μ]
    {M σ r : ℝ} (hM : 0 < M) (hs : 0 < σ) (hr : 0 < r)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (support : ∀ᵐ x ∂μ, x.1.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1)
    {P : ℕ} (hP : 0 < P)
    (triple : ∃ N, Feasible μ (movingTriple σ) σ r N)
    (grid : ∃ N, Feasible μ (uniformGrid P) σ r N) :
    (7/8 : ℝ) / (((⌈1/σ⌉₊+1 : ℕ):ℝ)^2 * (8*M*(gapConst 5 2)^2*σ*r^2)) ≤
      min (Nstar μ (movingTriple σ) σ r : ℝ) (Nstar μ (uniformGrid P) σ r : ℝ) := by
  have ht := minimum_endpoint_bound μ hM.le hs hr density support
    (menu := movingTriple σ) (by simp [movingTriple]) (by simp [movingTriple]) triple
  have hz : (0:ℝ) ∈ uniformGrid P := ⟨0, Nat.zero_le _, by simp⟩
  have he : (1:ℝ) ∈ uniformGrid P := ⟨P, le_rfl, (div_self (by exact_mod_cast hP.ne' : (P:ℝ) ≠ 0)).symm⟩
  have hu := minimum_endpoint_bound μ hM.le hs hr density support hz he grid
  have hp : 0 < gapConst 5 2 := by unfold gapConst; positivity
  apply le_min <;> apply (div_le_iff₀ (by positivity)).mpr
  · simpa [mul_assoc] using ht
  · simpa [mul_assoc] using hu

#print axioms feasible_endpoint_bound
#print axioms minimum_endpoint_bound
#print axioms triple_and_grid_minima
end M3Minimum
