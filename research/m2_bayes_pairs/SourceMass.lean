import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical residual coordinates, complete translated grid cells, and
finite-additive lower bounds in the original source measure. -/

open MeasureTheory Set
namespace M2PairSource

abbrev State := (ℝ × ℝ) × ℝ

/-- On a fixed anchor and residual bin this sends (s,v,z) to (s,v,e).
The same identity also holds for shears varying measurably with (s,v). -/
theorem fiber_translate (b : ℝ × ℝ → ℝ) (hb : Measurable b) :
    MeasurePreserving (fun x : State => (x.1, b x.1 + x.2)) volume volume := by
  apply (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
    (g := fun sv z => b sv + z)
  · exact (hb.comp measurable_fst).add measurable_snd
  · exact Filter.Eventually.of_forall (fun sv => map_add_left_eq_self volume (b sv))

theorem residual_preimage (d Q : ℝ) {A : Set State} (hA : MeasurableSet A) :
    volume ((fun x : State => (x.1, x.2-d*x.1.2-Q)) ⁻¹' A) = volume A := by
  have h := fiber_translate (fun sv : ℝ × ℝ => -d*sv.2-Q)
    ((measurable_const.mul measurable_snd).sub measurable_const)
  simpa only [show (fun x : State => (x.1, -d*x.1.2-Q+x.2)) =
      (fun x : State => (x.1, x.2-d*x.1.2-Q)) by
    funext x; congr 1; ring] using h.measure_preimage hA.nullMeasurableSet

/-- A normalized residual fibre has coordinate 2e/δ. Pulling an arbitrary
measurable joint event back to the physical state supplies exactly δ/2. -/
theorem normalized_residual (d Q : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set State}
    (hA : MeasurableSet A) :
    volume ((fun x : State => (x.1, (2/δ)*(x.2-d*x.1.2-Q))) ⁻¹' A) =
      ENNReal.ofReal (δ/2) * volume A := by
  let k : State → State := fun x => (x.1,(2/δ)*x.2)
  have hk : Measurable k := measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have hpre := residual_preimage d Q (hk hA)
  change _ = volume (k ⁻¹' A) at hpre
  change volume ((fun x : State => (x.1, x.2-d*x.1.2-Q)) ⁻¹' (k ⁻¹' A)) = _
  rw [hpre]
  have hsc : MeasurePreserving k volume
      ((volume : Measure (ℝ × ℝ)).prod (ENNReal.ofReal (δ/2) • (volume : Measure ℝ))) := by
    apply (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun _ z => (2/δ)*z)
    · exact measurable_const.mul measurable_snd
    · apply Filter.Eventually.of_forall
      intro sv
      have hpos : 0 < 2/δ := by positivity
      rw [Real.map_volume_mul_left hpos.ne', inv_div, abs_of_pos (by positivity : 0 < δ/2)]
  rw [hsc.measure_preimage hA.nullMeasurableSet, Measure.prod_smul_right]
  rfl

/-- Half-open bins make distinct physical tiles genuinely disjoint. -/
def cell (b h : ℝ) (i : ℤ) : Set ℝ :=
  Ico (b + (i:ℝ)*h) (b + ((i:ℝ)+1)*h)

noncomputable def full (b h L U : ℝ) : Finset ℤ :=
  Finset.Ico ⌈(L-b)/h⌉ ⌊(U-b)/h⌋

theorem mem_full {b h L U : ℝ} (hh : 0 < h) (i : ℤ) :
    i ∈ full b h L U ↔ L ≤ b + (i:ℝ)*h ∧ b + ((i:ℝ)+1)*h ≤ U := by
  rw [full, Finset.mem_Ico]
  have hr : i < ⌊(U-b)/h⌋ ↔ i+1 ≤ ⌊(U-b)/h⌋ := by omega
  rw [hr, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh]
  push_cast
  constructor <;> rintro ⟨ha,hc⟩ <;> constructor <;> linarith

/-- At most two bin widths are lost, with arbitrary origin and no alignment
assumption. This also applies when the interval has no complete bin. -/
theorem full_width (b L U : ℝ) {h : ℝ} (hh : 0 < h) :
    U-L-2*h ≤ ((full b h L U).card:ℝ)*h := by
  let n := ⌈(L-b)/h⌉
  let m := ⌊(U-b)/h⌋
  have hc : (m:ℝ) - (n:ℝ) ≤ ((full b h L U).card:ℝ) := by
    rw [full, Int.card_Ico]
    exact_mod_cast Int.self_le_toNat (m-n)
  have hl : (n:ℝ) < (L-b)/h + 1 := Int.ceil_lt_add_one _
  have hu : (U-b)/h - 1 < (m:ℝ) := Int.sub_one_lt_floor _
  have hl' := (lt_div_iff₀ hh).mp (show (n:ℝ)-1 < (L-b)/h by linarith)
  have hu' := (div_lt_iff₀ hh).mp (show (U-b)/h < (m:ℝ)+1 by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hc hh.le]

theorem cell_unique {b h x : ℝ} (hh : 0 < h) {i j : ℤ}
    (hi : x ∈ cell b h i) (hj : x ∈ cell b h j) : i = j := by
  have sorted {m n : ℤ} (hm : x ∈ cell b h m) (hn : x ∈ cell b h n) : ¬m<n := by
    intro hlt
    have hm' : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    have hx := hm.2
    have hy := hn.1
    linarith [mul_le_mul_of_nonneg_right hm' hh.le]
  exact le_antisymm (le_of_not_gt (sorted hj hi)) (le_of_not_gt (sorted hi hj))

/-- The quantizer slope may differ between anchors. -/
def tile (b q h δ : ℝ) (d : ℤ → ℝ) (k : ℤ × ℤ) : Set State :=
  {x | x.1.1 ∈ cell b h k.1 ∧ x.2-d k.1*x.1.2 ∈ cell q δ k.2}

theorem tile_disjoint {b q h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (d : ℤ → ℝ) {i j : ℤ × ℤ} (hne : i ≠ j) :
    Disjoint (tile b q h δ d i) (tile b q h δ d j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  have h₁ := cell_unique hh hi.1 hj.1
  have h₂ := hi.2
  rw [h₁] at h₂
  exact hne (Prod.ext h₁ (cell_unique hδ h₂ hj.2))

/-- Per-bin subsets of the same target may depend on both queries. Their
masses add before taking a lower bound on the original physical event E. -/
theorem source_grid_lower (μ : Measure State) {b q h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (d : ℤ → ℝ) (idx : Finset (ℤ × ℤ)) (good : ℤ × ℤ → Set State)
    (E : Set State) (hE : μ E ≠ ⊤) (c : ℝ)
    (hm : ∀ i ∈ idx, MeasurableSet (good i))
    (ht : ∀ i ∈ idx, good i ⊆ tile b q h δ d i)
    (sub : ∀ i ∈ idx, good i ⊆ E)
    (mass : ∀ i ∈ idx, c*h*δ ≤ μ.real (good i)) :
    (idx.card:ℝ)*(c*h*δ) ≤ μ.real E := by
  have hd : (↑idx : Set (ℤ × ℤ)).PairwiseDisjoint good :=
    fun i hi j hj hne => (tile_disjoint hh hδ d hne).mono (ht i hi) (ht j hj)
  have hfin (i) (hi : i ∈ idx) : μ (good i) ≠ ⊤ :=
    ne_top_of_le_ne_top hE (measure_mono (sub i hi))
  have hu : (⋃ i ∈ idx, good i) ⊆ E := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨i,hi,hx⟩
    exact sub i hi hx
  calc
    _ = ∑ _i ∈ idx, c*h*δ := by simp
    _ ≤ ∑ i ∈ idx, μ.real (good i) := Finset.sum_le_sum mass
    _ = μ.real (⋃ i ∈ idx, good i) := (measureReal_biUnion_finset hd hm hfin).symm
    _ ≤ μ.real E := measureReal_mono hu hE

/-- Multiply the two retained full-grid widths. Taking h,δ at most a
quarter of their respective fixed interval lengths leaves a fixed mass. -/
theorem two_grid_widths (b q L U A B : ℝ) {h δ c : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hc : 0 ≤ c) (hs : 0 ≤ U-L-2*h) (hq : 0 ≤ B-A-2*δ) :
    c*(U-L-2*h)*(B-A-2*δ) ≤
      (((full b h L U) ×ˢ (full q δ A B)).card:ℝ)*(c*h*δ) := by
  have bounds (x y m n : ℝ) (hm : x ≤ m*h) (hn : y ≤ n*δ) (hx : 0 ≤ x)
      (hy : 0 ≤ y) : c*x*y ≤ m*n*(c*h*δ) := by
    calc
      c*x*y = c*(x*y) := by ring
      _ ≤ c*((m*h)*(n*δ)) := mul_le_mul_of_nonneg_left (mul_le_mul hm hn hy (hx.trans hm)) hc
      _ = _ := by ring
  rw [Finset.card_product, Nat.cast_mul]
  exact bounds _ _ _ _ (full_width b L U hh) (full_width q A B hδ) hs hq

#print axioms fiber_translate
#print axioms residual_preimage
#print axioms normalized_residual
#print axioms mem_full
#print axioms full_width
#print axioms cell_unique
#print axioms tile_disjoint
#print axioms source_grid_lower
#print axioms two_grid_widths

end M2PairSource
