import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace FibreGame

/- Finite profiles. The measurable-range and separation steps are written. -/
variable {I Y : Type*} [Fintype I] [Fintype Y]

theorem weighted_cap (weights cost : I → ℝ) (v : ℝ) (hn : ∀ i, 0 ≤ weights i)
    (h1 : ∑ i, weights i = 1) (hv : ∀ i, cost i ≤ v) :
    ∑ i, weights i * cost i ≤ v := by
  calc
    _ ≤ ∑ i, weights i * v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hn i)
    _ = v := by rw [← Finset.sum_mul,h1,one_mul]

theorem bounded_factor (μ : Y → ℝ) (cost : Y → I → ℝ) (envelope : Y → ℝ) (v : ℝ)
    (hm : ∀ y, 0 ≤ μ y) (he : ∀ y, envelope y ≤ ∑ i, cost y i)
    (hv : ∀ i, ∑ y, μ y * cost y i ≤ v) :
    ∑ y, μ y * envelope y ≤ Fintype.card I * v := by
  calc
    _ ≤ ∑ y, μ y * (∑ i, cost y i) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (he y) (hm y)
    _ = ∑ i, ∑ y, μ y * cost y i := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _ : I, v := Finset.sum_le_sum fun i _ => hv i
    _ = _ := by simp

theorem finite_dual (μ : Y → ℝ) (cost : Y → I → ℝ) (weights : I → ℝ)
    (moment floor : Y → ℝ) (θ b v : ℝ)
    (hm : ∀ y, 0 ≤ μ y) (hn : ∀ i, 0 ≤ weights i) (h1 : ∑ i, weights i = 1)
    (hfloor : ∀ y, floor y ≤ (∑ i, weights i * cost y i) + θ * moment y)
    (hcon : ∑ y, μ y * moment y = b) (hv : ∀ i, ∑ y, μ y * cost y i ≤ v) :
    (∑ y, μ y * floor y) - θ * b ≤ v := by
  have h := weighted_cap weights (fun i => ∑ y, μ y * cost y i) v hn h1 hv
  have hcross : ∑ y, μ y * (∑ i, weights i * cost y i) =
      ∑ i, weights i * (∑ y, μ y * cost y i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro y _
    ring
  have hsum : ∑ y, μ y * (θ * moment y) = θ*b := by
    rw [← hcon, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    ring
  have main : ∑ y, μ y * floor y ≤
      ∑ y, μ y * ((∑ i, weights i * cost y i) + θ * moment y) :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfloor y) (hm y)
  simp only [mul_add,Finset.sum_add_distrib] at main
  rw [hcross,hsum] at main
  linarith

/- m positive conditional atoms at each observed feature. -/
section Occupancy
variable [DecidableEq I]

def wt (p δ : ℝ) (s i : I) := p + if i=s then δ else 0

def fee (p δ : ℝ) (S : Finset I) (s : I) :=
  |(∑ i ∈ S, wt p δ s i) - p|

omit [Fintype I] in
theorem wt_pos {p δ : ℝ} (hp : 0 < p) (hd : 0 ≤ δ) (s i : I) :
    0 < wt p δ s i := by
  unfold wt
  split <;> linarith

theorem wt_sum {p δ : ℝ} (hr : Fintype.card I * p + δ = 1) (s : I) :
    ∑ i, wt p δ s i = 1 := by
  simpa [wt, Finset.sum_add_distrib] using hr

omit [Fintype I] in
theorem event_sum (p δ : ℝ) (S : Finset I) (s : I) :
    (∑ i ∈ S, wt p δ s i) = S.card*p + if s ∈ S then δ else 0 := by
  simp [wt,Finset.sum_add_distrib]

omit [Fintype I] in
theorem singleton_fee {δ : ℝ} (p : ℝ) (hδ : 0 ≤ δ) (j s : I) :
    fee p δ {j} s = if j=s then δ else 0 := by
  unfold fee
  simp only [Finset.sum_singleton,wt,add_sub_cancel_left]
  split <;> simp [abs_of_nonneg hδ]

omit [Fintype I] in
theorem assigned_cost {δ p : ℝ} (hp : δ ≤ p) (hd : 0 ≤ δ) (S : Finset I)
    [Nonempty I] : ∃ j : I, ∀ s, fee p δ {j} s ≤ fee p δ S s := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    obtain ⟨j⟩ := ‹Nonempty I›
    refine ⟨j,?_⟩
    intro s
    rw [singleton_fee p hd]
    unfold fee
    simp only [Finset.sum_empty,zero_sub,abs_neg,abs_of_nonneg (hd.trans hp)]
    split <;> linarith
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,?_⟩
    intro s
    rw [singleton_fee p hd]
    by_cases hs : j=s
    · subst s
      rw [ite_eq_left rfl]
      unfold fee
      rw [event_sum,ite_eq_left hj]
      have hc : (1:ℝ) ≤ S.card := by
        exact_mod_cast (Finset.one_le_card.mpr ⟨j,hj⟩)
      apply le_trans _ (le_abs_self _)
      nlinarith
    · rw [ite_eq_right hs]
      apply abs_nonneg

theorem singleton_charge {δ : ℝ} (p : ℝ) (hδ : 0 ≤ δ) (j : I) :
    ∑ s, fee p δ {j} s = δ := by
  simp [singleton_fee p hδ]

theorem total_cost {δ p : ℝ} (hp : δ ≤ p) (hd : 0 ≤ δ) (S : Finset I)
    [Nonempty I] : δ ≤ ∑ s, fee p δ S s := by
  obtain ⟨j,hj⟩ := assigned_cost hp hd S
  calc
    δ = ∑ s, fee p δ {j} s := (singleton_charge p hd j).symm
    _ ≤ _ := Finset.sum_le_sum fun s _ => hj s

omit [Fintype I] in
theorem balancing_cost {δ : ℝ} (p : ℝ) (hδ : 0 ≤ δ) (μ : Y → ℝ) (assign : Y → I) (s : I) :
    ∑ y, μ y * fee p δ {assign y} s =
      δ * ∑ y, if assign y = s then μ y else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [singleton_fee p hδ]
  split <;> ring

theorem uniform_balance {δ : ℝ} (p : ℝ) (hδ : 0 ≤ δ) (n : ℝ) (s : I) :
    (∑ y : I, n * fee p δ {y} s) = n*δ := by
  simp [singleton_fee p hδ, mul_ite]

omit [DecidableEq I] in
theorem packing_residual (capacity used : I → ℝ) (h : ∀ i, used i ≤ capacity i) :
    (∀ i, 0 ≤ capacity i-used i) ∧
    ∑ i, (capacity i - used i) = (∑ i, capacity i) - ∑ i, used i := by
  exact ⟨fun i => sub_nonneg.mpr (h i),Finset.sum_sub_distrib _ _⟩
end Occupancy


/- Four conditional branches. All discrepancies in this section are in units 1/224. -/
structure Pick where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def hi : Pick := ⟨true,true,false,false⟩
def lo : Pick := ⟨true,false,true,false⟩
def ref : Pick := hi

def dot (v : Pick) (x y z w : ℤ) :=
   x*v.a.toInt + y*v.b.toInt + z*v.c.toInt + w*v.d.toInt

def AP (v : Pick) := dot v 72 9 7 24
def AN (v : Pick) := dot v 28 52 15 17
def BP3 (v : Pick) := dot v 220 24 24 68
def BN3 (v : Pick) := dot v 87 153 48 48
def swing (v : Pick) := dot v (-1) 1 1 (-1)

def massP (v : Pick) (h : ℝ) := (AP v : ℝ) + h*(swing v : ℝ)
def massN (v : Pick) (h : ℝ) := (AN v : ℝ) + h*(swing v : ℝ)
def rawP (v : Pick) (h s : ℝ) := massP v h + s*(BP3 v : ℝ)/3
def rawN (v : Pick) (h s : ℝ) := massN v h - s*(BN3 v : ℝ)/3

def mismatch (v w : Pick) (h s p r : ℝ) :=
  |rawP v h s - (1+s)*p| + |rawN w h s - (1-s)*r|

def centered (v w : Pick) (h : ℝ) := massP v h + massN w h - 160

def screen (v w : Pick) :=
  (v = hi ∧ w = ref) ∨ (v = lo ∧ w = ref) ∨
  AP v + AN w ≤ 157 ∨ 163 ≤ AP v + AN w

instance (v w : Pick) : Decidable (screen v w) := by unfold screen; infer_instance

set_option maxHeartbeats 2500000 in
theorem mask_separation (v w : Pick) : screen v w := by
  have check : ∀ a b c d e f g h : Bool, screen ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ := by decide
  exact check v.a v.b v.c v.d w.a w.b w.c w.d

theorem swing_range (v : Pick) : -2 ≤ swing v ∧ swing v ≤ 2 := by
  have check : ∀ a b c d : Bool, -2 ≤ swing ⟨a,b,c,d⟩ ∧ swing ⟨a,b,c,d⟩ ≤ 2 := by decide
  exact check v.a v.b v.c v.d

theorem swing_small {h : ℝ} (hh : |h| ≤ 1/8) (v : Pick) :
    |h*(swing v : ℝ)| ≤ 1/4 := by
  have hv : |(swing v : ℝ)| ≤ 2 := by
    rw [abs_le]
    exact_mod_cast swing_range v
  rw [abs_mul]
  nlinarith [mul_le_mul hh hv (abs_nonneg _) (by norm_num)]

theorem nominal_gap (v w : Pick) {h : ℝ} (hh : |h| ≤ 1/8) :
    (v = hi ∧ w = ref) ∨ (v = lo ∧ w = ref) ∨ 5/2 ≤ |centered v w h| := by
  rcases mask_separation v w with hv|hv|hv|hv
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · right; right
    have h0 : (AP v : ℝ) + AN w ≤ 157 := by exact_mod_cast hv
    unfold centered massP massN
    apply le_trans _ (neg_le_abs _)
    linarith [(abs_le.mp (swing_small hh v)).2,(abs_le.mp (swing_small hh w)).2]
  · right; right
    have h0 : (163:ℝ) ≤ AP v + (AN w : ℝ) := by exact_mod_cast hv
    unfold centered massP massN
    apply le_trans _ (le_abs_self _)
    linarith [(abs_le.mp (swing_small hh v)).1,(abs_le.mp (swing_small hh w)).1]

theorem centered_hi (h : ℝ) : centered hi ref h = 1 := by
  norm_num [centered,massP,massN,AP,AN,swing,dot,ref,hi]

theorem centered_lo (h : ℝ) : centered lo ref h = -1 := by
  norm_num [centered,massP,massN,AP,AN,swing,dot,ref,hi,lo]

theorem gap (v w : Pick) {h : ℝ} (hh : |h| ≤ 1/8) : 1 ≤ |centered v w h| := by
  rcases nominal_gap v w hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hv
  · simp [centered_hi]
  · simp [centered_lo]
  · linarith

theorem optimal_A (h s : ℝ) (hs : |s| ≤ 3/4) :
    mismatch hi ref h s 80 80 = 1 + 4*s/3 := by
  have e : rawP hi h s - (1+s)*80 = 1 + 4*s/3 := by
    norm_num [rawP,massP,AP,BP3,swing,dot,hi]
    ring
  have f : rawN ref h s - (1-s)*80 = 0 := by
    norm_num [rawN,massN,AN,BN3,swing,dot,ref,hi]
    ring
  rw [mismatch,e,f,abs_zero,add_zero,abs_of_nonneg]
  linarith [(abs_le.mp hs).1]

theorem optimal_B (h s : ℝ) (hs : |s| ≤ 3/4) :
    mismatch lo ref h s 80 80 = 1 - 4*s/3 := by
  have e : rawP lo h s - (1+s)*80 = -(1 - 4*s/3) := by
    norm_num [rawP,massP,AP,BP3,swing,dot,lo]
    ring
  have f : rawN ref h s - (1-s)*80 = 0 := by
    norm_num [rawN,massN,AN,BN3,swing,dot,ref,hi]
    ring
  rw [mismatch,e,f,abs_zero,add_zero,abs_neg,abs_of_nonneg]
  linarith [(abs_le.mp hs).2]

theorem endpoint_avg (v w : Pick) (h p r : ℝ) :
    |centered v w h - (p+r-160)| ≤
    (mismatch v w h (3/4) p r + mismatch v w h (-3/4) p r)/2 := by
  unfold centered mismatch rawP rawN
  apply abs_le.mpr
  constructor
  · linarith only [neg_le_abs (massP v h + (3/4)*(BP3 v : ℝ)/3 - (1+3/4)*p),
      neg_le_abs (massP v h + (-3/4)*(BP3 v : ℝ)/3 - (1+ -3/4)*p),
      neg_le_abs (massN w h - (3/4)*(BN3 w : ℝ)/3 - (1-3/4)*r),
      neg_le_abs (massN w h - (-3/4)*(BN3 w : ℝ)/3 - (1- -3/4)*r)]
  · linarith only [le_abs_self (massP v h + (3/4)*(BP3 v : ℝ)/3 - (1+3/4)*p),
      le_abs_self (massP v h + (-3/4)*(BP3 v : ℝ)/3 - (1+ -3/4)*p),
      le_abs_self (massN w h - (3/4)*(BN3 w : ℝ)/3 - (1-3/4)*r),
      le_abs_self (massN w h - (-3/4)*(BN3 w : ℝ)/3 - (1- -3/4)*r)]


def slope (x : ℝ) := if x ≥ 1 then (1:ℝ) else if x ≤ -1 then -1 else x

theorem support (x c : ℝ) (hx : 1 ≤ |x|) :
    1 - slope c * x ≤ |x-c| := by
  unfold slope
  split
  · linarith [neg_le_abs (x-c)]
  split
  · linarith [le_abs_self (x-c)]
  rcases le_abs.mp hx with hp|hn
  · apply le_trans _ (le_abs_self _)
    nlinarith
  · apply le_trans _ (neg_le_abs _)
    nlinarith

theorem global_certificate (v w : Pick) (p r : ℝ) {h : ℝ} (hh : |h| ≤ 1/8) :
    1 - slope (p+r-160) * centered v w h ≤
    (mismatch v w h (3/4) p r + mismatch v w h (-3/4) p r)/2 :=
  (support _ _ (gap v w hh)).trans (endpoint_avg v w h p r)

theorem fixed_fibre_lower (v w : Pick) {h : ℝ} (hh : |h| ≤ 1/8) :
    2 ≤ max (mismatch v w h (3/4) 80 80) (mismatch v w h (-3/4) 80 80) := by
  rcases nominal_gap v w hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hgap
  · apply le_trans _ (le_max_left _ _)
    rw [optimal_A _ _ (by norm_num)]
    norm_num
  · apply le_trans _ (le_max_right _ _)
    rw [optimal_B _ _ (by norm_num)]
    norm_num
  · have e := endpoint_avg v w h 80 80
    norm_num at e
    rcases le_total (mismatch v w h (3/4) 80 80) (mismatch v w h (-3/4) 80 80) with u|u
    · rw [max_eq_right u]; linarith
    · rw [max_eq_left u]; linarith

theorem fixed_fibre_upper (h s : ℝ) (hs : |s| ≤ 3/4) :
    mismatch hi ref h s 80 80 ≤ 2 ∧ mismatch lo ref h s 80 80 ≤ 2 := by
  rw [optimal_A _ _ hs,optimal_B _ _ hs]
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem balanced_native (x y : ℝ) :
    (centered hi ref x + centered lo ref y)/2 = 0 := by
  rw [centered_hi,centered_lo]
  norm_num

theorem balanced_cost (x y s : ℝ) (hs : |s| ≤ 3/4) :
    (mismatch hi ref x s 80 80 + mismatch lo ref y s 80 80)/2 = 1 := by
  rw [optimal_A _ _ hs,optimal_B _ _ hs]
  ring

theorem actual_tv_price : (2:ℝ)/224 = 1/112 ∧ (1:ℝ)/224 = (1/112)/2 := by norm_num

def full : Pick := ⟨true,true,true,true⟩
def oneA : Pick := ⟨true,false,false,false⟩
def oneB : Pick := ⟨false,true,false,false⟩
def oneC : Pick := ⟨false,false,true,false⟩
def oneD : Pick := ⟨false,false,false,true⟩

theorem totals (h s : ℝ) :
    rawP full h s = 112*(1+s) ∧ rawN full h s = 112*(1-s) := by
  norm_num [rawP,rawN,massP,massN,AP,AN,BP3,BN3,dot,full,swing]
  constructor <;> ring

theorem positive_branch (v : Pick) (hv : v=oneA ∨ v=oneB ∨ v=oneC ∨ v=oneD)
    {h s : ℝ} (hh : |h| ≤ 1/8) (hs : |s| ≤ 3/4) :
    (7:ℝ)/8 ≤ rawP v h s ∧ (7:ℝ)/8 ≤ rawN v h s := by
  rw [abs_le] at hh hs
  rcases hv with rfl|rfl|rfl|rfl <;>
    norm_num [rawP,rawN,massP,massN,AP,AN,BP3,BN3,dot,oneA,oneB,oneC,oneD,swing] <;>
    constructor <;> linarith


open MeasureTheory
section State
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem weighted_integral (cost : I → Ω → ℝ) (weights : I → ℝ)
    (hc : ∀ i, Integrable (cost i) μ) :
    (∫ y, ∑ i, weights i * cost i y ∂μ) =
      ∑ i, weights i * ∫ y, cost i y ∂μ := by
  rw [integral_finsetSum _ (fun i _ => (hc i).const_mul (weights i))]
  simp only [integral_const_mul]

omit [IsProbabilityMeasure μ] in
theorem general_dual_lower (cost : I → Ω → ℝ) (weights : I → ℝ)
    (moment priceFn : Ω → ℝ) (θ b v : ℝ)
    (hc : ∀ i, Integrable (cost i) μ)
    (hm : Integrable moment μ) (hp : Integrable priceFn μ)
    (hn : ∀ i, 0 ≤ weights i) (h1 : ∑ i, weights i = 1)
    (hfloor : ∀ y, priceFn y ≤ (∑ i, weights i * cost i y) + θ * moment y)
    (hcon : (∫ y, moment y ∂μ) = b) (hv : ∀ i, (∫ y, cost i y ∂μ) ≤ v) :
    (∫ y, priceFn y ∂μ) - θ*b ≤ v := by
  have hw : Integrable (fun y => ∑ i, weights i * cost i y) μ :=
    integrable_finsetSum _ fun i _ => (hc i).const_mul _
  have hl : (∫ y, priceFn y ∂μ) ≤
      ∫ y, (∑ i, weights i * cost i y) + θ * moment y ∂μ :=
    integral_mono hp (hw.add (hm.const_mul θ)) hfloor
  rw [integral_add hw (hm.const_mul θ),weighted_integral cost weights hc,
    integral_const_mul,hcon] at hl
  have hu := weighted_cap weights (fun i => ∫ y, cost i y ∂μ) v hn h1 hv
  linarith

omit [IsProbabilityMeasure μ] in
theorem integrated_factor (cost : I → Ω → ℝ) (envelope : Ω → ℝ) (v : ℝ)
    (hc : ∀ i, Integrable (cost i) μ) (he : Integrable envelope μ)
    (h : ∀ y, envelope y ≤ ∑ i, cost i y)
    (hv : ∀ i, (∫ y, cost i y ∂μ) ≤ v) :
    (∫ y, envelope y ∂μ) ≤ Fintype.card I * v := by
  have hm : Integrable (fun y => ∑ i, cost i y) μ :=
    integrable_finsetSum _ fun i _ => hc i
  have ht := integral_mono he hm h
  rw [integral_finsetSum _ (fun i _ => hc i)] at ht
  calc
    _ ≤ _ := ht
    _ ≤ ∑ _ : I, v := Finset.sum_le_sum fun i _ => hv i
    _ = _ := by simp

theorem integrate_support (x f g : Ω → ℝ) (a : ℝ)
    (hx : Integrable x μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hz : (∫ y, x y ∂μ)=0)
    (h : ∀ y, 1 - a*x y ≤ (f y + g y) / 2) :
    1 ≤ max (∫ y, f y ∂μ) (∫ y, g y ∂μ) := by
  have ht : (∫ y, 1-a*x y ∂μ) ≤ ∫ y, (f y+g y)/2 ∂μ :=
    integral_mono ((integrable_const (1:ℝ)).sub (hx.const_mul a)) ((hf.add hg).div_const 2) h
  rw [integral_sub (integrable_const (1:ℝ)) (hx.const_mul a),integral_const,
    probReal_univ,one_smul,integral_const_mul,hz,integral_div,integral_add hf hg] at ht
  linarith [le_max_left (∫ y, f y ∂μ) (∫ y, g y ∂μ),
    le_max_right (∫ y, f y ∂μ) (∫ y, g y ∂μ)]

theorem integrated_global (v w : Ω → Pick) (h : Ω → ℝ) (p r : ℝ)
    (hh : ∀ y, |h y| ≤ 1/8)
    (hx : Integrable (fun y => centered (v y) (w y) (h y)) μ)
    (hf : Integrable (fun y => mismatch (v y) (w y) (h y) (3/4) p r) μ)
    (hg : Integrable (fun y => mismatch (v y) (w y) (h y) (-3/4) p r) μ)
    (hz : (∫ y, centered (v y) (w y) (h y) ∂μ) = 0) :
    1 ≤ max (∫ y, mismatch (v y) (w y) (h y) (3/4) p r ∂μ)
      (∫ y, mismatch (v y) (w y) (h y) (-3/4) p r ∂μ) :=
  integrate_support _ _ _ (slope (p+r-160)) hx hf hg hz
    (fun y => global_certificate (v y) (w y) p r (hh y))

theorem integrated_local (v w : Ω → Pick) (h : Ω → ℝ)
    (hh : ∀ y, |h y| ≤ 1/8)
    (hf : Integrable (fun y => max (mismatch (v y) (w y) (h y) (3/4) 80 80)
      (mismatch (v y) (w y) (h y) (-3/4) 80 80)) μ) :
    2 ≤ ∫ y, max (mismatch (v y) (w y) (h y) (3/4) 80 80)
      (mismatch (v y) (w y) (h y) (-3/4) 80 80) ∂μ := by
  have ht := integral_mono (integrable_const (μ:=μ) (2:ℝ)) hf
    (fun y => fixed_fibre_lower (v y) (w y) (hh y))
  simpa only [integral_const,probReal_univ,one_smul] using ht
end State


section NativeUpper
open MeasureTheory
def policy (x : ℝ) := if x = 1 then hi else lo

theorem actual_cost_surface (h s x : ℝ) (hs : |s| ≤ 3/4) (hx : x = 1 ∨ x = -1) :
    mismatch (policy x) ref h s 80 80 = 1 + (4*s/3)*x := by
  rcases hx with rfl | rfl
  · simpa [policy] using optimal_A h s hs
  · simpa [policy,show (-1:ℝ) ≠ 1 by norm_num,sub_eq_add_neg] using optimal_B h s hs

theorem actual_native_surface (h x : ℝ) (hx : x = 1 ∨ x = -1) :
    centered (policy x) ref h = x := by
  rcases hx with rfl | rfl
  · simp [policy,centered_hi]
  · simp [policy,show (-1:ℝ) ≠ 1 by norm_num,centered_lo]

theorem actual_integrated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (x h : Ω → ℝ) (s : ℝ) (hs : |s| ≤ 3/4)
    (hx : ∀ y, x y = 1 ∨ x y = -1) (hiX : Integrable x μ) (hz : (∫ y, x y ∂μ) = 0) :
    (∫ y, centered (policy (x y)) ref (h y) ∂μ) = 0 ∧
    (∫ y, mismatch (policy (x y)) ref (h y) s 80 80 ∂μ) = 1 := by
  constructor
  · simp_rw [fun y => actual_native_surface (h y) (x y) (hx y)]
    exact hz
  · simp_rw [fun y => actual_cost_surface (h y) s (x y) hs (hx y)]
    rw [integral_add (integrable_const (1:ℝ)) (hiX.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul,hz,mul_zero,add_zero]
end NativeUpper


/- Existing 14-root example: inequalities on the replacement interval.
   a,b,c below denote 343 times the density-weighted moments of orders 0,1,2. -/

def pairTV (a b c : ℝ) :=
  |a/4 + b/4 + c/16| + 2*|a/4-c/16| + |a/4-b/4+c/16|
def squareTV (a c : ℝ) := |a/2 + c/4| + |a/2 - c/4|

theorem triangle_three (a b c : ℝ) :
    |a/4+b/4+c/16| ≤ |a|/4+|b|/4+|c|/16 := by
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self a,le_abs_self b,le_abs_self c,
    neg_le_abs a,neg_le_abs b,neg_le_abs c]

theorem triangle_pair (a b c : ℝ) : pairTV a b c ≤ |a|+|b|/2+|c|/4 := by
  have hp := triangle_three a b c
  have hm := triangle_three a (-b) c
  have hz := triangle_three a 0 (-c)
  rw [abs_neg] at hm
  rw [abs_neg,abs_zero] at hz
  rw [show a/4+ -b/4+c/16=a/4-b/4+c/16 by ring] at hm
  rw [show a/4+(0:ℝ)/4+ -c/16=a/4-c/16 by ring] at hz
  unfold pairTV
  linarith

theorem square_max (a c : ℝ) :
    squareTV a c ≤ max |a| (|c|/2) := by
  have hl := le_max_left |a| (|c|/2)
  have hr := le_max_right |a| (|c|/2)
  unfold squareTV
  rcases le_total 0 (a/2+c/4) with hp|hp <;>
    rcases le_total 0 (a/2-c/4) with hm|hm
  · rw [abs_of_nonneg hp,abs_of_nonneg hm]; linarith [le_abs_self a]
  · rw [abs_of_nonneg hp,abs_of_nonpos hm]; linarith [le_abs_self c]
  · rw [abs_of_nonpos hp,abs_of_nonneg hm]; linarith [neg_le_abs c]
  · rw [abs_of_nonpos hp,abs_of_nonpos hm]; linarith [neg_le_abs a]

def g1 (u s : ℝ) := (4*s+9/2)*u
def g2 (u s : ℝ) := 9/392 + (1 + 6*s + 3*(697+4*u^2)/392)*u

theorem g1_bound (u : ℝ) {s : ℝ} (hs : |s| ≤ 3/4) : |g1 u s| ≤ 15/2*|u| := by
  unfold g1
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg u)
  rw [abs_le] at hs ⊢
  constructor <;> linarith

theorem g2_bound {u s : ℝ} (hu : |u| ≤ 1/128) (hs : |s| ≤ 3/4) :
    |g2 u s| ≤ 9/392+11*|u| := by
  have hb : |1 + 6*s + 3*(697+4*u^2)/392| ≤ 11 := by
    rw [abs_le] at hu hs ⊢
    have hsq : u^2 ≤ 1/16384 := by nlinarith
    constructor <;> nlinarith [sq_nonneg u]
  unfold g2
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/392)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hb (abs_nonneg u)) _

theorem physical_pair {u s : ℝ} (hu : |u| ≤ 1/128) (hs : |s| ≤ 3/4) :
    pairTV (3*u) (g1 u s) (g2 u s) ≤ 9/1568 + 19/2*|u| := by
  apply le_trans (triangle_pair _ _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith [g1_bound u hs,g2_bound hu hs]

theorem physical_square {u s : ℝ} (hu : |u| ≤ 1/128) (hs : |s| ≤ 3/4) :
    squareTV (3*u) (g2 u s) ≤ 9/784 + 11/2*|u| := by
  apply le_trans (square_max _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact max_le (by linarith [abs_nonneg u]) (by linarith [g2_bound hu hs])

theorem reduced_average :
    ((9:ℝ)/1568 + 19/2*(1/256) < (9/98)/2) ∧
    ((9:ℝ)/784 + 11/2*(1/256) < (9/49)/2) := by norm_num

theorem complete_switch {x old : ℝ} (ha : x < old/2) :
    (63/64)*old + (1/64)*x < (127/128)*old := by linarith

end FibreGame
end
#print axioms FibreGame.weighted_cap
#print axioms FibreGame.bounded_factor
#print axioms FibreGame.finite_dual
#print axioms FibreGame.wt_pos
#print axioms FibreGame.wt_sum
#print axioms FibreGame.event_sum
#print axioms FibreGame.singleton_fee
#print axioms FibreGame.assigned_cost
#print axioms FibreGame.singleton_charge
#print axioms FibreGame.total_cost
#print axioms FibreGame.balancing_cost
#print axioms FibreGame.uniform_balance
#print axioms FibreGame.packing_residual
#print axioms FibreGame.mask_separation
#print axioms FibreGame.swing_range
#print axioms FibreGame.swing_small
#print axioms FibreGame.nominal_gap
#print axioms FibreGame.centered_hi
#print axioms FibreGame.centered_lo
#print axioms FibreGame.gap
#print axioms FibreGame.optimal_A
#print axioms FibreGame.optimal_B
#print axioms FibreGame.endpoint_avg
#print axioms FibreGame.support
#print axioms FibreGame.global_certificate
#print axioms FibreGame.fixed_fibre_lower
#print axioms FibreGame.fixed_fibre_upper
#print axioms FibreGame.balanced_native
#print axioms FibreGame.balanced_cost
#print axioms FibreGame.actual_tv_price
#print axioms FibreGame.totals
#print axioms FibreGame.positive_branch
#print axioms FibreGame.weighted_integral
#print axioms FibreGame.general_dual_lower
#print axioms FibreGame.integrated_factor
#print axioms FibreGame.integrate_support
#print axioms FibreGame.integrated_global
#print axioms FibreGame.integrated_local
#print axioms FibreGame.actual_cost_surface
#print axioms FibreGame.actual_native_surface
#print axioms FibreGame.actual_integrated
#print axioms FibreGame.triangle_three
#print axioms FibreGame.triangle_pair
#print axioms FibreGame.square_max
#print axioms FibreGame.g1_bound
#print axioms FibreGame.g2_bound
#print axioms FibreGame.physical_pair
#print axioms FibreGame.physical_square
#print axioms FibreGame.reduced_average
#print axioms FibreGame.complete_switch
