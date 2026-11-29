import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 7: Triangular Gaussian Adaptive Posterior & Square-Risk Split (`Stage7.TriangularGaussian`)

Formalization of:
1. Core Euclidean & Borel history-policy primitives (`Vec`, `dot`, `normSq`, `HistoryPolicy`,
   `runRecord`, `stdGaussProd`, `jointDensity`, `precision`, `Sigma`, `bVec`, `postMean`,
   `quadRes`, `margDensity`).
2. `triangular_integral`: Borel triangular pushforward via induction on `K` (peeling off the
   last coordinate with `Fin.snoc` / `piFinSuccAbove`, Fubini/Tonelli, translation invariance,
   and positive scaling — without differentiating Borel policies).
3. `precision_density_moments`: Pointwise square completion + orthogonal diagonalization Gaussian
   0th/1st/2nd moment integrals.
4. `adaptive_square_risk_split`: Non-negative `lintegral` and `Integrable` real-valued square-risk
   splits, scalar Bayes lower bound and attainment, and PSD/trace/rank bounds on `precision - 1`.
5. `external_average_query_risk`: External context `(E, μ_E)` query risk lower bound and
   blind-policy `(E_vis × E_rem)` trace risk-reduction identity.
-/

namespace Stage7.TriangularGaussian

open MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix

/-! ## Section 1: Core Definitions, Gaussian Product Measure, and Triangular Pushforward -/

/-- Explicit Euclidean coordinate space `ℝ^m`. -/
abbrev Vec (m : ℕ) := Fin m → ℝ

/-- Euclidean inner product on `Vec m`. -/
def dot {m : ℕ} (u v : Vec m) : ℝ := ∑ i : Fin m, u i * v i

/-- Squared Euclidean norm on `Vec m`. -/
def normSq {m : ℕ} (u : Vec m) : ℝ := dot u u

lemma dot_comm {m : ℕ} (u v : Vec m) : dot u v = dot v u := by
  simp only [dot]
  refine Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

lemma dot_add_left {m : ℕ} (u v w : Vec m) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {m : ℕ} (u v w : Vec m) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {m : ℕ} (u v w : Vec m) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {m : ℕ} (u v w : Vec m) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {m : ℕ} (c : ℝ) (u v : Vec m) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {m : ℕ} (c : ℝ) (u v : Vec m) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

@[simp]
lemma dot_zero_left {m : ℕ} (v : Vec m) : dot 0 v = 0 := by
  simp [dot]

@[simp]
lemma dot_zero_right {m : ℕ} (u : Vec m) : dot u 0 = 0 := by
  simp [dot]

lemma normSq_nonneg {m : ℕ} (u : Vec m) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma normSq_add {m : ℕ} (u v : Vec m) :
    normSq (u + v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u]
  ring

lemma normSq_sub {m : ℕ} (u v : Vec m) :
    normSq (u - v) = normSq u - 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm v u]
  ring

lemma normSq_smul {m : ℕ} (c : ℝ) (u : Vec m) :
    normSq (c • u) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

@[fun_prop]
lemma measurable_dot {m : ℕ} {α : Type*} [MeasurableSpace α]
    {u v : α → Vec m} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => dot (u x) (v x)) := by
  unfold dot
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)

@[fun_prop]
lemma measurable_normSq {m : ℕ} {α : Type*} [MeasurableSpace α]
    {u : α → Vec m} (hu : Measurable u) :
    Measurable (fun x => normSq (u x)) :=
  measurable_dot hu hu

/-- Strict prefix of `y : Fin K → ℝ` strictly before step `t : Fin K`. -/
def histPrefix {K : ℕ} (t : Fin K) (y : Fin K → ℝ) : Fin t.val → ℝ :=
  fun i => y ⟨i.val, lt_trans i.isLt t.isLt⟩

@[fun_prop]
lemma measurable_histPrefix {K : ℕ} (t : Fin K) :
    Measurable (histPrefix t) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (⟨i.val, lt_trans i.isLt t.isLt⟩ : Fin K)

lemma histPrefix_castSucc_snoc {k : ℕ} (t : Fin k) (y_prev : Fin k → ℝ) (y_last : ℝ) :
    histPrefix t.castSucc (Fin.snoc y_prev y_last) = histPrefix t y_prev := by
  ext i
  let idx : Fin k := ⟨i.val, lt_trans i.isLt t.isLt⟩
  change (Fin.snoc y_prev y_last : Fin (k + 1) → ℝ) idx.castSucc = y_prev idx
  rw [Fin.snoc_castSucc]

lemma histPrefix_last_snoc {k : ℕ} (y_prev : Fin k → ℝ) (y_last : ℝ) :
    histPrefix (Fin.last k) (Fin.snoc y_prev y_last) = y_prev := by
  ext i
  let idx : Fin k := ⟨i.val, i.isLt⟩
  change (Fin.snoc y_prev y_last : Fin (k + 1) → ℝ) idx.castSucc = y_prev i
  rw [Fin.snoc_castSucc]
  rfl

/-- Borel-measurable history-dependent action policy with unit Euclidean norm budget. -/
structure HistoryPolicy (m K : ℕ) where
  act : (t : Fin K) → (Fin t.val → ℝ) → Vec m
  measurable_act : ∀ t : Fin K, Measurable (act t)
  normSq_le_one : ∀ (t : Fin K) (y_hist : Fin t.val → ℝ), normSq (act t y_hist) ≤ 1

/-- Restriction of a `(k + 1)`-step policy to its first `k` steps. -/
def HistoryPolicy.init {m k : ℕ} (pol : HistoryPolicy m (k + 1)) : HistoryPolicy m k where
  act t := pol.act t.castSucc
  measurable_act t := pol.measurable_act t.castSucc
  normSq_le_one t := pol.normSq_le_one t.castSucc

/-- Prefix helper for the recursive triangular observation map. -/
def runRecordPrefix {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (w : Vec m)
    (z : Fin K → ℝ) : (n : ℕ) → n ≤ K → (Fin n → ℝ)
  | 0, _ => Fin.elim0
  | n + 1, hn =>
      let y_prev := runRecordPrefix pol sigma w z n (Nat.le_of_succ_le hn)
      Fin.snoc y_prev (dot (pol.act ⟨n, hn⟩ y_prev) w + sigma * z ⟨n, hn⟩)

/-- Triangular adaptive Gaussian observation record `y_t = ⟨a_t(y_{<t}), w⟩ + σ z_t`. -/
def runRecord {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (w : Vec m)
    (z : Fin K → ℝ) : Fin K → ℝ :=
  runRecordPrefix pol sigma w z K le_rfl

lemma measurable_runRecordPrefix {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    ∀ (n : ℕ) (hn : n ≤ K),
      Measurable (fun p : Vec m × (Fin K → ℝ) => runRecordPrefix pol sigma p.1 p.2 n hn)
  | 0, _ => measurable_const
  | n + 1, hn => by
      have hprev := measurable_runRecordPrefix pol sigma n (Nat.le_of_succ_le hn)
      have hlast : Measurable (fun p : Vec m × (Fin K → ℝ) =>
          dot (pol.act ⟨n, hn⟩ (runRecordPrefix pol sigma p.1 p.2 n (Nat.le_of_succ_le hn))) p.1 +
            sigma * p.2 ⟨n, hn⟩) := by
        refine Measurable.add ?_ (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd))
        exact measurable_dot ((pol.measurable_act ⟨n, hn⟩).comp hprev) measurable_fst
      rw [measurable_pi_iff]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [runRecordPrefix] using hlast
      · intro j
        have hj : Measurable (fun p : Vec m × (Fin K → ℝ) =>
            runRecordPrefix pol sigma p.1 p.2 n (Nat.le_of_succ_le hn) j) :=
          (measurable_pi_apply j).comp hprev
        simpa [runRecordPrefix] using hj

@[fun_prop]
lemma measurable_runRecord {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Measurable (fun p : Vec m × (Fin K → ℝ) => runRecord pol sigma p.1 p.2) :=
  measurable_runRecordPrefix pol sigma K le_rfl

lemma runRecordPrefix_init {m k : ℕ} (pol : HistoryPolicy m (k + 1)) (sigma : ℝ) (w : Vec m)
    (z_prev : Fin k → ℝ) (z_last : ℝ) :
    ∀ (n : ℕ) (hn : n ≤ k),
      runRecordPrefix pol sigma w (Fin.snoc z_prev z_last) n (Nat.le_succ_of_le hn) =
        runRecordPrefix pol.init sigma w z_prev n hn
  | 0, _ => rfl
  | n + 1, hn => by
      have ih := runRecordPrefix_init pol sigma w z_prev z_last n (Nat.le_of_succ_le hn)
      simp only [runRecordPrefix, HistoryPolicy.init]
      have hz : (Fin.snoc z_prev z_last : Fin (k + 1) → ℝ) ⟨n, Nat.le_succ_of_le hn⟩ =
          z_prev ⟨n, hn⟩ := by
        let idx : Fin k := ⟨n, hn⟩
        change (Fin.snoc z_prev z_last : Fin (k + 1) → ℝ) idx.castSucc = z_prev idx
        rw [Fin.snoc_castSucc]
      rw [ih, hz]
      rfl

lemma runRecord_succ {m k : ℕ} (pol : HistoryPolicy m (k + 1)) (sigma : ℝ) (w : Vec m)
    (z_prev : Fin k → ℝ) (z_last : ℝ) :
    runRecord pol sigma w (Fin.snoc z_prev z_last) =
      Fin.snoc (runRecord pol.init sigma w z_prev)
        (dot (pol.act (Fin.last k) (runRecord pol.init sigma w z_prev)) w + sigma * z_last) := by
  unfold runRecord
  simp only [runRecordPrefix]
  have hz : (Fin.snoc z_prev z_last : Fin (k + 1) → ℝ) ⟨k, Nat.lt_succ_self k⟩ = z_last := by
    change (Fin.snoc z_prev z_last : Fin (k + 1) → ℝ) (Fin.last k) = z_last
    rw [Fin.snoc_last]
  rw [runRecordPrefix_init pol sigma w z_prev z_last k le_rfl, hz]
  rfl

lemma runRecordPrefix_mono {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (w : Vec m) (z : Fin K → ℝ) :
    ∀ (n₂ n₁ : ℕ) (h₁₂ : n₁ ≤ n₂) (hn₂ : n₂ ≤ K) (i : Fin n₁),
      runRecordPrefix pol sigma w z n₁ (le_trans h₁₂ hn₂) i =
        runRecordPrefix pol sigma w z n₂ hn₂ ⟨i.val, lt_of_lt_of_le i.isLt h₁₂⟩
  | 0, _, h₁₂, _, i => by
      have hi : i.val < 0 := lt_of_lt_of_le i.isLt h₁₂
      exact absurd hi (Nat.not_lt_zero _)
  | n + 1, n₁, h₁₂, hn₂, i => by
      rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
      · rfl
      · have hle : n₁ ≤ n := Nat.lt_succ_iff.mp hlt
        have ih := runRecordPrefix_mono pol sigma w z n n₁ hle (Nat.le_of_succ_le hn₂) i
        have hcast : (⟨i.val, lt_of_lt_of_le i.isLt h₁₂⟩ : Fin (n + 1)) =
            (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin n).castSucc := rfl
        rw [hcast]
        simp only [runRecordPrefix]
        rw [Fin.snoc_castSucc]
        exact ih

lemma runRecord_apply {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (w : Vec m) (z : Fin K → ℝ) (t : Fin K) :
    runRecord pol sigma w z t =
      dot (pol.act t (histPrefix t (runRecord pol sigma w z))) w + sigma * z t := by
  have hpref : runRecordPrefix pol sigma w z t.val (Nat.le_of_lt t.isLt) =
      histPrefix t (runRecord pol sigma w z) := by
    ext i
    exact runRecordPrefix_mono pol sigma w z K t.val (Nat.le_of_lt t.isLt) le_rfl i
  have hstep := runRecordPrefix_mono pol sigma w z K (t.val + 1) t.isLt le_rfl ⟨t.val, Nat.lt_succ_self _⟩
  have ht_eq : (⟨t.val, lt_of_lt_of_le (Nat.lt_succ_self t.val) t.isLt⟩ : Fin K) = t := by
    ext; rfl
  rw [ht_eq] at hstep
  unfold runRecord
  rw [← hstep]
  simp only [runRecordPrefix]
  have hlast : (⟨t.val, Nat.lt_succ_self t.val⟩ : Fin (t.val + 1)) = Fin.last t.val := rfl
  rw [hlast, Fin.snoc_last, hpref]
  rfl

/-- 1D standard Gaussian PDF `(2π)^(-1/2) * exp(-t^2 / 2)`. -/
noncomputable def stdGaussPDF (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)

lemma stdGaussPDF_pos (t : ℝ) : 0 < stdGaussPDF t := by
  unfold stdGaussPDF
  positivity

lemma stdGaussPDF_nonneg (t : ℝ) : 0 ≤ stdGaussPDF t :=
  (stdGaussPDF_pos t).le

@[fun_prop]
lemma measurable_stdGaussPDF : Measurable stdGaussPDF := by
  unfold stdGaussPDF
  fun_prop

/-- 1D standard Gaussian probability measure on `ℝ`. -/
noncomputable def stdGaussian1D : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (stdGaussPDF t))

lemma lintegral_stdGaussPDF : ∫⁻ t : ℝ, ENNReal.ofReal (stdGaussPDF t) ∂volume = 1 := by
  have hint : Integrable stdGaussPDF volume := by
    unfold stdGaussPDF
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ stdGaussPDF_nonneg)]
  have hval : ∫ t : ℝ, stdGaussPDF t ∂volume = 1 := by
    unfold stdGaussPDF
    rw [integral_const_mul, integral_gaussian]
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [div_div_eq_mul_div, div_one, mul_comm Real.pi 2, Real.sqrt_eq_rpow]
    rw [← Real.rpow_add h2pi]
    norm_num
  rw [hval, ENNReal.ofReal_one]

instance instIsProbabilityMeasureStdGaussian1D : IsProbabilityMeasure stdGaussian1D := by
  constructor
  unfold stdGaussian1D
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_stdGaussPDF

/-- Product of `n` independent 1D standard Gaussian measures on `Fin n → ℝ`. -/
noncomputable def stdGaussProd (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => stdGaussian1D)

instance instIsProbabilityMeasureStdGaussProd (n : ℕ) :
    IsProbabilityMeasure (stdGaussProd n) := by
  unfold stdGaussProd
  infer_instance

/-- Joint Gaussian density on `(w, y) : Vec m × (Fin K → ℝ)` under adaptive policy `pol`. -/
noncomputable def jointDensity {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (w : Vec m) (y : Fin K → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((m + K : ℝ) / 2)) * sigma ^ (-(K : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * (normSq w + (1 / sigma ^ 2) *
      ∑ t : Fin K, (y t - dot (pol.act t (histPrefix t y)) w) ^ 2))

lemma jointDensity_nonneg {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (hsigma : 0 < sigma) (w : Vec m) (y : Fin K → ℝ) :
    0 ≤ jointDensity pol sigma w y := by
  unfold jointDensity
  positivity

@[fun_prop]
lemma measurable_jointDensity {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Measurable (fun p : Vec m × (Fin K → ℝ) => jointDensity pol sigma p.1 p.2) := by
  unfold jointDensity
  refine Measurable.mul measurable_const (Real.measurable_exp.comp ?_)
  refine Measurable.mul measurable_const ?_
  refine Measurable.add (measurable_normSq measurable_fst) ?_
  refine Measurable.mul measurable_const ?_
  refine Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_
  refine Measurable.pow_const ?_ 2
  refine Measurable.sub ((measurable_pi_apply t).comp measurable_snd) ?_
  exact measurable_dot ((pol.measurable_act t).comp ((measurable_histPrefix t).comp measurable_snd))
    measurable_fst

/-- Measurable equivalence splitting `Fin (k + 1) → ℝ` into `(Fin k → ℝ) × ℝ` via `Fin.snoc`. -/
noncomputable def snocMeasEquiv (k : ℕ) : (Fin k → ℝ) × ℝ ≃ᵐ (Fin (k + 1) → ℝ) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm

lemma snocMeasEquiv_apply (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    snocMeasEquiv k p = (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ) := by
  change (Fin.last k).insertNth p.2 p.1 = (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ)
  exact Fin.insertNth_last' p.2 p.1

@[fun_prop]
lemma measurable_snoc (k : ℕ) :
    Measurable (fun p : (Fin k → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ)) := by
  have heq : (fun p : (Fin k → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (k + 1) → ℝ)) =
      snocMeasEquiv k := by
    ext p i
    exact congrFun (snocMeasEquiv_apply k p).symm i
  rw [heq]
  exact (snocMeasEquiv k).measurable

lemma measurePreserving_snoc_stdGaussProd (k : ℕ) :
    MeasurePreserving (snocMeasEquiv k) ((stdGaussProd k).prod stdGaussian1D) (stdGaussProd (k + 1)) := by
  have hpi := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => stdGaussian1D)
    (Fin.last k)).symm
  have hcomm : MeasurePreserving (MeasurableEquiv.prodComm : (Fin k → ℝ) × ℝ ≃ᵐ ℝ × (Fin k → ℝ))
      ((stdGaussProd k).prod stdGaussian1D) (stdGaussian1D.prod (stdGaussProd k)) :=
    Measure.measurePreserving_swap
  exact hpi.comp hcomm

lemma measurePreserving_snoc_volume (k : ℕ) :
    MeasurePreserving (snocMeasEquiv k) ((volume : Measure (Fin k → ℝ)).prod volume)
      (volume : Measure (Fin (k + 1) → ℝ)) := by
  have hpi := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
  have hcomm : MeasurePreserving (MeasurableEquiv.prodComm : (Fin k → ℝ) × ℝ ≃ᵐ ℝ × (Fin k → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  exact hpi.comp hcomm

lemma volume_fin_zero_univ : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
  rw [volume_pi, Measure.pi_univ]
  simp

lemma lintegral_stdGaussProd :
    ∀ (n : ℕ) {g : (Fin n → ℝ) → ℝ≥0∞}, Measurable g →
      ∫⁻ x, g x ∂stdGaussProd n =
        ∫⁻ x, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin n, (x i) ^ 2)) * g x ∂volume
  | 0, g, hg => by
      have hg_const : ∀ x : Fin 0 → ℝ, g x = g Fin.elim0 := fun x => by
        rw [Subsingleton.elim x Fin.elim0]
      simp_rw [hg_const]
      rw [lintegral_const, measure_univ, mul_one]
      have hdens : ∀ x : Fin 0 → ℝ,
          ENNReal.ofReal ((2 * Real.pi) ^ (-(0 : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 0, (x i) ^ 2)) * g Fin.elim0 = g Fin.elim0 := by
        intro x
        rw [neg_zero, zero_div, Real.rpow_zero, one_mul, Finset.univ_eq_empty,
          Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      simp_rw [Nat.cast_zero, hdens, lintegral_const, volume_fin_zero_univ, mul_one]
  | k + 1, g, hg => by
      have hmp := measurePreserving_snoc_stdGaussProd k
      rw [← hmp.lintegral_comp hg]
      simp_rw [snocMeasEquiv_apply]
      have hg_snoc : Measurable (fun p : (Fin k → ℝ) × ℝ => g (Fin.snoc p.1 p.2)) :=
        hg.comp (measurable_snoc k)
      rw [lintegral_prod _ hg_snoc.aemeasurable]
      have hinner : ∀ x_prev : Fin k → ℝ,
          ∫⁻ x_last : ℝ, g (Fin.snoc x_prev x_last) ∂stdGaussian1D =
            ∫⁻ x_last : ℝ, ENNReal.ofReal (stdGaussPDF x_last) * g (Fin.snoc x_prev x_last) ∂volume := by
        intro x_prev
        unfold stdGaussian1D
        have hmx : Measurable (fun x_last : ℝ => g (Fin.snoc x_prev x_last)) :=
          hg_snoc.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmx]
        simp only [Pi.mul_apply]
      simp_rw [hinner]
      have hmeas_outer : Measurable (fun x_prev : Fin k → ℝ =>
          ∫⁻ x_last : ℝ, ENNReal.ofReal (stdGaussPDF x_last) * g (Fin.snoc x_prev x_last) ∂volume) := by
        have hm : Measurable (fun p : (Fin k → ℝ) × ℝ =>
            ENNReal.ofReal (stdGaussPDF p.2) * g (Fin.snoc p.1 p.2)) :=
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPDF.comp measurable_snd)).mul hg_snoc
        exact hm.lintegral_prod_right
      rw [lintegral_stdGaussProd k hmeas_outer]
      have hcomb : ∫⁻ x_prev : Fin k → ℝ,
          ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (x_prev i) ^ 2)) *
          ∫⁻ x_last : ℝ, ENNReal.ofReal (stdGaussPDF x_last) * g (Fin.snoc x_prev x_last) ∂volume ∂volume =
          ∫⁻ p : (Fin k → ℝ) × ℝ,
            ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin (k + 1), (Fin.snoc p.1 p.2 i) ^ 2)) *
            g (Fin.snoc p.1 p.2) ∂(volume.prod volume) := by
        have hmeas_rhs : Measurable (fun p : (Fin k → ℝ) × ℝ =>
            ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin (k + 1), (Fin.snoc p.1 p.2 i) ^ 2)) *
            g (Fin.snoc p.1 p.2)) := by
          refine Measurable.mul ?_ hg_snoc
          refine ENNReal.measurable_ofReal.comp ?_
          refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
          refine Finset.measurable_sum (Finset.univ : Finset (Fin (k + 1))) fun i _ => ?_
          exact ((measurable_pi_apply i).comp (measurable_snoc k)).pow_const 2
        rw [lintegral_prod _ hmeas_rhs.aemeasurable]
        refine lintegral_congr fun x_prev => ?_
        have hmeas_in : Measurable (fun x_last : ℝ =>
            ENNReal.ofReal (stdGaussPDF x_last) * g (Fin.snoc x_prev x_last)) :=
          (ENNReal.measurable_ofReal.comp measurable_stdGaussPDF).mul
            (hg_snoc.comp (measurable_const.prodMk measurable_id))
        rw [← lintegral_const_mul _ hmeas_in]
        refine lintegral_congr fun x_last => ?_
        dsimp only
        rw [← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold stdGaussPDF
        have hsum : ∑ i : Fin (k + 1), (Fin.snoc x_prev x_last i) ^ 2 =
            (∑ i : Fin k, (x_prev i) ^ 2) + x_last ^ 2 := by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsum, Nat.cast_add, Nat.cast_one]
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hrpow : (2 * Real.pi) ^ (-(k : ℝ) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
            (2 * Real.pi) ^ (-((k : ℝ) + 1) / 2) := by
          rw [← Real.rpow_add h2pi]
          ring_nf
        have hexp : Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (x_prev i) ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * x_last ^ 2) =
            Real.exp (-(1 / 2 : ℝ) * ((∑ i : Fin k, (x_prev i) ^ 2) + x_last ^ 2)) := by
          rw [← Real.exp_add]
          ring_nf
        calc ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (x_prev i) ^ 2)) *
              ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x_last ^ 2))
            = ((2 * Real.pi) ^ (-(k : ℝ) / 2) * (2 * Real.pi) ^ (-(1 / 2 : ℝ))) *
              (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin k, (x_prev i) ^ 2) *
                Real.exp (-(1 / 2 : ℝ) * x_last ^ 2)) := by ring
          _ = (2 * Real.pi) ^ (-((k : ℝ) + 1) / 2) *
              Real.exp (-(1 / 2 : ℝ) * ((∑ i : Fin k, (x_prev i) ^ 2) + x_last ^ 2)) := by
              rw [hrpow, hexp]
      rw [hcomb]
      have hmp_vol := measurePreserving_snoc_volume k
      have hmeas_final : Measurable (fun y : Fin (k + 1) → ℝ =>
          ENNReal.ofReal ((2 * Real.pi) ^ (-((k + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin (k + 1), (y i) ^ 2)) * g y) := by
        refine Measurable.mul ?_ hg
        refine ENNReal.measurable_ofReal.comp ?_
        refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
        refine Finset.measurable_sum (Finset.univ : Finset (Fin (k + 1))) fun i _ => ?_
        exact (measurable_pi_apply i).pow_const 2
      rw [← hmp_vol.lintegral_comp hmeas_final]
      simp_rw [snocMeasEquiv_apply]

lemma lintegral_affine_stdGaussian1D {c sigma : ℝ} (hsigma : 0 < sigma)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z : ℝ, G (c + sigma * z) ∂stdGaussian1D =
      ∫⁻ y : ℝ, ENNReal.ofReal (sigma⁻¹ * stdGaussPDF (sigma⁻¹ * (y - c))) * G y ∂volume := by
  unfold stdGaussian1D
  have hGc : Measurable (fun z : ℝ => G (c + sigma * z)) :=
    hG.comp (measurable_const.add (measurable_const.mul measurable_id))
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hGc]
  simp only [Pi.mul_apply]
  let H : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (stdGaussPDF (sigma⁻¹ * u)) * G (c + u)
  have hH_meas : Measurable H := by
    refine Measurable.mul ?_ (hG.comp (measurable_const.add measurable_id))
    exact ENNReal.measurable_ofReal.comp (measurable_stdGaussPDF.comp (measurable_const.mul measurable_id))
  have hH_eq : (fun z : ℝ => ENNReal.ofReal (stdGaussPDF z) * G (c + sigma * z)) =
      fun z => H (sigma * z) := by
    ext z
    simp only [H, inv_mul_cancel_left₀ hsigma.ne']
  rw [hH_eq]
  have hmap : ∫⁻ z : ℝ, H (sigma * z) ∂volume =
      ∫⁻ u : ℝ, H u ∂(Measure.map (sigma * ·) volume) := by
    rw [lintegral_map hH_meas (measurable_const_mul sigma)]
  rw [hmap, Real.map_volume_mul_left hsigma.ne', lintegral_smul_measure]
  rw [abs_of_pos (inv_pos.mpr hsigma), smul_eq_mul]
  rw [← lintegral_const_mul _ hH_meas]
  have hsub : ∫⁻ y : ℝ, ENNReal.ofReal sigma⁻¹ *
      (ENNReal.ofReal (stdGaussPDF (sigma⁻¹ * (y - c))) * G y) ∂volume =
      ∫⁻ u : ℝ, ENNReal.ofReal sigma⁻¹ * H u ∂volume := by
    have h1 := lintegral_sub_right_eq_self (μ := volume)
      (fun u => ENNReal.ofReal sigma⁻¹ * H u) c
    simpa only [H, add_sub_cancel] using h1
  rw [← hsub]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsigma.le)]

private lemma triangular_integral_zero {m : ℕ} (pol : HistoryPolicy m 0)
    {sigma : ℝ} (_hsigma : 0 < sigma)
    {F : Vec m → (Fin 0 → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p : Vec m × (Fin 0 → ℝ), F p.1 (runRecord pol sigma p.1 p.2)
        ∂((stdGaussProd m).prod (stdGaussProd 0)) =
      ∫⁻ p : Vec m × (Fin 0 → ℝ),
        ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2
        ∂((volume : Measure (Vec m)).prod (volume : Measure (Fin 0 → ℝ))) := by
  have hF_eval : ∀ w : Vec m, F w (runRecord pol sigma w Fin.elim0) = F w Fin.elim0 := fun w => by
    rw [Subsingleton.elim (runRecord pol sigma w Fin.elim0) Fin.elim0]
  have hlhs_meas : Measurable (fun p : Vec m × (Fin 0 → ℝ) =>
      F p.1 (runRecord pol sigma p.1 p.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_runRecord pol sigma))
  rw [lintegral_prod _ hlhs_meas.aemeasurable]
  have hinner_lhs : ∀ w : Vec m,
      ∫⁻ z : Fin 0 → ℝ, F w (runRecord pol sigma w z) ∂stdGaussProd 0 = F w Fin.elim0 := fun w => by
    have hconst : ∀ z : Fin 0 → ℝ, F w (runRecord pol sigma w z) = F w Fin.elim0 := fun z => by
      rw [Subsingleton.elim z Fin.elim0, hF_eval]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  simp_rw [hinner_lhs]
  have hmeas_F0 : Measurable (fun w : Vec m => F w Fin.elim0) :=
    hF.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_stdGaussProd m hmeas_F0]
  have hrhs_meas : Measurable (fun p : Vec m × (Fin 0 → ℝ) =>
      ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_jointDensity pol sigma)).mul hF
  rw [lintegral_prod _ hrhs_meas.aemeasurable]
  have hinner_rhs : ∀ w : Vec m,
      ∫⁻ y : Fin 0 → ℝ, ENNReal.ofReal (jointDensity pol sigma w y) * F w y ∂volume =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * F w Fin.elim0 := fun w => by
    have hconst : ∀ y : Fin 0 → ℝ,
        ENNReal.ofReal (jointDensity pol sigma w y) * F w y =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * F w Fin.elim0 := fun y => by
      rw [Subsingleton.elim y Fin.elim0]
      congr 1
      unfold jointDensity normSq dot
      simp [sq, neg_div]
    simp_rw [hconst, lintegral_const, volume_fin_zero_univ, mul_one]
  simp_rw [hinner_rhs]

private lemma exp_arg_succ_eq {s : ℝ} (hs : s ≠ 0) (a b c : ℝ) :
    -(1 / 2 : ℝ) * (a + (1 / s ^ 2) * b) + -(1 / 2 : ℝ) * (s⁻¹ * c) ^ 2 =
      -(1 / 2 : ℝ) * (a + (1 / s ^ 2) * (b + c ^ 2)) := by
  field_simp [hs]
  ring

private lemma jointDensity_succ_alg {m k : ℕ} {sigma : ℝ} (hsigma : 0 < sigma)
    (nw s_prev s_last : ℝ) :
    ((2 * Real.pi) ^ (-(((m + k : ℕ) : ℝ) / 2)) * sigma ^ (-(k : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (nw + (1 / sigma ^ 2) * s_prev))) *
      (sigma⁻¹ * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (sigma⁻¹ * s_last) ^ 2))) =
      (2 * Real.pi) ^ (-(((m + (k + 1) : ℕ) : ℝ) / 2)) * sigma ^ (-((k + 1 : ℕ) : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (nw + (1 / sigma ^ 2) * (s_prev + s_last ^ 2))) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hrpow_pi : (2 * Real.pi) ^ (-(((m + k : ℕ) : ℝ) / 2)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi) ^ (-(((m + (k + 1) : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    push_cast
    ring
  have hrpow_sig : sigma ^ (-(k : ℝ)) * sigma⁻¹ = sigma ^ (-((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_neg_one sigma, ← Real.rpow_add hsigma]
    congr 1
    push_cast
    ring
  have hexp_comb :
      Real.exp (-(1 / 2 : ℝ) * (nw + (1 / sigma ^ 2) * s_prev)) *
        Real.exp (-(1 / 2 : ℝ) * (sigma⁻¹ * s_last) ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * (nw + (1 / sigma ^ 2) * (s_prev + s_last ^ 2))) := by
    rw [← Real.exp_add, exp_arg_succ_eq hsigma.ne']
  rw [← hrpow_pi, ← hrpow_sig, ← hexp_comb]
  ring

private lemma jointDensity_succ_eq {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma) (w : Vec m) (y_prev : Fin k → ℝ) (y_last : ℝ) :
    jointDensity pol.init sigma w y_prev *
        (sigma⁻¹ * stdGaussPDF (sigma⁻¹ * (y_last - dot (pol.act (Fin.last k) y_prev) w))) =
      jointDensity pol sigma w (Fin.snoc y_prev y_last) := by
  unfold jointDensity stdGaussPDF HistoryPolicy.init
  have hsum_k : ∑ t : Fin (k + 1),
      ((Fin.snoc y_prev y_last : Fin (k + 1) → ℝ) t -
        dot (pol.act t (histPrefix t (Fin.snoc y_prev y_last))) w) ^ 2 =
      (∑ t : Fin k, (y_prev t - dot (pol.act t.castSucc (histPrefix t y_prev)) w) ^ 2) +
        (y_last - dot (pol.act (Fin.last k) y_prev) w) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.snoc_castSucc, histPrefix_castSucc_snoc]
    · rw [Fin.snoc_last, histPrefix_last_snoc]
  rw [hsum_k]
  push_cast
  have halg := jointDensity_succ_alg (m := m) (k := k) hsigma (normSq w)
    (∑ t : Fin k, (y_prev t - dot (pol.act t.castSucc (histPrefix t y_prev)) w) ^ 2)
    (y_last - dot (pol.act (Fin.last k) y_prev) w)
  push_cast at halg
  exact halg

private noncomputable def triangularKernel {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    (sigma : ℝ) (F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞)
    (w : Vec m) (y_prev : Fin k → ℝ) : ℝ≥0∞ :=
  ∫⁻ y_last : ℝ,
    ENNReal.ofReal (sigma⁻¹ * stdGaussPDF (sigma⁻¹ *
      (y_last - dot (pol.act (Fin.last k) y_prev) w))) *
    F w (Fin.snoc y_prev y_last) ∂volume

private lemma measurable_triangularKernel {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    (sigma : ℝ) {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (triangularKernel pol sigma F)) := by
  have h_ker : Measurable (fun p : (Vec m × (Fin k → ℝ)) × ℝ =>
      ENNReal.ofReal (sigma⁻¹ * stdGaussPDF (sigma⁻¹ *
        (p.2 - dot (pol.act (Fin.last k) p.1.2) p.1.1))) *
      F p.1.1 (Fin.snoc p.1.2 p.2)) := by
    refine Measurable.mul ?_ ?_
    · refine ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_stdGaussPDF.comp (measurable_const.mul ?_)))
      refine measurable_snd.sub ?_
      exact measurable_dot
        ((pol.measurable_act (Fin.last k)).comp (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_fst)
    · exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snoc k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact h_ker.lintegral_prod_right

private lemma triangular_integral_succ_step {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma)
    {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (w : Vec m) :
    ∫⁻ z : Fin (k + 1) → ℝ, F w (runRecord pol sigma w z) ∂stdGaussProd (k + 1) =
      ∫⁻ z_prev : Fin k → ℝ,
        triangularKernel pol sigma F w (runRecord pol.init sigma w z_prev) ∂stdGaussProd k := by
  rw [(measurePreserving_snoc_stdGaussProd k).lintegral_map_equiv
    (fun z : Fin (k + 1) → ℝ => F w (runRecord pol sigma w z))]
  have hmeas_z : Measurable (fun z : Fin (k + 1) → ℝ => F w (runRecord pol sigma w z)) :=
    hF.comp (measurable_const.prodMk ((measurable_runRecord pol sigma).comp
      (measurable_const.prodMk measurable_id)))
  have hmeas_p : Measurable (fun p : (Fin k → ℝ) × ℝ =>
      F w (runRecord pol sigma w (Fin.snoc p.1 p.2))) :=
    hmeas_z.comp (measurable_snoc k)
  simp_rw [snocMeasEquiv_apply]
  rw [lintegral_prod _ hmeas_p.aemeasurable]
  refine lintegral_congr fun z_prev => ?_
  have hrun_rw : (fun z_last : ℝ => F w (runRecord pol sigma w (Fin.snoc z_prev z_last))) =
      fun z_last => F w (Fin.snoc (runRecord pol.init sigma w z_prev)
        (dot (pol.act (Fin.last k) (runRecord pol.init sigma w z_prev)) w + sigma * z_last)) := by
    ext z_last
    rw [runRecord_succ]
  rw [hrun_rw]
  let G : ℝ → ℝ≥0∞ := fun y_last => F w (Fin.snoc (runRecord pol.init sigma w z_prev) y_last)
  have hG : Measurable G :=
    hF.comp (measurable_const.prodMk
      ((measurable_snoc k).comp (measurable_const.prodMk measurable_id)))
  exact lintegral_affine_stdGaussian1D hsigma hG

private lemma triangular_integral_succ_lhs_1 {K m : ℕ} (pol : HistoryPolicy m K)
    (sigma : ℝ) {F : Vec m → (Fin K → ℝ) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p : Vec m × (Fin K → ℝ), F p.1 (runRecord pol sigma p.1 p.2)
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      ∫⁻ w : Vec m, ∫⁻ z : Fin K → ℝ,
        F w (runRecord pol sigma w z) ∂stdGaussProd K ∂stdGaussProd m := by
  have hlhs_meas : Measurable (fun p : Vec m × (Fin K → ℝ) =>
      F p.1 (runRecord pol sigma p.1 p.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_runRecord pol sigma))
  exact lintegral_prod (fun p : Vec m × (Fin K → ℝ) =>
    F p.1 (runRecord pol sigma p.1 p.2)) hlhs_meas.aemeasurable

private lemma triangular_integral_succ_lhs_2 {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma)
    {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ w : Vec m, ∫⁻ z : Fin (k + 1) → ℝ,
        F w (runRecord pol sigma w z) ∂stdGaussProd (k + 1) ∂stdGaussProd m) =
      ∫⁻ w : Vec m, ∫⁻ z_prev : Fin k → ℝ,
        triangularKernel pol sigma F w (runRecord pol.init sigma w z_prev)
        ∂stdGaussProd k ∂stdGaussProd m :=
  lintegral_congr (triangular_integral_succ_step pol hsigma hF)

private lemma triangular_integral_succ_lhs {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma)
    {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p : Vec m × (Fin (k + 1) → ℝ), F p.1 (runRecord pol sigma p.1 p.2)
        ∂((stdGaussProd m).prod (stdGaussProd (k + 1))) =
      ∫⁻ p : Vec m × (Fin k → ℝ),
        triangularKernel pol sigma F p.1 (runRecord pol.init sigma p.1 p.2)
        ∂((stdGaussProd m).prod (stdGaussProd k)) :=
  (triangular_integral_succ_lhs_1 pol sigma hF).trans
    ((triangular_integral_succ_lhs_2 pol hsigma hF).trans
      (triangular_integral_succ_lhs_1 pol.init sigma (measurable_triangularKernel pol sigma hF)).symm)

private lemma triangular_integral_succ_rhs_w {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma)
    {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) (w : Vec m) :
    ∫⁻ y_prev : Fin k → ℝ,
        ENNReal.ofReal (jointDensity pol.init sigma w y_prev) *
          triangularKernel pol sigma F w y_prev ∂volume =
      ∫⁻ y : Fin (k + 1) → ℝ,
        ENNReal.ofReal (jointDensity pol sigma w y) * F w y ∂volume := by
  rw [(measurePreserving_snoc_volume k).lintegral_map_equiv
    (fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (jointDensity pol sigma w y) * F w y)]
  have hmeas_y : Measurable (fun y : Fin (k + 1) → ℝ =>
      ENNReal.ofReal (jointDensity pol sigma w y) * F w y) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_jointDensity pol sigma).comp (measurable_const.prodMk measurable_id))).mul
      (hF.comp (measurable_const.prodMk measurable_id))
  have hmeas_pair : Measurable (fun p : (Fin k → ℝ) × ℝ =>
      ENNReal.ofReal (jointDensity pol sigma w (Fin.snoc p.1 p.2)) * F w (Fin.snoc p.1 p.2)) :=
    hmeas_y.comp (measurable_snoc k)
  simp_rw [snocMeasEquiv_apply]
  rw [lintegral_prod _ hmeas_pair.aemeasurable]
  refine lintegral_congr fun y_prev => ?_
  unfold triangularKernel
  have hmeas_ylast : Measurable (fun y_last : ℝ =>
      ENNReal.ofReal (sigma⁻¹ * stdGaussPDF (sigma⁻¹ *
        (y_last - dot (pol.act (Fin.last k) y_prev) w))) * F w (Fin.snoc y_prev y_last)) := by
    refine Measurable.mul ?_ ?_
    · refine ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_stdGaussPDF.comp (measurable_const.mul (measurable_id.sub measurable_const))))
    · exact hF.comp (measurable_const.prodMk
        ((measurable_snoc k).comp (measurable_const.prodMk measurable_id)))
  rw [← lintegral_const_mul _ hmeas_ylast]
  refine lintegral_congr fun y_last => ?_
  rw [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul (jointDensity_nonneg pol.init sigma hsigma w y_prev),
    jointDensity_succ_eq pol hsigma w y_prev y_last]

private lemma triangular_integral_succ_rhs {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma)
    {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p : Vec m × (Fin k → ℝ),
        ENNReal.ofReal (jointDensity pol.init sigma p.1 p.2) *
          triangularKernel pol sigma F p.1 p.2
        ∂((volume : Measure (Vec m)).prod (volume : Measure (Fin k → ℝ))) =
      ∫⁻ p : Vec m × (Fin (k + 1) → ℝ),
        ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2
        ∂((volume : Measure (Vec m)).prod (volume : Measure (Fin (k + 1) → ℝ))) := by
  have hF'_meas := measurable_triangularKernel pol sigma hF
  have hm_ih : Measurable (fun p : Vec m × (Fin k → ℝ) =>
      ENNReal.ofReal (jointDensity pol.init sigma p.1 p.2) *
        triangularKernel pol sigma F p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_jointDensity pol.init sigma)).mul hF'_meas
  rw [lintegral_prod _ hm_ih.aemeasurable]
  have hm_rhs_full : Measurable (fun p : Vec m × (Fin (k + 1) → ℝ) =>
      ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_jointDensity pol sigma)).mul hF
  rw [lintegral_prod _ hm_rhs_full.aemeasurable]
  exact lintegral_congr (triangular_integral_succ_rhs_w pol hsigma hF)

private lemma triangular_integral_succ {k m : ℕ} (pol : HistoryPolicy m (k + 1))
    {sigma : ℝ} (hsigma : 0 < sigma)
    (ih : ∀ {F' : Vec m → (Fin k → ℝ) → ℝ≥0∞}, Measurable (Function.uncurry F') →
      ∫⁻ p : Vec m × (Fin k → ℝ), F' p.1 (runRecord pol.init sigma p.1 p.2)
          ∂((stdGaussProd m).prod (stdGaussProd k)) =
        ∫⁻ p : Vec m × (Fin k → ℝ),
          ENNReal.ofReal (jointDensity pol.init sigma p.1 p.2) * F' p.1 p.2
          ∂((volume : Measure (Vec m)).prod (volume : Measure (Fin k → ℝ))))
    {F : Vec m → (Fin (k + 1) → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p : Vec m × (Fin (k + 1) → ℝ), F p.1 (runRecord pol sigma p.1 p.2)
        ∂((stdGaussProd m).prod (stdGaussProd (k + 1))) =
      ∫⁻ p : Vec m × (Fin (k + 1) → ℝ),
        ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2
        ∂((volume : Measure (Vec m)).prod (volume : Measure (Fin (k + 1) → ℝ))) := by
  rw [triangular_integral_succ_lhs pol hsigma hF]
  rw [ih (measurable_triangularKernel pol sigma hF)]
  exact triangular_integral_succ_rhs pol hsigma hF

/-- **Root Theorem 1 (`triangular_integral`)**: Iterated 1D Borel triangular pushforward
for any `HistoryPolicy m K` and any non-negative measurable test function `F`. -/
theorem triangular_integral {K m : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ} (hsigma : 0 < sigma)
    {F : Vec m → (Fin K → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ p : Vec m × (Fin K → ℝ), F p.1 (runRecord pol sigma p.1 p.2)
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      ∫⁻ p : Vec m × (Fin K → ℝ),
        ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2
        ∂((volume : Measure (Vec m)).prod (volume : Measure (Fin K → ℝ))) := by
  induction K with
  | zero => exact triangular_integral_zero pol hsigma hF
  | succ k ih =>
      exact triangular_integral_succ pol hsigma (fun hF' => ih pol.init hF') hF

/-! ## Section 2: Precision Matrix, Posterior Moments, and Spectral Diagonalization -/

/-- Rank-1 outer product `u uᵀ` as a matrix. -/
noncomputable def outer {m : ℕ} (u : Vec m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.vecMulVec u u

/-- Pathwise precision matrix `Q(y) = I + σ⁻² ∑_t a_t(y_{<t}) a_t(y_{<t})ᵀ`. -/
noncomputable def precision {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + (1 / sigma ^ 2) • ∑ t : Fin K, outer (pol.act t (histPrefix t y))

/-- Posterior covariance matrix `Σ(y) = Q(y)⁻¹`. -/
noncomputable def Sigma {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (precision pol sigma y)⁻¹

/-- Pathwise linear statistic `b(y) = σ⁻² ∑_t y_t a_t(y_{<t})`. -/
noncomputable def bVec {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Vec m :=
  (1 / sigma ^ 2) • ∑ t : Fin K, y t • pol.act t (histPrefix t y)

/-- Posterior mean `μ(y) = Σ(y) b(y)`. -/
noncomputable def postMean {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Vec m :=
  Sigma pol sigma y *ᵥ bVec pol sigma y

/-- Quadratic residual `q(y) = σ⁻² ‖y‖² - ⟨b(y), μ(y)⟩`. -/
noncomputable def quadRes {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : ℝ :=
  (1 / sigma ^ 2) * normSq y - dot (bVec pol sigma y) (postMean pol sigma y)

/-- Marginal Gaussian density `p(y)` obtained by integrating out `w`. -/
noncomputable def margDensity {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(K : ℝ) / 2) * sigma ^ (-(K : ℝ)) *
    (precision pol sigma y).det ^ (-(1 / 2 : ℝ)) * Real.exp (-quadRes pol sigma y / 2)

lemma dot_eq_dotProduct {m : ℕ} (u v : Vec m) : dot u v = u ⬝ᵥ v := rfl

lemma precision_sub_one_eq {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ) :
    precision pol sigma y - 1 =
      (1 / sigma ^ 2) • ∑ t : Fin K, outer (pol.act t (histPrefix t y)) := by
  unfold precision
  exact add_sub_cancel_left _ _

lemma precision_sub_one_posSemidef {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y - 1).PosSemidef := by
  rw [precision_sub_one_eq]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Matrix.posSemidef_sum Finset.univ fun t _ => ?_
  exact Matrix.posSemidef_vecMulVec_self_star (pol.act t (histPrefix t y))

lemma precision_posDef {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y).PosDef := by
  unfold precision
  refine Matrix.PosDef.one.add_posSemidef ?_
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Matrix.posSemidef_sum Finset.univ fun t _ => ?_
  exact Matrix.posSemidef_vecMulVec_self_star (pol.act t (histPrefix t y))

lemma precision_isHermitian {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y).IsHermitian :=
  (precision_posDef pol sigma y).isHermitian

lemma precision_isSymm {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y).IsSymm :=
  (precision_isHermitian pol sigma y).isSymm

lemma precision_det_pos {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : 0 < (precision pol sigma y).det :=
  (precision_posDef pol sigma y).det_pos

lemma Sigma_posDef {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (Sigma pol sigma y).PosDef :=
  (precision_posDef pol sigma y).inv

lemma Sigma_isHermitian {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (Sigma pol sigma y).IsHermitian :=
  (Sigma_posDef pol sigma y).isHermitian

lemma Sigma_isSymm {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (Sigma pol sigma y).IsSymm :=
  (Sigma_isHermitian pol sigma y).isSymm

lemma precision_mul_Sigma {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : precision pol sigma y * Sigma pol sigma y = 1 :=
  Matrix.mul_nonsing_inv _ (precision_det_pos pol sigma y).ne'.isUnit

lemma Sigma_mul_precision {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Sigma pol sigma y * precision pol sigma y = 1 :=
  Matrix.nonsing_inv_mul _ (precision_det_pos pol sigma y).ne'.isUnit

lemma precision_mulVec_postMean {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : precision pol sigma y *ᵥ postMean pol sigma y = bVec pol sigma y := by
  unfold postMean
  rw [Matrix.mulVec_mulVec, precision_mul_Sigma, Matrix.one_mulVec]

lemma precision_sub_one_trace_le {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y - 1).trace ≤ (K : ℝ) / sigma ^ 2 := by
  rw [precision_sub_one_eq, Matrix.trace_smul, Matrix.trace_sum]
  have hsum : ∑ t : Fin K, (outer (pol.act t (histPrefix t y))).trace ≤ (K : ℝ) := by
    calc ∑ t : Fin K, (outer (pol.act t (histPrefix t y))).trace
        = ∑ t : Fin K, normSq (pol.act t (histPrefix t y)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          unfold outer normSq
          rw [Matrix.trace_vecMulVec, dot_eq_dotProduct]
      _ ≤ ∑ _t : Fin K, (1 : ℝ) := Finset.sum_le_sum fun t _ => pol.normSq_le_one t (histPrefix t y)
      _ = (K : ℝ) := by simp
  rw [smul_eq_mul, one_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (LinearMap.mem_range_self A.mulVecLin x))
      (Submodule.mem_sup_right (LinearMap.mem_range_self B.mulVecLin x))
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma matrix_rank_sum_le {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma precision_sub_one_rank_le {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y - 1).rank ≤ min K m := by
  rw [precision_sub_one_eq]
  refine le_min ?_ (Matrix.rank_le_width _)
  have hsmul : ((1 / sigma ^ 2) • ∑ t : Fin K, outer (pol.act t (histPrefix t y))).rank ≤
      (∑ t : Fin K, outer (pol.act t (histPrefix t y))).rank := by
    by_cases hc : (1 / sigma ^ 2 : ℝ) = 0
    · rw [hc, zero_smul, Matrix.rank_zero]
      exact Nat.zero_le _
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
  refine hsmul.trans ((matrix_rank_sum_le Finset.univ _).trans ?_)
  calc ∑ t : Fin K, (outer (pol.act t (histPrefix t y))).rank
      ≤ ∑ _t : Fin K, 1 := Finset.sum_le_sum fun t _ => Matrix.rank_vecMulVec_le _ _
    _ = K := by simp

lemma dot_outer_mulVec {m : ℕ} (u w : Vec m) :
    dot w (outer u *ᵥ w) = (dot u w) ^ 2 := by
  unfold outer
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dot_smul_right]
  rw [dot_eq_dotProduct, dot_comm u w, dot_eq_dotProduct, dotProduct_comm u w, sq]

lemma square_completion {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (w : Vec m) :
    normSq w + (1 / sigma ^ 2) *
        ∑ t : Fin K, (y t - dot (pol.act t (histPrefix t y)) w) ^ 2 =
      dot (w - postMean pol sigma y) (precision pol sigma y *ᵥ (w - postMean pol sigma y)) +
        quadRes pol sigma y := by
  let a : Fin K → Vec m := fun t => pol.act t (histPrefix t y)
  let Q := precision pol sigma y
  let b := bVec pol sigma y
  let μ := postMean pol sigma y
  have hQ_symm : Q.IsSymm := precision_isSymm pol sigma y
  have hQμ : Q *ᵥ μ = b := precision_mulVec_postMean pol sigma y
  have hsum_exp : ∑ t : Fin K, (y t - dot (a t) w) ^ 2 =
      normSq y - 2 * ∑ t : Fin K, y t * dot (a t) w + ∑ t : Fin K, (dot (a t) w) ^ 2 := by
    have hpt : ∀ t : Fin K, (y t - dot (a t) w) ^ 2 =
        (y t) ^ 2 - 2 * (y t * dot (a t) w) + (dot (a t) w) ^ 2 := fun t => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold normSq dot
    simp_rw [sq]
  have hb_dot : (1 / sigma ^ 2) * ∑ t : Fin K, y t * dot (a t) w = dot b w := by
    have hsum_b : ∑ t : Fin K, y t * dot (a t) w =
        dot (∑ t : Fin K, y t • a t) w := by
      unfold dot
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_b]
    change (1 / sigma ^ 2) * dot (∑ t : Fin K, y t • a t) w = dot ((1 / sigma ^ 2) • ∑ t : Fin K, y t • a t) w
    rw [dot_smul_left]
  have hQ_w : dot w (Q *ᵥ w) = normSq w + (1 / sigma ^ 2) * ∑ t : Fin K, (dot (a t) w) ^ 2 := by
    change dot w ((1 + (1 / sigma ^ 2) • ∑ t : Fin K, outer (a t)) *ᵥ w) = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
      dot_add_right, dot_smul_right]
    congr 1
    congr 1
    unfold dot
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact dot_outer_mulVec (a t) w
  have hrhs_exp : dot (w - μ) (Q *ᵥ (w - μ)) =
      dot w (Q *ᵥ w) - 2 * dot b w + dot b μ := by
    rw [Matrix.mulVec_sub, dot_sub_left, dot_sub_right, dot_sub_right]
    have hμw : dot μ (Q *ᵥ w) = dot w (Q *ᵥ μ) := by
      rw [dot_eq_dotProduct, dot_eq_dotProduct, hQ_symm.dotProduct_mulVec_comm]
    rw [hμw, hQμ, dot_comm w b, dot_comm μ b]
    ring
  rw [hsum_exp]
  change normSq w + (1 / sigma ^ 2) * (normSq y - 2 * ∑ t : Fin K, y t * dot (a t) w +
      ∑ t : Fin K, (dot (a t) w) ^ 2) =
    dot (w - μ) (Q *ᵥ (w - μ)) + ((1 / sigma ^ 2) * normSq y - dot b μ)
  rw [hrhs_exp, hQ_w, mul_add, mul_sub, ← mul_assoc, mul_comm (1 / sigma ^ 2) 2, mul_assoc, hb_dot]
  ring

lemma quadRes_nonneg {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : 0 ≤ quadRes pol sigma y := by
  have hsc := square_completion pol sigma y (postMean pol sigma y)
  rw [sub_self, Matrix.mulVec_zero, dot_zero_left, zero_add] at hsc
  rw [← hsc]
  have hnn_sum : 0 ≤ ∑ t : Fin K,
      (y t - dot (pol.act t (histPrefix t y)) (postMean pol sigma y)) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hnw : 0 ≤ normSq (postMean pol sigma y) := normSq_nonneg _
  positivity

lemma margDensity_pos {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ} (hsigma : 0 < sigma)
    (y : Fin K → ℝ) : 0 < margDensity pol sigma y := by
  unfold margDensity
  have hdet := precision_det_pos pol sigma y
  positivity

lemma margDensity_nonneg {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ} (hsigma : 0 < sigma)
    (y : Fin K → ℝ) : 0 ≤ margDensity pol sigma y :=
  (margDensity_pos pol hsigma y).le

/-! ### 1D Gaussian 0th, 1st, and 2nd Moments -/

lemma gaussian1D_zero (a : ℝ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) ∂volume = Real.sqrt (Real.pi / a) :=
  integral_gaussian a

lemma gaussian1D_first (a : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2) ∂volume = 0 := by
  have hneg : ∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2) ∂volume =
      ∫ x : ℝ, x * Real.exp (-a * x ^ 2) ∂volume :=
    integral_neg_eq_self (fun x : ℝ => x * Real.exp (-a * x ^ 2)) volume
  have hneg2 : ∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2) ∂volume =
      -∫ x : ℝ, x * Real.exp (-a * x ^ 2) ∂volume := by
    simp only [neg_sq, neg_mul, integral_neg]
  linarith

lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := by
  have hdom : Integrable (fun x : ℝ => (2 / a) * Real.exp (-(a / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (half_pos ha)).const_mul (2 / a)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have hexp_ge : 1 + (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
  have hx2_le : x ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) := by
    have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by linarith
    calc x ^ 2 = (2 / a) * ((a / 2) * x ^ 2) := by field_simp [ha.ne']
      _ ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [Real.norm_of_nonneg (by positivity)]
  calc x ^ 2 * Real.exp (-a * x ^ 2)
      ≤ ((2 / a) * Real.exp ((a / 2) * x ^ 2)) * Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right hx2_le (Real.exp_pos _).le
    _ = (2 / a) * (Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2)) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

lemma gaussian1D_second {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) ∂volume =
      (2 * a)⁻¹ * Real.sqrt (Real.pi / a) := by
  let u : ℝ → ℝ := fun x => x
  let u' : ℝ → ℝ := fun _ => 1
  let v : ℝ → ℝ := fun x => -(2 * a)⁻¹ * Real.exp (-a * x ^ 2)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-a * x ^ 2)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ => hasDerivAt_id' x
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := by
    intro x _
    have hpow : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-a * (2 * x)) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (-a)
      simpa [Nat.cast_ofNat] using hp
    have hexp := hpow.exp
    have hmul := hexp.const_mul (-(2 * a)⁻¹)
    convert hmul using 1
    simp only [v']
    field_simp [ha.ne']
  have huv' : Integrable (u * v') volume := by
    have heq : (u * v') = fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2) := by
      ext x; simp [u, v']; ring
    rw [heq]
    exact integrable_sq_mul_exp_neg_mul_sq ha
  have hu'v : Integrable (u' * v) volume := by
    have heq : (u' * v) = fun x : ℝ => -(2 * a)⁻¹ * Real.exp (-a * x ^ 2) := by
      ext x; simp [u', v]
    rw [heq]
    exact (integrable_exp_neg_mul_sq ha).const_mul _
  have huv : Integrable (u * v) volume := by
    have heq : (u * v) = fun x : ℝ => -(2 * a)⁻¹ * (x * Real.exp (-a * x ^ 2)) := by
      ext x; simp [u, v]; ring
    rw [heq]
    exact (integrable_mul_exp_neg_mul_sq ha).const_mul _
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  have hlhs : (∫ x : ℝ, u x * v' x ∂volume) = ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [u, v']; ring
  have hrhs : -∫ x : ℝ, u' x * v x ∂volume = (2 * a)⁻¹ * Real.sqrt (Real.pi / a) := by
    have heq : (fun x : ℝ => u' x * v x) = fun x => -(2 * a)⁻¹ * Real.exp (-a * x ^ 2) := by
      ext x; simp [u', v]
    rw [integral_congr_ae (ae_of_all _ fun x => congrFun heq x), integral_const_mul,
      integral_gaussian a]
    ring
  rw [← hlhs, hibp, hrhs]

/-! ### Multidimensional Product Gaussian Integrals & Spectral Diagonalization -/

private noncomputable def prodExp {m : ℕ} (lam : Fin m → ℝ) (z : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, Real.exp (-(lam i / 2) * (z i) ^ 2)

private lemma integrable_prodExp {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i) :
    Integrable (prodExp lam) volume := by
  unfold prodExp
  rw [volume_pi]
  exact Integrable.fin_nat_prod (f := fun i x => Real.exp (-(lam i / 2) * x ^ 2))
    fun i => integrable_exp_neg_mul_sq (half_pos (hlam i))

private lemma integral_prodExp {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∫ z : Fin m → ℝ, prodExp lam z ∂volume = ∏ i : Fin m, Real.sqrt (2 * Real.pi / lam i) := by
  unfold prodExp
  rw [integral_fintype_prod_volume_eq_prod (fun i x => Real.exp (-(lam i / 2) * x ^ 2))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussian1D_zero (lam i / 2)]
  congr 1
  field_simp [(hlam i).ne']

private lemma prodExp_mul_coord_eq {m : ℕ} (lam : Fin m → ℝ) (j : Fin m) (z : Fin m → ℝ) :
    prodExp lam z * z j =
      ∏ i : Fin m,
        (if i = j then z i * Real.exp (-(lam i / 2) * (z i) ^ 2)
          else Real.exp (-(lam i / 2) * (z i) ^ 2)) := by
  unfold prodExp
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun i => Real.exp (-(lam i / 2) * (z i) ^ 2)) (Finset.mem_univ j)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun i => if i = j then z i * Real.exp (-(lam i / 2) * (z i) ^ 2)
      else Real.exp (-(lam i / 2) * (z i) ^ 2)) (Finset.mem_univ j)
  rw [← h1]
  have herase : ∏ i ∈ Finset.univ.erase j,
      (if i = j then z i * Real.exp (-(lam i / 2) * (z i) ^ 2)
        else Real.exp (-(lam i / 2) * (z i) ^ 2)) =
      ∏ i ∈ Finset.univ.erase j, Real.exp (-(lam i / 2) * (z i) ^ 2) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [← h2]
  split_ifs with h
  · rw [herase]
    ring
  · exact absurd rfl h

private lemma integrable_prodExp_mul_coord {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i)
    (j : Fin m) :
    Integrable (fun z : Fin m → ℝ => prodExp lam z * z j) volume := by
  simp_rw [prodExp_mul_coord_eq]
  rw [volume_pi]
  refine Integrable.fin_nat_prod
    (f := fun i x => if i = j then x * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2)) fun i => ?_
  by_cases hij : i = j
  · subst hij
    simpa using integrable_mul_exp_neg_mul_sq (half_pos (hlam i))
  · simp only [hij, ite_false]
    exact integrable_exp_neg_mul_sq (half_pos (hlam i))

private lemma integral_prodExp_mul_coord {m : ℕ} {lam : Fin m → ℝ} (_hlam : ∀ i, 0 < lam i)
    (j : Fin m) :
    ∫ z : Fin m → ℝ, prodExp lam z * z j ∂volume = 0 := by
  simp_rw [prodExp_mul_coord_eq]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i x => if i = j then x * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2))]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [ite_true]
  exact gaussian1D_first (lam j / 2)

private lemma prodExp_mul_coord_sq_eq {m : ℕ} (lam : Fin m → ℝ) (j : Fin m) (z : Fin m → ℝ) :
    prodExp lam z * (z j) ^ 2 =
      ∏ i : Fin m,
        (if i = j then (z i) ^ 2 * Real.exp (-(lam i / 2) * (z i) ^ 2)
          else Real.exp (-(lam i / 2) * (z i) ^ 2)) := by
  unfold prodExp
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun i => Real.exp (-(lam i / 2) * (z i) ^ 2)) (Finset.mem_univ j)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun i => if i = j then (z i) ^ 2 * Real.exp (-(lam i / 2) * (z i) ^ 2)
      else Real.exp (-(lam i / 2) * (z i) ^ 2)) (Finset.mem_univ j)
  rw [← h1]
  have herase : ∏ i ∈ Finset.univ.erase j,
      (if i = j then (z i) ^ 2 * Real.exp (-(lam i / 2) * (z i) ^ 2)
        else Real.exp (-(lam i / 2) * (z i) ^ 2)) =
      ∏ i ∈ Finset.univ.erase j, Real.exp (-(lam i / 2) * (z i) ^ 2) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]
  rw [← h2]
  split_ifs with h
  · rw [herase]
    ring
  · exact absurd rfl h

private lemma integrable_prodExp_mul_coord_sq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i)
    (j : Fin m) :
    Integrable (fun z : Fin m → ℝ => prodExp lam z * (z j) ^ 2) volume := by
  simp_rw [prodExp_mul_coord_sq_eq]
  rw [volume_pi]
  refine Integrable.fin_nat_prod
    (f := fun i x => if i = j then x ^ 2 * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2)) fun i => ?_
  by_cases hij : i = j
  · subst hij
    simpa using integrable_sq_mul_exp_neg_mul_sq (half_pos (hlam i))
  · simp only [hij, ite_false]
    exact integrable_exp_neg_mul_sq (half_pos (hlam i))

private lemma integral_prodExp_mul_coord_sq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i)
    (j : Fin m) :
    ∫ z : Fin m → ℝ, prodExp lam z * (z j) ^ 2 ∂volume =
      (lam j)⁻¹ * ∫ z : Fin m → ℝ, prodExp lam z ∂volume := by
  simp_rw [prodExp_mul_coord_sq_eq]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i x => if i = j then x ^ 2 * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2))]
  rw [integral_prodExp hlam]
  have hL := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun i => ∫ x : ℝ, (if i = j then x ^ 2 * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2)) ∂volume) (Finset.mem_univ j)
  have hR := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun i => Real.sqrt (2 * Real.pi / lam i)) (Finset.mem_univ j)
  rw [← hL, ← hR]
  have herase : ∏ i ∈ Finset.univ.erase j,
      ∫ x : ℝ, (if i = j then x ^ 2 * Real.exp (-(lam i / 2) * x ^ 2)
        else Real.exp (-(lam i / 2) * x ^ 2)) ∂volume =
      ∏ i ∈ Finset.univ.erase j, Real.sqrt (2 * Real.pi / lam i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.ne_of_mem_erase hi, ite_false, gaussian1D_zero (lam i / 2)]
    congr 1
    field_simp [(hlam i).ne']
  rw [herase]
  have hj_term : ∫ x : ℝ, (if j = j then x ^ 2 * Real.exp (-(lam j / 2) * x ^ 2)
      else Real.exp (-(lam j / 2) * x ^ 2)) ∂volume =
      (lam j)⁻¹ * Real.sqrt (2 * Real.pi / lam j) := by
    simp only [ite_true, gaussian1D_second (half_pos (hlam j))]
    congr 1
    · field_simp [(hlam j).ne']
    · congr 1
      field_simp [(hlam j).ne']
  rw [hj_term, mul_assoc]

private lemma prodExp_mul_coord_mul_eq {m : ℕ} (lam : Fin m → ℝ) {j k : Fin m} (hjk : j ≠ k)
    (z : Fin m → ℝ) :
    prodExp lam z * (z j * z k) =
      ∏ i : Fin m,
        (if i = j then z i * Real.exp (-(lam i / 2) * (z i) ^ 2)
          else if i = k then z i * Real.exp (-(lam i / 2) * (z i) ^ 2)
          else Real.exp (-(lam i / 2) * (z i) ^ 2)) := by
  unfold prodExp
  let f : Fin m → ℝ := fun i => Real.exp (-(lam i / 2) * (z i) ^ 2)
  let g : Fin m → ℝ := fun i =>
    if i = j then z i * f i else if i = k then z i * f i else f i
  have hk_er : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  have h1 : f j * (f k * ∏ i ∈ (Finset.univ.erase j).erase k, f i) = ∏ i : Fin m, f i := by
    rw [Finset.mul_prod_erase (Finset.univ.erase j) f hk_er,
      Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have h2 : g j * (g k * ∏ i ∈ (Finset.univ.erase j).erase k, g i) = ∏ i : Fin m, g i := by
    rw [Finset.mul_prod_erase (Finset.univ.erase j) g hk_er,
      Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  have herase : ∏ i ∈ (Finset.univ.erase j).erase k, g i =
      ∏ i ∈ (Finset.univ.erase j).erase k, f i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have hij : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp only [g, hij, ite_false, hik]
  have hgj : g j = z j * f j := by simp [g]
  have hgk : g k = z k * f k := by simp [g, hjk.symm]
  have hmain : (∏ i : Fin m, f i) * (z j * z k) = ∏ i : Fin m, g i := by
    rw [← h1, ← h2, hgj, hgk, herase]
    ring
  simpa [f, g] using hmain

private lemma integrable_prodExp_mul_coord_mul {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 < lam i) {j k : Fin m} (hjk : j ≠ k) :
    Integrable (fun z : Fin m → ℝ => prodExp lam z * (z j * z k)) volume := by
  simp_rw [prodExp_mul_coord_mul_eq lam hjk]
  rw [volume_pi]
  refine Integrable.fin_nat_prod
    (f := fun i x => if i = j then x * Real.exp (-(lam i / 2) * x ^ 2)
      else if i = k then x * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2)) fun i => ?_
  by_cases hij : i = j
  · subst hij
    simpa using integrable_mul_exp_neg_mul_sq (half_pos (hlam i))
  · by_cases hik : i = k
    · subst hik
      simp only [hij, ite_false, ite_true]
      exact integrable_mul_exp_neg_mul_sq (half_pos (hlam i))
    · simp only [hij, hik, ite_false]
      exact integrable_exp_neg_mul_sq (half_pos (hlam i))

private lemma integral_prodExp_mul_coord_mul {m : ℕ} {lam : Fin m → ℝ}
    (_hlam : ∀ i, 0 < lam i) {j k : Fin m} (hjk : j ≠ k) :
    ∫ z : Fin m → ℝ, prodExp lam z * (z j * z k) ∂volume = 0 := by
  simp_rw [prodExp_mul_coord_mul_eq lam hjk]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i x => if i = j then x * Real.exp (-(lam i / 2) * x ^ 2)
      else if i = k then x * Real.exp (-(lam i / 2) * x ^ 2)
      else Real.exp (-(lam i / 2) * x ^ 2))]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [ite_true]
  exact gaussian1D_first (lam j / 2)

private lemma prodExp_mul_dot_sq_eq {m : ℕ} (lam : Fin m → ℝ) (c : Vec m) (z : Fin m → ℝ) :
    prodExp lam z * (dot c z) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m, (c j * c k) * (prodExp lam z * (z j * z k)) := by
  unfold dot
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma integrable_prodExp_mul_dot_sq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i)
    (c : Vec m) :
    Integrable (fun z : Fin m → ℝ => prodExp lam z * (dot c z) ^ 2) volume := by
  simp_rw [prodExp_mul_dot_sq_eq]
  refine integrable_finsetSum Finset.univ (f := fun j z =>
    ∑ k : Fin m, (c j * c k) * (prodExp lam z * (z j * z k))) fun j _ => ?_
  refine integrable_finsetSum Finset.univ (f := fun k z =>
    (c j * c k) * (prodExp lam z * (z j * z k))) fun k _ => ?_
  refine Integrable.const_mul ?_ (c j * c k)
  by_cases hjk : j = k
  · subst hjk
    simpa [sq] using integrable_prodExp_mul_coord_sq hlam j
  · exact integrable_prodExp_mul_coord_mul hlam hjk

private lemma integral_prodExp_mul_dot_sq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i)
    (c : Vec m) :
    ∫ z : Fin m → ℝ, prodExp lam z * (dot c z) ^ 2 ∂volume =
      (∑ j : Fin m, (c j) ^ 2 * (lam j)⁻¹) * ∫ z : Fin m → ℝ, prodExp lam z ∂volume := by
  simp_rw [prodExp_mul_dot_sq_eq]
  rw [integral_finsetSum Finset.univ (f := fun j z =>
      ∑ k : Fin m, (c j * c k) * (prodExp lam z * (z j * z k))) fun j _ =>
      integrable_finsetSum Finset.univ (f := fun k z =>
        (c j * c k) * (prodExp lam z * (z j * z k))) fun k _ => ?_]
  swap
  · refine Integrable.const_mul ?_ (c j * c k)
    by_cases hjk : j = k
    · subst hjk; simpa [sq] using integrable_prodExp_mul_coord_sq hlam j
    · exact integrable_prodExp_mul_coord_mul hlam hjk
  have hrow : ∀ j : Fin m,
      ∫ z : Fin m → ℝ, ∑ k : Fin m, (c j * c k) * (prodExp lam z * (z j * z k)) ∂volume =
        (c j) ^ 2 * (lam j)⁻¹ * ∫ z : Fin m → ℝ, prodExp lam z ∂volume := by
    intro j
    rw [integral_finsetSum Finset.univ (f := fun k z =>
        (c j * c k) * (prodExp lam z * (z j * z k))) fun k _ => ?_]
    swap
    · refine Integrable.const_mul ?_ (c j * c k)
      by_cases hjk : j = k
      · subst hjk; simpa [sq] using integrable_prodExp_mul_coord_sq hlam j
      · exact integrable_prodExp_mul_coord_mul hlam hjk
    have hdiag : ∀ k : Fin m,
        ∫ z : Fin m → ℝ, (c j * c k) * (prodExp lam z * (z j * z k)) ∂volume =
          if k = j then (c j) ^ 2 * (lam j)⁻¹ * ∫ z : Fin m → ℝ, prodExp lam z ∂volume else 0 := by
      intro k
      rw [integral_const_mul]
      by_cases hkj : k = j
      · subst hkj
        have hsq : (fun z : Fin m → ℝ => prodExp lam z * (z k * z k)) =
            fun z => prodExp lam z * (z k) ^ 2 := by
          ext z; rw [sq]
        simp only [ite_true]
        rw [hsq, integral_prodExp_mul_coord_sq hlam k]
        ring
      · simp only [hkj, ite_false]
        rw [integral_prodExp_mul_coord_mul hlam (Ne.symm hkj), mul_zero]
    simp [hdiag]
  simp_rw [hrow, Finset.sum_mul]

private lemma integrable_prodExp_mul_normSq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i) :
    Integrable (fun z : Fin m → ℝ => prodExp lam z * normSq z) volume := by
  have hexp : ∀ z : Fin m → ℝ, prodExp lam z * normSq z =
      ∑ j : Fin m, prodExp lam z * (z j) ^ 2 := by
    intro z
    unfold normSq dot
    simp_rw [sq, Finset.mul_sum]
  simp_rw [hexp]
  exact integrable_finsetSum Finset.univ fun j _ => integrable_prodExp_mul_coord_sq hlam j

private lemma integral_prodExp_mul_normSq {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∫ z : Fin m → ℝ, prodExp lam z * normSq z ∂volume =
      (∑ j : Fin m, (lam j)⁻¹) * ∫ z : Fin m → ℝ, prodExp lam z ∂volume := by
  have hexp : ∀ z : Fin m → ℝ, prodExp lam z * normSq z =
      ∑ j : Fin m, prodExp lam z * (z j) ^ 2 := by
    intro z
    unfold normSq dot
    simp_rw [sq, Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun j _ => integrable_prodExp_mul_coord_sq hlam j]
  simp_rw [integral_prodExp_mul_coord_sq hlam, Finset.sum_mul]

/-! ### Spectral Diagonalization of `precision` and `precision_density_moments` -/

private noncomputable def orthU {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (precision_isHermitian pol sigma y).eigenvectorUnitary

private noncomputable def eigLam {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Fin m → ℝ :=
  (precision_isHermitian pol sigma y).eigenvalues

private lemma eigLam_pos {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (i : Fin m) : 0 < eigLam pol sigma y i :=
  (precision_posDef pol sigma y).eigenvalues_pos i

private lemma orthU_mul_transpose {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : orthU pol sigma y * (orthU pol sigma y)ᵀ = 1 := by
  have hmem := (precision_isHermitian pol sigma y).eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff] at hmem
  simpa [orthU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem

private lemma transpose_mul_orthU {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (orthU pol sigma y)ᵀ * orthU pol sigma y = 1 := by
  have hmem := (precision_isHermitian pol sigma y).eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff'] at hmem
  simpa [orthU, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem

private lemma orthU_abs_det {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : |(orthU pol sigma y).det| = 1 := by
  have hdet : (orthU pol sigma y).det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det (orthU_mul_transpose pol sigma y)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  rcases sq_eq_one_iff.mp hdet with h | h <;> simp [h]

private lemma orthU_det_ne_zero {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (orthU pol sigma y).det ≠ 0 := by
  intro h0
  have habs := orthU_abs_det pol sigma y
  rw [h0, abs_zero] at habs
  norm_num at habs

private lemma precision_spectral_eq {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    precision pol sigma y =
      orthU pol sigma y * Matrix.diagonal (eigLam pol sigma y) * (orthU pol sigma y)ᵀ := by
  have hspec := (precision_isHermitian pol sigma y).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [orthU, eigLam, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

private lemma precision_det_eq_prod_eigLam {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (precision pol sigma y).det = ∏ i : Fin m, eigLam pol sigma y i := by
  simpa [eigLam] using (precision_isHermitian pol sigma y).det_eq_prod_eigenvalues

private lemma Sigma_spectral_eq {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    Sigma pol sigma y =
      orthU pol sigma y * Matrix.diagonal (fun i => (eigLam pol sigma y i)⁻¹) *
        (orthU pol sigma y)ᵀ := by
  unfold Sigma
  refine Matrix.inv_eq_right_inv ?_
  rw [precision_spectral_eq pol sigma y]
  have hdiag : Matrix.diagonal (eigLam pol sigma y) *
      Matrix.diagonal (fun i => (eigLam pol sigma y i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (eigLam_pos pol sigma y i).ne']
    · simp [hij]
  calc (orthU pol sigma y * Matrix.diagonal (eigLam pol sigma y) * (orthU pol sigma y)ᵀ) *
        (orthU pol sigma y * Matrix.diagonal (fun i => (eigLam pol sigma y i)⁻¹) *
          (orthU pol sigma y)ᵀ)
      = orthU pol sigma y * (Matrix.diagonal (eigLam pol sigma y) *
          (((orthU pol sigma y)ᵀ * orthU pol sigma y) *
            Matrix.diagonal (fun i => (eigLam pol sigma y i)⁻¹))) * (orthU pol sigma y)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = orthU pol sigma y * (Matrix.diagonal (eigLam pol sigma y) *
          Matrix.diagonal (fun i => (eigLam pol sigma y i)⁻¹)) * (orthU pol sigma y)ᵀ := by
        rw [transpose_mul_orthU, Matrix.one_mul]
    _ = orthU pol sigma y * (orthU pol sigma y)ᵀ := by
        rw [hdiag, Matrix.mul_one]
    _ = 1 := orthU_mul_transpose pol sigma y

private lemma Sigma_trace_eq {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : (Sigma pol sigma y).trace = ∑ i : Fin m, (eigLam pol sigma y i)⁻¹ := by
  rw [Sigma_spectral_eq pol sigma y, Matrix.trace_mul_cycle, transpose_mul_orthU,
    Matrix.one_mul, Matrix.trace_diagonal]

private lemma Sigma_quad_eq {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (h : Vec m) :
    dot h (Sigma pol sigma y *ᵥ h) =
      ∑ i : Fin m, (((orthU pol sigma y)ᵀ *ᵥ h) i) ^ 2 * (eigLam pol sigma y i)⁻¹ := by
  rw [Sigma_spectral_eq pol sigma y]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eigLam_ge_one {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (i : Fin m) : 1 ≤ eigLam pol sigma y i := by
  let U := orthU pol sigma y
  have hdiag : Matrix.diagonal (eigLam pol sigma y) = Uᵀ * precision pol sigma y * U := by
    rw [precision_spectral_eq pol sigma y]
    calc (Matrix.diagonal (eigLam pol sigma y))
        = (Uᵀ * U) * Matrix.diagonal (eigLam pol sigma y) * (Uᵀ * U) := by
          rw [transpose_mul_orthU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal (eigLam pol sigma y) * Uᵀ) * U := by
          simp only [Matrix.mul_assoc]
  have hdecomp : precision pol sigma y = 1 + (precision pol sigma y - 1) := by
    abel
  have hdiag2 : Matrix.diagonal (eigLam pol sigma y) =
      1 + Uᵀ * (precision pol sigma y - 1) * U := by
    rw [hdiag]
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, transpose_mul_orthU]
  have hentry := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hdiag2
  simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq] at hentry
  have hpsd := precision_sub_one_posSemidef pol sigma y
  have hcol : 0 ≤ (Uᵀ * (precision pol sigma y - 1) * U) i i := by
    have hmul_eq : (Uᵀ * (precision pol sigma y - 1) * U) i i =
        star (U.col i) ⬝ᵥ ((precision pol sigma y - 1) *ᵥ U.col i) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, star_trivial, dotProduct, Matrix.mulVec, Matrix.col_apply]
      rfl
    rw [hmul_eq]
    exact hpsd.dotProduct_mulVec_nonneg (U.col i)
  linarith

private lemma precision_quad_orth {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (z : Vec m) :
    dot (orthU pol sigma y *ᵥ z) (precision pol sigma y *ᵥ (orthU pol sigma y *ᵥ z)) =
      ∑ i : Fin m, eigLam pol sigma y i * (z i) ^ 2 := by
  rw [precision_spectral_eq pol sigma y]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (orthU pol sigma y * Matrix.diagonal (eigLam pol sigma y)),
    transpose_mul_orthU, Matrix.mul_one]
  rw [dot_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (Matrix.diagonal (eigLam pol sigma y)) (orthU pol sigma y)ᵀ (orthU pol sigma y),
    transpose_mul_orthU, Matrix.mul_one]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma normSq_orthU_mulVec {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (z : Vec m) :
    normSq (orthU pol sigma y *ᵥ z) = normSq z := by
  unfold normSq
  rw [dot_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, transpose_mul_orthU, Matrix.one_mulVec, ← dot_eq_dotProduct]

private lemma dot_orthU_mulVec {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (c z : Vec m) :
    dot c (orthU pol sigma y *ᵥ z) = dot ((orthU pol sigma y)ᵀ *ᵥ c) z := by
  rw [dot_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← dot_eq_dotProduct]

private noncomputable def orthMeasEquiv {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : Vec m ≃ᵐ Vec m where
  toFun := fun z => orthU pol sigma y *ᵥ z
  invFun := fun v => (orthU pol sigma y)ᵀ *ᵥ v
  left_inv z := by
    dsimp only
    rw [Matrix.mulVec_mulVec, transpose_mul_orthU, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, orthU_mul_transpose, Matrix.one_mulVec]
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)

private lemma measurePreserving_orthMeasEquiv {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    MeasurePreserving (orthMeasEquiv pol sigma y) (volume : Measure (Vec m)) volume := by
  refine ⟨(orthMeasEquiv pol sigma y).measurable, ?_⟩
  have hfun : (orthMeasEquiv pol sigma y : Vec m → Vec m) = Matrix.toLin' (orthU pol sigma y) := by
    ext z i
    rfl
  rw [hfun, Real.map_matrix_volume_pi_eq_smul_volume_pi (orthU_det_ne_zero pol sigma y)]
  rw [abs_inv, orthU_abs_det, inv_one, ENNReal.ofReal_one, one_smul]

private lemma integral_volume_orth_shift {m K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ)
    (g : Vec m → E) :
    ∫ w : Vec m, g w ∂volume =
      ∫ z : Vec m, g (postMean pol sigma y + orthU pol sigma y *ᵥ z) ∂volume := by
  have h1 : ∫ w : Vec m, g w ∂volume = ∫ v : Vec m, g (postMean pol sigma y + v) ∂volume :=
    (integral_add_left_eq_self g (postMean pol sigma y) (μ := volume)).symm
  have hmp := measurePreserving_orthMeasEquiv pol sigma y
  have h2 : ∫ v : Vec m, g (postMean pol sigma y + v) ∂volume =
      ∫ z : Vec m, g (postMean pol sigma y + orthU pol sigma y *ᵥ z) ∂volume := by
    rw [← hmp.integral_comp' (g := fun v => g (postMean pol sigma y + v))]
    rfl
  exact h1.trans h2

private lemma integrable_iff_orth_shift {m K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ)
    (g : Vec m → E) :
    Integrable g volume ↔
      Integrable (fun z : Vec m => g (postMean pol sigma y + orthU pol sigma y *ᵥ z)) volume := by
  have hmp_add : MeasurePreserving (MeasurableEquiv.addLeft (postMean pol sigma y))
      (volume : Measure (Vec m)) volume :=
    measurePreserving_add_left volume (postMean pol sigma y)
  have h1 : Integrable g volume ↔
      Integrable (fun v : Vec m => g (postMean pol sigma y + v)) volume :=
    (hmp_add.integrable_comp_emb
      (MeasurableEquiv.addLeft (postMean pol sigma y)).measurableEmbedding).symm
  have hmp := measurePreserving_orthMeasEquiv pol sigma y
  have h2 : Integrable (fun v : Vec m => g (postMean pol sigma y + v)) volume ↔
      Integrable (fun z : Vec m => g (postMean pol sigma y + orthU pol sigma y *ᵥ z)) volume :=
    (hmp.integrable_comp_emb (orthMeasEquiv pol sigma y).measurableEmbedding).symm
  exact h1.trans h2

private noncomputable def margConst {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((m + K : ℕ) : ℝ) / 2) * sigma ^ (-(K : ℝ)) *
    Real.exp (-quadRes pol sigma y / 2)

private lemma jointDensity_orth_shift {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) (z' : Vec m) :
    jointDensity pol sigma (postMean pol sigma y + orthU pol sigma y *ᵥ z') y =
      margConst pol sigma y * prodExp (eigLam pol sigma y) z' := by
  unfold jointDensity margConst prodExp
  have hsc := square_completion pol sigma y (postMean pol sigma y + orthU pol sigma y *ᵥ z')
  rw [add_sub_cancel_left] at hsc
  rw [hsc, precision_quad_orth]
  have hexp_sum : Real.exp (-(1 / 2 : ℝ) *
      ((∑ i : Fin m, eigLam pol sigma y i * (z' i) ^ 2) + quadRes pol sigma y)) =
      Real.exp (-quadRes pol sigma y / 2) *
        ∏ i : Fin m, Real.exp (-(eigLam pol sigma y i / 2) * (z' i) ^ 2) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum]
    have hterm : ∀ i : Fin m, -(1 / 2 : ℝ) * (eigLam pol sigma y i * (z' i) ^ 2) =
        -(eigLam pol sigma y i / 2) * (z' i) ^ 2 := fun i => by ring
    simp_rw [hterm]
    ring
  rw [hexp_sum]
  have hpow_pi : (2 * Real.pi) ^ (-((m + K : ℝ) / 2)) =
      (2 * Real.pi) ^ (-((m + K : ℕ) : ℝ) / 2) := by
    push_cast
    rw [neg_div]
  rw [hpow_pi]
  ring

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (f i) ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      rw [Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma margConst_mul_integral_prodExp {m K : ℕ} (pol : HistoryPolicy m K)
    {sigma : ℝ} (_hsigma : 0 < sigma) (y : Fin K → ℝ) :
    margConst pol sigma y * ∫ z : Vec m, prodExp (eigLam pol sigma y) z ∂volume =
      margDensity pol sigma y := by
  rw [integral_prodExp (eigLam_pos pol sigma y)]
  have hprod : ∏ i : Fin m, Real.sqrt (2 * Real.pi / eigLam pol sigma y i) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) * (precision pol sigma y).det ^ (-(1 / 2 : ℝ)) := by
    have hterm : ∀ i : Fin m,
        Real.sqrt (2 * Real.pi / eigLam pol sigma y i) =
          Real.sqrt (2 * Real.pi) / Real.sqrt (eigLam pol sigma y i) := fun i =>
      Real.sqrt_div (by positivity) _
    simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hnum : Real.sqrt (2 * Real.pi) ^ m = (2 * Real.pi) ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have hden : (∏ i : Fin m, Real.sqrt (eigLam pol sigma y i))⁻¹ =
        (precision pol sigma y).det ^ (-(1 / 2 : ℝ)) := by
      have hsq : ∀ i : Fin m, Real.sqrt (eigLam pol sigma y i) =
          (eigLam pol sigma y i) ^ (1 / 2 : ℝ) := fun i => Real.sqrt_eq_rpow _
      simp_rw [hsq]
      rw [finset_prod_rpow Finset.univ (eigLam pol sigma y) (1 / 2 : ℝ)
        (fun i _ => (eigLam_pos pol sigma y i).le)]
      rw [← precision_det_eq_prod_eigLam pol sigma y]
      rw [Real.rpow_neg (precision_det_pos pol sigma y).le]
    rw [div_eq_mul_inv, hnum, hden]
  rw [hprod]
  unfold margConst margDensity
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpi_comb : (2 * Real.pi) ^ (-((m + K : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2) =
      (2 * Real.pi) ^ (-(K : ℝ) / 2) := by
    rw [← Real.rpow_add h2pi]
    congr 1
    push_cast
    ring
  calc ((2 * Real.pi) ^ (-((m + K : ℕ) : ℝ) / 2) * sigma ^ (-(K : ℝ)) *
          Real.exp (-quadRes pol sigma y / 2)) *
        ((2 * Real.pi) ^ ((m : ℝ) / 2) * (precision pol sigma y).det ^ (-(1 / 2 : ℝ)))
      = ((2 * Real.pi) ^ (-((m + K : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ ((m : ℝ) / 2)) *
          sigma ^ (-(K : ℝ)) * (precision pol sigma y).det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-quadRes pol sigma y / 2) := by ring
    _ = (2 * Real.pi) ^ (-(K : ℝ) / 2) * sigma ^ (-(K : ℝ)) *
          (precision pol sigma y).det ^ (-(1 / 2 : ℝ)) * Real.exp (-quadRes pol sigma y / 2) := by
        rw [hpi_comb]

lemma integrable_jointDensity {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    Integrable (fun w : Vec m => jointDensity pol sigma w y) volume := by
  rw [integrable_iff_orth_shift pol sigma y]
  have heq : (fun z : Vec m => jointDensity pol sigma (postMean pol sigma y + orthU pol sigma y *ᵥ z) y) =
      fun z => margConst pol sigma y * prodExp (eigLam pol sigma y) z := by
    ext z
    exact jointDensity_orth_shift pol sigma y z
  rw [heq]
  exact (integrable_prodExp (eigLam_pos pol sigma y)).const_mul _

lemma integral_jointDensity {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) (y : Fin K → ℝ) :
    ∫ w : Vec m, jointDensity pol sigma w y ∂volume = margDensity pol sigma y := by
  rw [integral_volume_orth_shift pol sigma y]
  have heq : (fun z : Vec m => jointDensity pol sigma (postMean pol sigma y + orthU pol sigma y *ᵥ z) y) =
      fun z => margConst pol sigma y * prodExp (eigLam pol sigma y) z := by
    ext z
    exact jointDensity_orth_shift pol sigma y z
  rw [heq, integral_const_mul, margConst_mul_integral_prodExp pol hsigma y]

lemma integrable_jointDensity_smul_sub {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    Integrable (fun w : Vec m => jointDensity pol sigma w y • (w - postMean pol sigma y)) volume := by
  rw [integrable_iff_orth_shift pol sigma y]
  have heq : (fun z : Vec m =>
      jointDensity pol sigma (postMean pol sigma y + orthU pol sigma y *ᵥ z) y •
        ((postMean pol sigma y + orthU pol sigma y *ᵥ z) - postMean pol sigma y)) =
      fun z => ∑ j : Fin m,
        (margConst pol sigma y * (prodExp (eigLam pol sigma y) z * z j)) •
          (orthU pol sigma y).col j := by
    ext z i
    rw [add_sub_cancel_left, jointDensity_orth_shift pol sigma y z]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.col_apply,
      Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  refine integrable_finsetSum Finset.univ (f := fun j z =>
    (margConst pol sigma y * (prodExp (eigLam pol sigma y) z * z j)) •
      (orthU pol sigma y).col j) fun j _ => ?_
  exact ((integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _).smul_const
    ((orthU pol sigma y).col j)

lemma integral_jointDensity_smul_sub {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    ∫ w : Vec m, jointDensity pol sigma w y • (w - postMean pol sigma y) ∂volume = 0 := by
  rw [integral_volume_orth_shift pol sigma y]
  have heq : (fun z : Vec m =>
      jointDensity pol sigma (postMean pol sigma y + orthU pol sigma y *ᵥ z) y •
        ((postMean pol sigma y + orthU pol sigma y *ᵥ z) - postMean pol sigma y)) =
      fun z => ∑ j : Fin m,
        (margConst pol sigma y * (prodExp (eigLam pol sigma y) z * z j)) •
          (orthU pol sigma y).col j := by
    ext z i
    rw [add_sub_cancel_left, jointDensity_orth_shift pol sigma y z]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.col_apply,
      Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, integral_finsetSum Finset.univ (f := fun j z =>
    (margConst pol sigma y * (prodExp (eigLam pol sigma y) z * z j)) •
      (orthU pol sigma y).col j) fun j _ =>
    ((integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _).smul_const _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_smul_const, integral_const_mul,
    integral_prodExp_mul_coord (eigLam_pos pol sigma y) j, mul_zero, zero_smul]

lemma integrable_jointDensity_mul_normSq_sub {m K : ℕ} (pol : HistoryPolicy m K)
    (sigma : ℝ) (y : Fin K → ℝ) (d : Vec m) :
    Integrable (fun w : Vec m => jointDensity pol sigma w y * normSq (w - d)) volume := by
  rw [integrable_iff_orth_shift pol sigma y]
  let μ := postMean pol sigma y
  have heq : (fun z : Vec m =>
      jointDensity pol sigma (μ + orthU pol sigma y *ᵥ z) y * normSq ((μ + orthU pol sigma y *ᵥ z) - d)) =
      fun z =>
        margConst pol sigma y * (prodExp (eigLam pol sigma y) z * normSq z) +
        (∑ j : Fin m, (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
          (prodExp (eigLam pol sigma y) z * z j) +
        (margConst pol sigma y * normSq (d - μ)) * prodExp (eigLam pol sigma y) z) := by
    ext z
    rw [jointDensity_orth_shift pol sigma y z]
    have hdiff : (μ + orthU pol sigma y *ᵥ z) - d = (μ - d) + orthU pol sigma y *ᵥ z := by abel
    rw [hdiff, normSq_add, normSq_orthU_mulVec, dot_orthU_mulVec]
    have hnorm_sym : normSq (μ - d) = normSq (d - μ) := by
      unfold normSq dot
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [hnorm_sym]
    have hdot_sum : 2 * dot ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) z =
        ∑ j : Fin m, 2 * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j * z j := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [mul_add, mul_add, hdot_sum, Finset.mul_sum]
    have hterm : ∑ i : Fin m,
        margConst pol sigma y * prodExp (eigLam pol sigma y) z *
          (2 * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) i * z i) =
        ∑ j : Fin m, (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
          (prodExp (eigLam pol sigma y) z * z j) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hterm]
    ring
  rw [heq]
  refine Integrable.add ?_ (Integrable.add ?_ ?_)
  · exact (integrable_prodExp_mul_normSq (eigLam_pos pol sigma y)).const_mul _
  · refine integrable_finsetSum Finset.univ (f := fun j z =>
      (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
        (prodExp (eigLam pol sigma y) z * z j)) fun j _ => ?_
    exact (integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _
  · exact (integrable_prodExp (eigLam_pos pol sigma y)).const_mul _

lemma integral_jointDensity_mul_normSq_sub {m K : ℕ} (pol : HistoryPolicy m K)
    {sigma : ℝ} (hsigma : 0 < sigma) (y : Fin K → ℝ) (d : Vec m) :
    ∫ w : Vec m, jointDensity pol sigma w y * normSq (w - d) ∂volume =
      margDensity pol sigma y * ((Sigma pol sigma y).trace + normSq (d - postMean pol sigma y)) := by
  rw [integral_volume_orth_shift pol sigma y]
  let μ := postMean pol sigma y
  have heq : (fun z : Vec m =>
      jointDensity pol sigma (μ + orthU pol sigma y *ᵥ z) y * normSq ((μ + orthU pol sigma y *ᵥ z) - d)) =
      fun z =>
        margConst pol sigma y * (prodExp (eigLam pol sigma y) z * normSq z) +
        (∑ j : Fin m, (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
          (prodExp (eigLam pol sigma y) z * z j) +
        (margConst pol sigma y * normSq (d - μ)) * prodExp (eigLam pol sigma y) z) := by
    ext z
    rw [jointDensity_orth_shift pol sigma y z]
    have hdiff : (μ + orthU pol sigma y *ᵥ z) - d = (μ - d) + orthU pol sigma y *ᵥ z := by abel
    rw [hdiff, normSq_add, normSq_orthU_mulVec, dot_orthU_mulVec]
    have hnorm_sym : normSq (μ - d) = normSq (d - μ) := by
      unfold normSq dot
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [hnorm_sym]
    have hdot_sum : 2 * dot ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) z =
        ∑ j : Fin m, 2 * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j * z j := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [mul_add, mul_add, hdot_sum, Finset.mul_sum]
    have hterm : ∑ i : Fin m,
        margConst pol sigma y * prodExp (eigLam pol sigma y) z *
          (2 * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) i * z i) =
        ∑ j : Fin m, (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
          (prodExp (eigLam pol sigma y) z * z j) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hterm]
    ring
  let f1 : Vec m → ℝ := fun z => margConst pol sigma y * (prodExp (eigLam pol sigma y) z * normSq z)
  let f2 : Vec m → ℝ := fun z => ∑ j : Fin m,
    (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
      (prodExp (eigLam pol sigma y) z * z j)
  let f3 : Vec m → ℝ := fun z =>
    (margConst pol sigma y * normSq (d - μ)) * prodExp (eigLam pol sigma y) z
  have hi1 : Integrable f1 volume :=
    (integrable_prodExp_mul_normSq (eigLam_pos pol sigma y)).const_mul _
  have hi2 : Integrable f2 volume :=
    integrable_finsetSum Finset.univ (f := fun j z =>
      (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
        (prodExp (eigLam pol sigma y) z * z j)) fun j _ =>
      (integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _
  have hi3 : Integrable f3 volume :=
    (integrable_prodExp (eigLam_pos pol sigma y)).const_mul _
  rw [heq]
  have hsplit : ∫ z : Vec m, f1 z + (f2 z + f3 z) ∂volume =
      (∫ z : Vec m, f1 z ∂volume) + ((∫ z : Vec m, f2 z ∂volume) + ∫ z : Vec m, f3 z ∂volume) :=
    (integral_add hi1 (hi2.add hi3)).trans
      (congrArg ((∫ z : Vec m, f1 z ∂volume) + ·) (integral_add hi2 hi3))
  change ∫ z : Vec m, f1 z + (f2 z + f3 z) ∂volume = _
  rw [hsplit]
  have hint2 : ∫ z : Vec m, f2 z ∂volume = 0 := by
    dsimp only [f2]
    rw [integral_finsetSum Finset.univ (f := fun j z =>
      (2 * margConst pol sigma y * ((orthU pol sigma y)ᵀ *ᵥ (μ - d)) j) *
        (prodExp (eigLam pol sigma y) z * z j)) fun j _ =>
      (integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_prodExp_mul_coord (eigLam_pos pol sigma y) j, mul_zero]
  dsimp only [f1, f3]
  rw [hint2, zero_add, integral_const_mul, integral_const_mul,
    integral_prodExp_mul_normSq (eigLam_pos pol sigma y), ← Sigma_trace_eq pol sigma y]
  rw [← margConst_mul_integral_prodExp pol hsigma y]
  ring

lemma integrable_jointDensity_mul_scalar_sq {m K : ℕ} (pol : HistoryPolicy m K)
    (sigma : ℝ) (y : Fin K → ℝ) (h : Vec m) (s : ℝ) :
    Integrable (fun w : Vec m => jointDensity pol sigma w y * (dot h w - s) ^ 2) volume := by
  rw [integrable_iff_orth_shift pol sigma y]
  let μ := postMean pol sigma y
  let c := (orthU pol sigma y)ᵀ *ᵥ h
  have heq : (fun z : Vec m =>
      jointDensity pol sigma (μ + orthU pol sigma y *ᵥ z) y *
        (dot h (μ + orthU pol sigma y *ᵥ z) - s) ^ 2) =
      fun z =>
        margConst pol sigma y * (prodExp (eigLam pol sigma y) z * (dot c z) ^ 2) +
        (∑ j : Fin m, (2 * margConst pol sigma y * (dot h μ - s) * c j) *
          (prodExp (eigLam pol sigma y) z * z j) +
        (margConst pol sigma y * (s - dot h μ) ^ 2) * prodExp (eigLam pol sigma y) z) := by
    ext z
    rw [jointDensity_orth_shift pol sigma y z, dot_add_right, dot_orthU_mulVec]
    have hsq : (dot h μ + dot c z - s) ^ 2 =
        (dot c z) ^ 2 + 2 * (dot h μ - s) * dot c z + (s - dot h μ) ^ 2 := by ring
    rw [hsq]
    have hdot_sum : 2 * (dot h μ - s) * dot c z = ∑ j : Fin m, 2 * (dot h μ - s) * c j * z j := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [mul_add, mul_add, hdot_sum, Finset.mul_sum]
    have hterm : ∑ i : Fin m,
        margConst pol sigma y * prodExp (eigLam pol sigma y) z *
          (2 * (dot h μ - s) * c i * z i) =
        ∑ j : Fin m, (2 * margConst pol sigma y * (dot h μ - s) * c j) *
          (prodExp (eigLam pol sigma y) z * z j) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hterm]
    ring
  rw [heq]
  refine Integrable.add ?_ (Integrable.add ?_ ?_)
  · exact (integrable_prodExp_mul_dot_sq (eigLam_pos pol sigma y) c).const_mul _
  · refine integrable_finsetSum Finset.univ (f := fun j z =>
      (2 * margConst pol sigma y * (dot h μ - s) * c j) *
        (prodExp (eigLam pol sigma y) z * z j)) fun j _ => ?_
    exact (integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _
  · exact (integrable_prodExp (eigLam_pos pol sigma y)).const_mul _

lemma integral_jointDensity_mul_scalar_sq {m K : ℕ} (pol : HistoryPolicy m K)
    {sigma : ℝ} (hsigma : 0 < sigma) (y : Fin K → ℝ) (h : Vec m) (s : ℝ) :
    ∫ w : Vec m, jointDensity pol sigma w y * (dot h w - s) ^ 2 ∂volume =
      margDensity pol sigma y *
        (dot h (Sigma pol sigma y *ᵥ h) + (s - dot h (postMean pol sigma y)) ^ 2) := by
  rw [integral_volume_orth_shift pol sigma y]
  let μ := postMean pol sigma y
  let c := (orthU pol sigma y)ᵀ *ᵥ h
  have heq : (fun z : Vec m =>
      jointDensity pol sigma (μ + orthU pol sigma y *ᵥ z) y *
        (dot h (μ + orthU pol sigma y *ᵥ z) - s) ^ 2) =
      fun z =>
        margConst pol sigma y * (prodExp (eigLam pol sigma y) z * (dot c z) ^ 2) +
        (∑ j : Fin m, (2 * margConst pol sigma y * (dot h μ - s) * c j) *
          (prodExp (eigLam pol sigma y) z * z j) +
        (margConst pol sigma y * (s - dot h μ) ^ 2) * prodExp (eigLam pol sigma y) z) := by
    ext z
    rw [jointDensity_orth_shift pol sigma y z, dot_add_right, dot_orthU_mulVec]
    have hsq : (dot h μ + dot c z - s) ^ 2 =
        (dot c z) ^ 2 + 2 * (dot h μ - s) * dot c z + (s - dot h μ) ^ 2 := by ring
    rw [hsq]
    have hdot_sum : 2 * (dot h μ - s) * dot c z = ∑ j : Fin m, 2 * (dot h μ - s) * c j * z j := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [mul_add, mul_add, hdot_sum, Finset.mul_sum]
    have hterm : ∑ i : Fin m,
        margConst pol sigma y * prodExp (eigLam pol sigma y) z *
          (2 * (dot h μ - s) * c i * z i) =
        ∑ j : Fin m, (2 * margConst pol sigma y * (dot h μ - s) * c j) *
          (prodExp (eigLam pol sigma y) z * z j) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hterm]
    ring
  let f1 : Vec m → ℝ := fun z =>
    margConst pol sigma y * (prodExp (eigLam pol sigma y) z * (dot c z) ^ 2)
  let f2 : Vec m → ℝ := fun z => ∑ j : Fin m,
    (2 * margConst pol sigma y * (dot h μ - s) * c j) *
      (prodExp (eigLam pol sigma y) z * z j)
  let f3 : Vec m → ℝ := fun z =>
    (margConst pol sigma y * (s - dot h μ) ^ 2) * prodExp (eigLam pol sigma y) z
  have hi1 : Integrable f1 volume :=
    (integrable_prodExp_mul_dot_sq (eigLam_pos pol sigma y) c).const_mul _
  have hi2 : Integrable f2 volume :=
    integrable_finsetSum Finset.univ (f := fun j z =>
      (2 * margConst pol sigma y * (dot h μ - s) * c j) *
        (prodExp (eigLam pol sigma y) z * z j)) fun j _ =>
      (integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _
  have hi3 : Integrable f3 volume :=
    (integrable_prodExp (eigLam_pos pol sigma y)).const_mul _
  rw [heq]
  have hsplit : ∫ z : Vec m, f1 z + (f2 z + f3 z) ∂volume =
      (∫ z : Vec m, f1 z ∂volume) + ((∫ z : Vec m, f2 z ∂volume) + ∫ z : Vec m, f3 z ∂volume) :=
    (integral_add hi1 (hi2.add hi3)).trans
      (congrArg ((∫ z : Vec m, f1 z ∂volume) + ·) (integral_add hi2 hi3))
  change ∫ z : Vec m, f1 z + (f2 z + f3 z) ∂volume = _
  rw [hsplit]
  have hint2 : ∫ z : Vec m, f2 z ∂volume = 0 := by
    dsimp only [f2]
    rw [integral_finsetSum Finset.univ (f := fun j z =>
      (2 * margConst pol sigma y * (dot h μ - s) * c j) *
        (prodExp (eigLam pol sigma y) z * z j)) fun j _ =>
      (integrable_prodExp_mul_coord (eigLam_pos pol sigma y) j).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_prodExp_mul_coord (eigLam_pos pol sigma y) j, mul_zero]
  dsimp only [f1, f3]
  rw [hint2, zero_add, integral_const_mul, integral_const_mul,
    integral_prodExp_mul_dot_sq (eigLam_pos pol sigma y) c, ← Sigma_quad_eq pol sigma y h]
  rw [← margConst_mul_integral_prodExp pol hsigma y]
  ring

/-- **Root Theorem 2 (`precision_density_moments`)**: For every fixed path `y : Fin K → ℝ`,
establishes:
(i) pointwise completing-the-square with `quadRes ≥ 0`;
(ii) exact Gaussian normalization `∫ w, jointDensity pol sigma w y = margDensity pol sigma y`;
(iii) exact first moment `∫ w, jointDensity pol sigma w y • (w - postMean pol sigma y) = 0`;
(iv) exact second moments for both vector target `normSq (w - d)` and scalar query `(dot h w - s)^2`. -/
theorem precision_density_moments {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) (y : Fin K → ℝ) :
    (∀ w : Vec m,
      normSq w + (1 / sigma ^ 2) * ∑ t : Fin K, (y t - dot (pol.act t (histPrefix t y)) w) ^ 2 =
        dot (w - postMean pol sigma y) (precision pol sigma y *ᵥ (w - postMean pol sigma y)) +
          quadRes pol sigma y) ∧
    (0 ≤ quadRes pol sigma y) ∧
    (∫ w : Vec m, jointDensity pol sigma w y ∂volume = margDensity pol sigma y) ∧
    (∫ w : Vec m, jointDensity pol sigma w y • (w - postMean pol sigma y) ∂volume = 0) ∧
    (∀ d : Vec m,
      ∫ w : Vec m, jointDensity pol sigma w y * normSq (w - d) ∂volume =
        margDensity pol sigma y *
          ((Sigma pol sigma y).trace + normSq (d - postMean pol sigma y))) ∧
    (∀ (h : Vec m) (s : ℝ),
      ∫ w : Vec m, jointDensity pol sigma w y * (dot h w - s) ^ 2 ∂volume =
        margDensity pol sigma y *
          (dot h (Sigma pol sigma y *ᵥ h) + (s - dot h (postMean pol sigma y)) ^ 2)) :=
  ⟨square_completion pol sigma y,
   quadRes_nonneg pol sigma y,
   integral_jointDensity pol hsigma y,
   integral_jointDensity_smul_sub pol sigma y,
   integral_jointDensity_mul_normSq_sub pol hsigma y,
   integral_jointDensity_mul_scalar_sq pol hsigma y⟩

/-! ## Section 3: Adaptive Square-Risk Split (`adaptive_square_risk_split`) -/

lemma measurable_precision_entry {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (i j : Fin m) :
    Measurable (fun y : Fin K → ℝ => precision pol sigma y i j) := by
  unfold precision outer
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine measurable_const.add (measurable_const.mul ?_)
  refine Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_
  have hact : Measurable (fun y : Fin K → ℝ => pol.act t (histPrefix t y)) :=
    (pol.measurable_act t).comp (measurable_histPrefix t)
  exact ((measurable_pi_apply i).comp hact).mul ((measurable_pi_apply j).comp hact)

lemma measurable_precision_det {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Measurable (fun y : Fin K → ℝ => (precision pol sigma y).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  exact measurable_precision_entry pol sigma (σ i) i

lemma measurable_precision_adjugate_entry {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (i j : Fin m) :
    Measurable (fun y : Fin K → ℝ => (precision pol sigma y).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun r _ => ?_
  by_cases hr : σ r = j
  · simp only [Matrix.updateRow_apply, hr, ite_true]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, hr, ite_false]
    exact measurable_precision_entry pol sigma (σ r) r

lemma measurable_Sigma_entry {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (i j : Fin m) :
    Measurable (fun y : Fin K → ℝ => Sigma pol sigma y i j) := by
  unfold Sigma
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((measurable_precision_det pol sigma).inv).mul
    (measurable_precision_adjugate_entry pol sigma i j)

@[fun_prop]
lemma measurable_Sigma_trace {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Measurable (fun y : Fin K → ℝ => (Sigma pol sigma y).trace) := by
  unfold Matrix.trace Matrix.diag
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_Sigma_entry pol sigma i i

@[fun_prop]
lemma measurable_Sigma_quad {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (h : Vec m) :
    Measurable (fun y : Fin K → ℝ => dot h (Sigma pol sigma y *ᵥ h)) := by
  unfold dot
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ => measurable_const.mul ?_
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
  exact (measurable_Sigma_entry pol sigma i j).mul measurable_const

@[fun_prop]
lemma measurable_bVec {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Measurable (bVec pol sigma) := by
  rw [measurable_pi_iff]
  intro i
  unfold bVec
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine measurable_const.mul
    (Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_)
  have hact := (pol.measurable_act t).comp (measurable_histPrefix t)
  exact (measurable_pi_apply t).mul ((measurable_pi_apply i).comp hact)

@[fun_prop]
lemma measurable_postMean {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Measurable (postMean pol sigma) := by
  rw [measurable_pi_iff]
  intro i
  unfold postMean
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  exact (measurable_Sigma_entry pol sigma i j).mul
    ((measurable_pi_apply j).comp (measurable_bVec pol sigma))

lemma Sigma_trace_nonneg {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ) :
    0 ≤ (Sigma pol sigma y).trace := by
  rw [Sigma_trace_eq]
  exact Finset.sum_nonneg fun i _ => inv_nonneg.mpr (eigLam_pos pol sigma y i).le

lemma Sigma_trace_le {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ) :
    (Sigma pol sigma y).trace ≤ m := by
  rw [Sigma_trace_eq]
  calc ∑ i : Fin m, (eigLam pol sigma y i)⁻¹
      ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => inv_le_one_of_one_le₀ (eigLam_ge_one pol sigma y i)
    _ = m := by simp

lemma Sigma_quad_nonneg {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ)
    (h : Vec m) : 0 ≤ dot h (Sigma pol sigma y *ᵥ h) := by
  rw [Sigma_quad_eq]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (eigLam_pos pol sigma y i).le)

lemma Sigma_quad_le {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (y : Fin K → ℝ)
    (h : Vec m) : dot h (Sigma pol sigma y *ᵥ h) ≤ normSq h := by
  rw [Sigma_quad_eq]
  have hle : ∑ i : Fin m, (((orthU pol sigma y)ᵀ *ᵥ h) i) ^ 2 * (eigLam pol sigma y i)⁻¹ ≤
      ∑ i : Fin m, (((orthU pol sigma y)ᵀ *ᵥ h) i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ (eigLam_ge_one pol sigma y i))
  refine hle.trans_eq ?_
  have hnorm : ∑ i : Fin m, (((orthU pol sigma y)ᵀ *ᵥ h) i) ^ 2 =
      normSq ((orthU pol sigma y)ᵀ *ᵥ h) := by
    unfold normSq dot
    simp_rw [sq]
  rw [hnorm]
  unfold normSq
  rw [dot_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, orthU_mul_transpose,
    Matrix.one_mulVec, ← dot_eq_dotProduct]

private lemma measurable_jointDensity_left {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ)
    (y : Fin K → ℝ) :
    Measurable (fun w : Vec m => jointDensity pol sigma w y) :=
  (measurable_jointDensity pol sigma).of_uncurry_right

private lemma lintegral_risk_split_inner {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) {err : Vec m → (Fin K → ℝ) → ℝ}
    (herr_nn : ∀ w y, 0 ≤ err w y)
    {varTerm biasTerm : (Fin K → ℝ) → ℝ}
    (hmom_int : ∀ y, Integrable (fun w => jointDensity pol sigma w y * err w y) volume)
    (hmom_eq : ∀ y, ∫ w : Vec m, jointDensity pol sigma w y * err w y ∂volume =
      margDensity pol sigma y * (varTerm y + biasTerm y))
    (y : Fin K → ℝ) :
    ∫⁻ w : Vec m, ENNReal.ofReal (jointDensity pol sigma w y) * ENNReal.ofReal (err w y) ∂volume =
      ∫⁻ w : Vec m, ENNReal.ofReal (jointDensity pol sigma w y) *
        ENNReal.ofReal (varTerm y + biasTerm y) ∂volume := by
  have h1 : (fun w : Vec m =>
      ENNReal.ofReal (jointDensity pol sigma w y) * ENNReal.ofReal (err w y)) =
      fun w => ENNReal.ofReal (jointDensity pol sigma w y * err w y) := by
    ext w
    exact (ENNReal.ofReal_mul (jointDensity_nonneg pol sigma hsigma w y)).symm
  rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hmom_int y)
    (ae_of_all _ fun w => mul_nonneg (jointDensity_nonneg pol sigma hsigma w y) (herr_nn w y))]
  rw [hmom_eq y, ENNReal.ofReal_mul (margDensity_nonneg pol hsigma y)]
  rw [← integral_jointDensity pol hsigma y]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_jointDensity pol sigma y)
    (ae_of_all _ fun w => jointDensity_nonneg pol sigma hsigma w y)]
  have hm_jd : Measurable (fun w : Vec m => ENNReal.ofReal (jointDensity pol sigma w y)) :=
    ENNReal.measurable_ofReal.comp (measurable_jointDensity_left pol sigma y)
  rw [← lintegral_mul_const _ hm_jd]

private lemma lintegral_risk_split_aux {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) {err : Vec m → (Fin K → ℝ) → ℝ}
    (herr_meas : Measurable (Function.uncurry err))
    (herr_nn : ∀ w y, 0 ≤ err w y)
    {varTerm biasTerm : (Fin K → ℝ) → ℝ}
    (hvar_meas : Measurable varTerm) (hvar_nn : ∀ y, 0 ≤ varTerm y)
    (hbias_meas : Measurable biasTerm) (hbias_nn : ∀ y, 0 ≤ biasTerm y)
    (hmom_int : ∀ y, Integrable (fun w => jointDensity pol sigma w y * err w y) volume)
    (hmom_eq : ∀ y, ∫ w : Vec m, jointDensity pol sigma w y * err w y ∂volume =
      margDensity pol sigma y * (varTerm y + biasTerm y)) :
    ∫⁻ p : Vec m × (Fin K → ℝ), ENNReal.ofReal (err p.1 (runRecord pol sigma p.1 p.2))
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      (∫⁻ p : Vec m × (Fin K → ℝ), ENNReal.ofReal (varTerm (runRecord pol sigma p.1 p.2))
          ∂((stdGaussProd m).prod (stdGaussProd K))) +
        ∫⁻ p : Vec m × (Fin K → ℝ), ENNReal.ofReal (biasTerm (runRecord pol sigma p.1 p.2))
          ∂((stdGaussProd m).prod (stdGaussProd K)) := by
  let F : Vec m → (Fin K → ℝ) → ℝ≥0∞ := fun w y => ENNReal.ofReal (err w y)
  have hF_meas : Measurable (Function.uncurry F) := ENNReal.measurable_ofReal.comp herr_meas
  rw [triangular_integral pol hsigma hF_meas]
  have hmeas_lhs : Measurable (fun p : Vec m × (Fin K → ℝ) =>
      ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * F p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_jointDensity pol sigma)).mul hF_meas
  rw [lintegral_prod_symm _ hmeas_lhs.aemeasurable]
  dsimp only [F]
  simp_rw [lintegral_risk_split_inner pol hsigma herr_nn hmom_int hmom_eq]
  let G : Vec m → (Fin K → ℝ) → ℝ≥0∞ := fun _ y => ENNReal.ofReal (varTerm y + biasTerm y)
  have hG_meas : Measurable (Function.uncurry G) :=
    ENNReal.measurable_ofReal.comp ((hvar_meas.add hbias_meas).comp measurable_snd)
  have hmeas_mid : Measurable (fun p : Vec m × (Fin K → ℝ) =>
      ENNReal.ofReal (jointDensity pol sigma p.1 p.2) * G p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp (measurable_jointDensity pol sigma)).mul hG_meas
  rw [← lintegral_prod_symm _ hmeas_mid.aemeasurable]
  rw [← triangular_integral pol hsigma hG_meas]
  have hsplit_pt : (fun p : Vec m × (Fin K → ℝ) => G p.1 (runRecord pol sigma p.1 p.2)) =
      (fun p => ENNReal.ofReal (varTerm (runRecord pol sigma p.1 p.2))) +
        (fun p => ENNReal.ofReal (biasTerm (runRecord pol sigma p.1 p.2))) := by
    ext p
    simp only [G, Pi.add_apply]
    exact ENNReal.ofReal_add (hvar_nn _) (hbias_nn _)
  rw [hsplit_pt]
  have hm_var : Measurable (fun p : Vec m × (Fin K → ℝ) =>
      ENNReal.ofReal (varTerm (runRecord pol sigma p.1 p.2))) :=
    ENNReal.measurable_ofReal.comp (hvar_meas.comp (measurable_runRecord pol sigma))
  exact lintegral_add_left hm_var _

private lemma real_split_of_lintegral_split {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {risk varTerm biasTerm : α → ℝ}
    (hrisk_nn : ∀ x, 0 ≤ risk x)
    (_hvar_meas : Measurable varTerm) (hvar_nn : ∀ x, 0 ≤ varTerm x) (hvar_int : Integrable varTerm μ)
    (hbias_meas : Measurable biasTerm) (hbias_nn : ∀ x, 0 ≤ biasTerm x)
    (hl : ∫⁻ x, ENNReal.ofReal (risk x) ∂μ =
      (∫⁻ x, ENNReal.ofReal (varTerm x) ∂μ) + ∫⁻ x, ENNReal.ofReal (biasTerm x) ∂μ)
    (hrisk_int : Integrable risk μ) :
    Integrable biasTerm μ ∧ ∫ x, risk x ∂μ = (∫ x, varTerm x ∂μ) + ∫ x, biasTerm x ∂μ := by
  have hrisk_lt : ∫⁻ x, ENNReal.ofReal (risk x) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hrisk_int (ae_of_all _ hrisk_nn)]
    exact ENNReal.ofReal_lt_top
  have hbias_lt : ∫⁻ x, ENNReal.ofReal (biasTerm x) ∂μ < ⊤ := by
    have hle : ∫⁻ x, ENNReal.ofReal (biasTerm x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (risk x) ∂μ := by
      rw [hl]
      exact le_add_self
    exact lt_of_le_of_lt hle hrisk_lt
  have hbias_int : Integrable biasTerm μ := by
    refine ⟨hbias_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hbias_nn _)] using hbias_lt
  refine ⟨hbias_int, ?_⟩
  have hvar_lt : ∫⁻ x, ENNReal.ofReal (varTerm x) ∂μ ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hvar_int (ae_of_all _ hvar_nn)]
    exact ENNReal.ofReal_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hrisk_nn) hrisk_int.aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hvar_nn) hvar_int.aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hbias_nn) hbias_int.aestronglyMeasurable]
  rw [hl, ENNReal.toReal_add hvar_lt hbias_lt.ne]

lemma integrable_Sigma_trace_comp {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) :
    Integrable (fun p : Vec m × (Fin K → ℝ) =>
      (Sigma pol sigma (runRecord pol sigma p.1 p.2)).trace)
      ((stdGaussProd m).prod (stdGaussProd K)) := by
  refine (integrable_const (m : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((measurable_Sigma_trace pol sigma).comp (measurable_runRecord pol sigma)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Sigma_trace_nonneg pol sigma _)]
    exact Sigma_trace_le pol sigma _

lemma integrable_Sigma_quad_comp {m K : ℕ} (pol : HistoryPolicy m K) (sigma : ℝ) (h : Vec m) :
    Integrable (fun p : Vec m × (Fin K → ℝ) =>
      dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h))
      ((stdGaussProd m).prod (stdGaussProd K)) := by
  refine (integrable_const (normSq h)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact ((measurable_Sigma_quad pol sigma h).comp (measurable_runRecord pol sigma)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Sigma_quad_nonneg pol sigma _ h)]
    exact Sigma_quad_le pol sigma _ h

private lemma vec_square_risk_split_enn {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) {D : (Fin K → ℝ) → Vec m} (hD : Measurable D) :
    ∫⁻ p : Vec m × (Fin K → ℝ),
        ENNReal.ofReal (normSq (p.1 - D (runRecord pol sigma p.1 p.2)))
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      (∫⁻ p : Vec m × (Fin K → ℝ),
          ENNReal.ofReal ((Sigma pol sigma (runRecord pol sigma p.1 p.2)).trace)
          ∂((stdGaussProd m).prod (stdGaussProd K))) +
        ∫⁻ p : Vec m × (Fin K → ℝ),
          ENNReal.ofReal (normSq (D (runRecord pol sigma p.1 p.2) -
            postMean pol sigma (runRecord pol sigma p.1 p.2)))
          ∂((stdGaussProd m).prod (stdGaussProd K)) :=
  lintegral_risk_split_aux pol hsigma
    (err := fun w y => normSq (w - D y))
    (measurable_normSq (measurable_fst.sub (hD.comp measurable_snd)))
    (fun _ _ => normSq_nonneg _)
    (varTerm := fun y => (Sigma pol sigma y).trace)
    (measurable_Sigma_trace pol sigma)
    (Sigma_trace_nonneg pol sigma)
    (biasTerm := fun y => normSq (D y - postMean pol sigma y))
    (measurable_normSq (hD.sub (measurable_postMean pol sigma)))
    (fun _ => normSq_nonneg _)
    (fun y => integrable_jointDensity_mul_normSq_sub pol sigma y (D y))
    (fun y => integral_jointDensity_mul_normSq_sub pol hsigma y (D y))

private lemma vec_square_risk_split_real {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) {D : (Fin K → ℝ) → Vec m} (hD : Measurable D)
    (hrisk_int : Integrable (fun p : Vec m × (Fin K → ℝ) =>
      normSq (p.1 - D (runRecord pol sigma p.1 p.2)))
      ((stdGaussProd m).prod (stdGaussProd K))) :
    Integrable (fun p : Vec m × (Fin K → ℝ) =>
      normSq (D (runRecord pol sigma p.1 p.2) -
        postMean pol sigma (runRecord pol sigma p.1 p.2)))
      ((stdGaussProd m).prod (stdGaussProd K)) ∧
    ∫ p : Vec m × (Fin K → ℝ),
        normSq (p.1 - D (runRecord pol sigma p.1 p.2))
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      (∫ p : Vec m × (Fin K → ℝ),
          (Sigma pol sigma (runRecord pol sigma p.1 p.2)).trace
          ∂((stdGaussProd m).prod (stdGaussProd K))) +
        ∫ p : Vec m × (Fin K → ℝ),
          normSq (D (runRecord pol sigma p.1 p.2) -
            postMean pol sigma (runRecord pol sigma p.1 p.2))
          ∂((stdGaussProd m).prod (stdGaussProd K)) :=
  real_split_of_lintegral_split ((stdGaussProd m).prod (stdGaussProd K))
    (fun _ => normSq_nonneg _)
    ((measurable_Sigma_trace pol sigma).comp (measurable_runRecord pol sigma))
    (fun _ => Sigma_trace_nonneg pol sigma _)
    (integrable_Sigma_trace_comp pol sigma)
    ((measurable_normSq (hD.sub (measurable_postMean pol sigma))).comp
      (measurable_runRecord pol sigma))
    (fun _ => normSq_nonneg _)
    (vec_square_risk_split_enn pol hsigma hD) hrisk_int

private lemma scalar_square_risk_split_enn {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) (h : Vec m) {D_sc : (Fin K → ℝ) → ℝ} (hD : Measurable D_sc) :
    ∫⁻ p : Vec m × (Fin K → ℝ),
        ENNReal.ofReal ((dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2)
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      (∫⁻ p : Vec m × (Fin K → ℝ),
          ENNReal.ofReal (dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h))
          ∂((stdGaussProd m).prod (stdGaussProd K))) +
        ∫⁻ p : Vec m × (Fin K → ℝ),
          ENNReal.ofReal ((D_sc (runRecord pol sigma p.1 p.2) -
            dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
          ∂((stdGaussProd m).prod (stdGaussProd K)) :=
  lintegral_risk_split_aux pol hsigma
    (err := fun w y => (dot h w - D_sc y) ^ 2)
    (((measurable_dot measurable_const measurable_fst).sub
      (hD.comp measurable_snd)).pow_const 2)
    (fun _ _ => sq_nonneg _)
    (varTerm := fun y => dot h (Sigma pol sigma y *ᵥ h))
    (measurable_Sigma_quad pol sigma h)
    (fun y => Sigma_quad_nonneg pol sigma y h)
    (biasTerm := fun y => (D_sc y - dot h (postMean pol sigma y)) ^ 2)
    ((hD.sub (measurable_dot measurable_const (measurable_postMean pol sigma))).pow_const 2)
    (fun _ => sq_nonneg _)
    (fun y => integrable_jointDensity_mul_scalar_sq pol sigma y h (D_sc y))
    (fun y => integral_jointDensity_mul_scalar_sq pol hsigma y h (D_sc y))

private lemma scalar_square_risk_split_real {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) (h : Vec m) {D_sc : (Fin K → ℝ) → ℝ} (hD : Measurable D_sc)
    (hrisk_int : Integrable (fun p : Vec m × (Fin K → ℝ) =>
      (dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2)
      ((stdGaussProd m).prod (stdGaussProd K))) :
    Integrable (fun p : Vec m × (Fin K → ℝ) =>
      (D_sc (runRecord pol sigma p.1 p.2) -
        dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
      ((stdGaussProd m).prod (stdGaussProd K)) ∧
    (∫ p : Vec m × (Fin K → ℝ),
        (dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      (∫ p : Vec m × (Fin K → ℝ),
          dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h)
          ∂((stdGaussProd m).prod (stdGaussProd K))) +
        ∫ p : Vec m × (Fin K → ℝ),
          (D_sc (runRecord pol sigma p.1 p.2) -
            dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2
          ∂((stdGaussProd m).prod (stdGaussProd K))) ∧
    (∫ p : Vec m × (Fin K → ℝ),
        dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h)
        ∂((stdGaussProd m).prod (stdGaussProd K)) ≤
      ∫ p : Vec m × (Fin K → ℝ),
        (dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2
        ∂((stdGaussProd m).prod (stdGaussProd K))) := by
  obtain ⟨hbias_int, heq⟩ := real_split_of_lintegral_split
    ((stdGaussProd m).prod (stdGaussProd K))
    (fun _ => sq_nonneg _)
    ((measurable_Sigma_quad pol sigma h).comp (measurable_runRecord pol sigma))
    (fun _ => Sigma_quad_nonneg pol sigma _ h)
    (integrable_Sigma_quad_comp pol sigma h)
    (((hD.sub (measurable_dot measurable_const (measurable_postMean pol sigma))).pow_const 2).comp
      (measurable_runRecord pol sigma))
    (fun _ => sq_nonneg _)
    (scalar_square_risk_split_enn pol hsigma h hD) hrisk_int
  dsimp only [Function.comp_def, Pi.sub_apply] at hbias_int heq
  have hbias_nn : 0 ≤ ∫ p : Vec m × (Fin K → ℝ),
      (D_sc (runRecord pol sigma p.1 p.2) -
        dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2
      ∂((stdGaussProd m).prod (stdGaussProd K)) :=
    integral_nonneg fun _ => sq_nonneg _
  exact ⟨hbias_int, heq, by linarith⟩

private lemma scalar_square_risk_opt {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) (h : Vec m) :
    Integrable (fun p : Vec m × (Fin K → ℝ) =>
      (dot h p.1 - dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
      ((stdGaussProd m).prod (stdGaussProd K)) ∧
    ∫ p : Vec m × (Fin K → ℝ),
        (dot h p.1 - dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2
        ∂((stdGaussProd m).prod (stdGaussProd K)) =
      ∫ p : Vec m × (Fin K → ℝ),
        dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h)
        ∂((stdGaussProd m).prod (stdGaussProd K)) := by
  let D_opt : (Fin K → ℝ) → ℝ := fun y => dot h (postMean pol sigma y)
  have hD_opt : Measurable D_opt :=
    measurable_dot measurable_const (measurable_postMean pol sigma)
  have henn := scalar_square_risk_split_enn pol hsigma h hD_opt
  have hzero : ∫⁻ p : Vec m × (Fin K → ℝ),
      ENNReal.ofReal ((D_opt (runRecord pol sigma p.1 p.2) -
        dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
      ∂((stdGaussProd m).prod (stdGaussProd K)) = 0 := by
    simp [D_opt]
  rw [hzero, add_zero] at henn
  have hquad_int := integrable_Sigma_quad_comp pol sigma h
  have hquad_lt : ∫⁻ p : Vec m × (Fin K → ℝ),
      ENNReal.ofReal (dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h))
      ∂((stdGaussProd m).prod (stdGaussProd K)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hquad_int
      (ae_of_all _ fun p => Sigma_quad_nonneg pol sigma _ h)]
    exact ENNReal.ofReal_lt_top
  have hopt_meas : Measurable (fun p : Vec m × (Fin K → ℝ) =>
      (dot h p.1 - D_opt (runRecord pol sigma p.1 p.2)) ^ 2) :=
    ((measurable_dot measurable_const measurable_fst).sub
      (hD_opt.comp (measurable_runRecord pol sigma))).pow_const 2
  have hopt_int : Integrable (fun p : Vec m × (Fin K → ℝ) =>
      (dot h p.1 - D_opt (runRecord pol sigma p.1 p.2)) ^ 2)
      ((stdGaussProd m).prod (stdGaussProd K)) := by
    refine ⟨hopt_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hne : ∀ p : Vec m × (Fin K → ℝ),
        ‖(dot h p.1 - D_opt (runRecord pol sigma p.1 p.2)) ^ 2‖ₑ =
          ENNReal.ofReal ((dot h p.1 - D_opt (runRecord pol sigma p.1 p.2)) ^ 2) := fun p => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [hne]
    rw [henn]
    exact hquad_lt
  obtain ⟨_, heq, _⟩ := scalar_square_risk_split_real pol hsigma h hD_opt hopt_int
  have hzero_real : ∫ p : Vec m × (Fin K → ℝ),
      (D_opt (runRecord pol sigma p.1 p.2) -
        dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2
      ∂((stdGaussProd m).prod (stdGaussProd K)) = 0 := by
    simp [D_opt]
  rw [hzero_real, add_zero] at heq
  exact ⟨hopt_int, heq⟩

/-- **Root Theorem 3 (`adaptive_square_risk_split`)**:
1. Unconditional ENNReal `lintegral` square-risk splits for both vector decoder `D` and scalar
   decoder `D_sc`;
2. `Integrable` real-valued square-risk splits for both `D` and `D_sc`;
3. Exact scalar Bayes lower bound and attainment at `D_sc y = dot h (postMean pol sigma y)`;
4. Pathwise `(precision pol sigma y - 1).PosSemidef`, trace `≤ K / sigma^2`, and rank `≤ min K m`. -/
theorem adaptive_square_risk_split {m K : ℕ} (pol : HistoryPolicy m K) {sigma : ℝ}
    (hsigma : 0 < sigma) :
    (∀ {D : (Fin K → ℝ) → Vec m}, Measurable D →
      ∫⁻ p : Vec m × (Fin K → ℝ),
          ENNReal.ofReal (normSq (p.1 - D (runRecord pol sigma p.1 p.2)))
          ∂((stdGaussProd m).prod (stdGaussProd K)) =
        (∫⁻ p : Vec m × (Fin K → ℝ),
            ENNReal.ofReal ((Sigma pol sigma (runRecord pol sigma p.1 p.2)).trace)
            ∂((stdGaussProd m).prod (stdGaussProd K))) +
          ∫⁻ p : Vec m × (Fin K → ℝ),
            ENNReal.ofReal (normSq (D (runRecord pol sigma p.1 p.2) -
              postMean pol sigma (runRecord pol sigma p.1 p.2)))
            ∂((stdGaussProd m).prod (stdGaussProd K))) ∧
    (∀ {D : (Fin K → ℝ) → Vec m}, Measurable D →
      Integrable (fun p : Vec m × (Fin K → ℝ) =>
        normSq (p.1 - D (runRecord pol sigma p.1 p.2)))
        ((stdGaussProd m).prod (stdGaussProd K)) →
      Integrable (fun p : Vec m × (Fin K → ℝ) =>
        normSq (D (runRecord pol sigma p.1 p.2) -
          postMean pol sigma (runRecord pol sigma p.1 p.2)))
        ((stdGaussProd m).prod (stdGaussProd K)) ∧
      ∫ p : Vec m × (Fin K → ℝ),
          normSq (p.1 - D (runRecord pol sigma p.1 p.2))
          ∂((stdGaussProd m).prod (stdGaussProd K)) =
        (∫ p : Vec m × (Fin K → ℝ),
            (Sigma pol sigma (runRecord pol sigma p.1 p.2)).trace
            ∂((stdGaussProd m).prod (stdGaussProd K))) +
          ∫ p : Vec m × (Fin K → ℝ),
            normSq (D (runRecord pol sigma p.1 p.2) -
              postMean pol sigma (runRecord pol sigma p.1 p.2))
            ∂((stdGaussProd m).prod (stdGaussProd K))) ∧
    (∀ (h : Vec m) {D_sc : (Fin K → ℝ) → ℝ}, Measurable D_sc →
      ∫⁻ p : Vec m × (Fin K → ℝ),
          ENNReal.ofReal ((dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2)
          ∂((stdGaussProd m).prod (stdGaussProd K)) =
        (∫⁻ p : Vec m × (Fin K → ℝ),
            ENNReal.ofReal (dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h))
            ∂((stdGaussProd m).prod (stdGaussProd K))) +
          ∫⁻ p : Vec m × (Fin K → ℝ),
            ENNReal.ofReal ((D_sc (runRecord pol sigma p.1 p.2) -
              dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
            ∂((stdGaussProd m).prod (stdGaussProd K))) ∧
    (∀ (h : Vec m) {D_sc : (Fin K → ℝ) → ℝ}, Measurable D_sc →
      Integrable (fun p : Vec m × (Fin K → ℝ) =>
        (dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2)
        ((stdGaussProd m).prod (stdGaussProd K)) →
      Integrable (fun p : Vec m × (Fin K → ℝ) =>
        (D_sc (runRecord pol sigma p.1 p.2) -
          dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
        ((stdGaussProd m).prod (stdGaussProd K)) ∧
      (∫ p : Vec m × (Fin K → ℝ),
          (dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2
          ∂((stdGaussProd m).prod (stdGaussProd K)) =
        (∫ p : Vec m × (Fin K → ℝ),
            dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h)
            ∂((stdGaussProd m).prod (stdGaussProd K))) +
          ∫ p : Vec m × (Fin K → ℝ),
            (D_sc (runRecord pol sigma p.1 p.2) -
              dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2
            ∂((stdGaussProd m).prod (stdGaussProd K))) ∧
      (∫ p : Vec m × (Fin K → ℝ),
          dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h)
          ∂((stdGaussProd m).prod (stdGaussProd K)) ≤
        ∫ p : Vec m × (Fin K → ℝ),
          (dot h p.1 - D_sc (runRecord pol sigma p.1 p.2)) ^ 2
          ∂((stdGaussProd m).prod (stdGaussProd K)))) ∧
    (∀ h : Vec m,
      Integrable (fun p : Vec m × (Fin K → ℝ) =>
        (dot h p.1 - dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2)
        ((stdGaussProd m).prod (stdGaussProd K)) ∧
      ∫ p : Vec m × (Fin K → ℝ),
          (dot h p.1 - dot h (postMean pol sigma (runRecord pol sigma p.1 p.2))) ^ 2
          ∂((stdGaussProd m).prod (stdGaussProd K)) =
        ∫ p : Vec m × (Fin K → ℝ),
          dot h (Sigma pol sigma (runRecord pol sigma p.1 p.2) *ᵥ h)
          ∂((stdGaussProd m).prod (stdGaussProd K))) ∧
    (∀ y : Fin K → ℝ,
      (precision pol sigma y - 1).PosSemidef ∧
      (precision pol sigma y - 1).trace ≤ (K : ℝ) / sigma ^ 2 ∧
      (precision pol sigma y - 1).rank ≤ min K m) :=
  ⟨fun hD => vec_square_risk_split_enn pol hsigma hD,
   fun hD hrisk_int => vec_square_risk_split_real pol hsigma hD hrisk_int,
   fun h _ hD => scalar_square_risk_split_enn pol hsigma h hD,
   fun h _ hD hrisk_int => scalar_square_risk_split_real pol hsigma h hD hrisk_int,
   fun h => scalar_square_risk_opt pol hsigma h,
   fun y =>
     ⟨precision_sub_one_posSemidef pol sigma y,
      precision_sub_one_trace_le pol sigma y,
      precision_sub_one_rank_le pol sigma y⟩⟩

/-! ## Section 4: External Context Query Risk & Blind-Policy Trace Reduction (`external_average_query_risk`) -/

private lemma measurable_runRecordPrefix_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) :
    ∀ (n : ℕ) (hn : n ≤ K),
      Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
        runRecordPrefix (pol q.1) sigma q.2.1 q.2.2 n hn)
  | 0, _ => measurable_const
  | n + 1, hn => by
      have hprev := measurable_runRecordPrefix_param pol hpol sigma n (Nat.le_of_succ_le hn)
      have hlast : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
          dot ((pol q.1).act ⟨n, hn⟩
            (runRecordPrefix (pol q.1) sigma q.2.1 q.2.2 n (Nat.le_of_succ_le hn))) q.2.1 +
            sigma * q.2.2 ⟨n, hn⟩) := by
        refine Measurable.add ?_
          (measurable_const.mul ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)))
        exact measurable_dot
          ((hpol ⟨n, hn⟩).comp (measurable_fst.prodMk hprev))
          (measurable_fst.comp measurable_snd)
      rw [measurable_pi_iff]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [runRecordPrefix] using hlast
      · intro j
        have hj : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
            runRecordPrefix (pol q.1) sigma q.2.1 q.2.2 n (Nat.le_of_succ_le hn) j) :=
          (measurable_pi_apply j).comp hprev
        simpa [runRecordPrefix] using hj

private lemma measurable_runRecord_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      runRecord (pol q.1) sigma q.2.1 q.2.2) :=
  measurable_runRecordPrefix_param pol hpol sigma K le_rfl

private lemma measurable_precision_entry_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) (i j : Fin m) :
    Measurable (fun p : E × (Fin K → ℝ) => precision (pol p.1) sigma p.2 i j) := by
  unfold precision outer
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine measurable_const.add (measurable_const.mul ?_)
  refine Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_
  have hact : Measurable (fun p : E × (Fin K → ℝ) => (pol p.1).act t (histPrefix t p.2)) :=
    (hpol t).comp (measurable_fst.prodMk ((measurable_histPrefix t).comp measurable_snd))
  exact ((measurable_pi_apply i).comp hact).mul ((measurable_pi_apply j).comp hact)

private lemma measurable_precision_det_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) :
    Measurable (fun p : E × (Fin K → ℝ) => (precision (pol p.1) sigma p.2).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => Measurable.const_smul ?_ _
  exact Finset.measurable_prod Finset.univ fun i _ =>
    measurable_precision_entry_param pol hpol sigma (σ i) i

private lemma measurable_precision_adjugate_entry_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) (i j : Fin m) :
    Measurable (fun p : E × (Fin K → ℝ) => (precision (pol p.1) sigma p.2).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun r _ => ?_
  by_cases hr : σ r = j
  · simp only [Matrix.updateRow_apply, hr, ite_true]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, hr, ite_false]
    exact measurable_precision_entry_param pol hpol sigma (σ r) r

private lemma measurable_Sigma_entry_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) (i j : Fin m) :
    Measurable (fun p : E × (Fin K → ℝ) => Sigma (pol p.1) sigma p.2 i j) := by
  unfold Sigma
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((measurable_precision_det_param pol hpol sigma).inv).mul
    (measurable_precision_adjugate_entry_param pol hpol sigma i j)

private lemma measurable_bVec_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) :
    Measurable (fun p : E × (Fin K → ℝ) => bVec (pol p.1) sigma p.2) := by
  rw [measurable_pi_iff]
  intro i
  unfold bVec
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine measurable_const.mul
    (Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_)
  have hact := (hpol t).comp (measurable_fst.prodMk ((measurable_histPrefix t).comp measurable_snd))
  exact ((measurable_pi_apply t).comp measurable_snd).mul ((measurable_pi_apply i).comp hact)

private lemma measurable_postMean_param {E : Type*} [MeasurableSpace E] {m K : ℕ}
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (sigma : ℝ) :
    Measurable (fun p : E × (Fin K → ℝ) => postMean (pol p.1) sigma p.2) := by
  rw [measurable_pi_iff]
  intro i
  unfold postMean
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
  exact (measurable_Sigma_entry_param pol hpol sigma i j).mul
    ((measurable_pi_apply j).comp (measurable_bVec_param pol hpol sigma))

private lemma prior_w_density_mul_eq {m : ℕ} (v : Vec m) :
    (fun w : Vec m => ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * (dot v w) ^ 2) =
      fun w => (2 * Real.pi) ^ (-(m : ℝ) / 2) * (prodExp (fun _ => 1) w * (dot v w) ^ 2) := by
  ext w
  unfold prodExp
  have hexp : Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2) =
      ∏ i : Fin m, Real.exp (-((1 : ℝ) / 2) * (w i) ^ 2) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [hexp]
  ring

private lemma prior_w_integrable {m : ℕ} (v : Vec m) :
    Integrable (fun w : Vec m => (dot v w) ^ 2) (stdGaussProd m) := by
  have hmeas_w : Measurable (fun w : Vec m => (dot v w) ^ 2) :=
    (measurable_dot measurable_const measurable_id).pow_const 2
  have hp : Integrable (fun w : Vec m =>
      ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * (dot v w) ^ 2) volume := by
    rw [prior_w_density_mul_eq v]
    exact (integrable_prodExp_mul_dot_sq (fun _ => one_pos) v).const_mul _
  refine ⟨hmeas_w.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hne : ∀ w : Vec m, ‖(dot v w) ^ 2‖ₑ = ENNReal.ofReal ((dot v w) ^ 2) := fun w => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hne]
  rw [lintegral_stdGaussProd m (g := fun w => ENNReal.ofReal ((dot v w) ^ 2))
    (ENNReal.measurable_ofReal.comp hmeas_w)]
  have hmerge : (fun w : Vec m =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) *
      ENNReal.ofReal ((dot v w) ^ 2)) =
      fun w => ENNReal.ofReal (((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * (dot v w) ^ 2) := by
    ext w
    exact (ENNReal.ofReal_mul (by positivity)).symm
  rw [hmerge, ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => by positivity)]
  exact ENNReal.ofReal_lt_top

private lemma prior_scalar_risk_eq {m K : ℕ} (v : Vec m) :
    ∫ p : Vec m × (Fin K → ℝ), (dot v p.1) ^ 2
        ∂((stdGaussProd m).prod (stdGaussProd K)) = normSq v := by
  have hint_w := prior_w_integrable v
  have hm : Integrable (fun p : Vec m × (Fin K → ℝ) => (dot v p.1) ^ 2)
      ((stdGaussProd m).prod (stdGaussProd K)) :=
    hint_w.comp_fst (ν := stdGaussProd K)
  rw [integral_prod _ hm]
  have hconst_int : ∫ w : Vec m, ∫ _z : Fin K → ℝ, (dot v w) ^ 2 ∂stdGaussProd K ∂stdGaussProd m =
      ∫ w : Vec m, (dot v w) ^ 2 ∂stdGaussProd m := by
    simp [integral_const, measureReal_def]
  rw [hconst_int]
  have hmeas_w : Measurable (fun w : Vec m => (dot v w) ^ 2) :=
    (measurable_dot measurable_const measurable_id).pow_const 2
  have hp : Integrable (fun w : Vec m =>
      ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * (dot v w) ^ 2) volume := by
    rw [prior_w_density_mul_eq v]
    exact (integrable_prodExp_mul_dot_sq (fun _ => one_pos) v).const_mul _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hint_w.aestronglyMeasurable]
  rw [lintegral_stdGaussProd m (g := fun w => ENNReal.ofReal ((dot v w) ^ 2))
    (ENNReal.measurable_ofReal.comp hmeas_w)]
  have hmerge : (fun w : Vec m =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) *
      ENNReal.ofReal ((dot v w) ^ 2)) =
      fun w => ENNReal.ofReal (((2 * Real.pi) ^ (-(m : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin m, (w i) ^ 2)) * (dot v w) ^ 2) := by
    ext w
    exact (ENNReal.ofReal_mul (by positivity)).symm
  rw [hmerge, ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => by positivity)]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  rw [prior_w_density_mul_eq v, integral_const_mul,
    integral_prodExp_mul_dot_sq (fun _ => one_pos) v, integral_prodExp (fun _ => one_pos)]
  simp only [div_one, inv_one, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi : (2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.sqrt (2 * Real.pi) ^ m = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [← Real.rpow_add (by positivity)]
    have hexp : -(m : ℝ) / 2 + 1 / 2 * (m : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hsum_v : ∑ j : Fin m, (v j) ^ 2 = normSq v := by
    unfold normSq dot
    simp_rw [sq]
  rw [hsum_v]
  calc (2 * Real.pi) ^ (-(m : ℝ) / 2) * (normSq v * Real.sqrt (2 * Real.pi) ^ m)
      = normSq v * ((2 * Real.pi) ^ (-(m : ℝ) / 2) * Real.sqrt (2 * Real.pi) ^ m) := by ring
    _ = normSq v := by rw [hpi, mul_one]

/-- Blind-policy second-moment query matrix `H(e_vis) = E_{e_rem}[h(e_vis, e_rem) h(e_vis, e_rem)ᵀ]`. -/
noncomputable def blindQueryCov {m : ℕ} {E_vis E_rem : Type*} [MeasurableSpace E_rem]
    (μ_rem : Measure E_rem) (h : E_vis × E_rem → Vec m) (e_vis : E_vis) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∫ e_rem : E_rem, h (e_vis, e_rem) i * h (e_vis, e_rem) j ∂μ_rem

private lemma abs_mul_le_normSq {m : ℕ} (v : Vec m) (i j : Fin m) :
    |v i * v j| ≤ normSq v := by
  by_cases hne : i = j
  · subst hne
    rw [← sq, abs_sq]
    unfold normSq dot
    simpa [sq] using Finset.single_le_sum (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
  · have hij : |v i * v j| ≤ (v i) ^ 2 + (v j) ^ 2 := by
      rw [abs_mul]
      have h1 : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v i), sq_abs (v j)]
    refine hij.trans ?_
    unfold normSq dot
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => v k * v k) hi
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => v k * v k) hj
    have hnn : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, v k * v k :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith [sq (v i), sq (v j)]

private lemma measurable_Sigma_quad_param {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E → Vec m) (hh : Measurable h) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      dot (h q.1) (Sigma (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)) := by
  have hrun := measurable_runRecord_param pol hpol sigma
  unfold dot
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ => ?_
  refine ((measurable_pi_apply i).comp (hh.comp measurable_fst)).mul ?_
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
  have hS := (measurable_Sigma_entry_param pol hpol sigma i j).comp
    (measurable_fst.prodMk hrun)
  exact hS.mul ((measurable_pi_apply j).comp (hh.comp measurable_fst))

private lemma integrable_Sigma_quad_param {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E] (μ_E : Measure E)
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E → Vec m) (hh : Measurable h)
    (hh_int : Integrable (fun e : E => normSq (h e)) μ_E) :
    Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      dot (h q.1) (Sigma (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
      (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  have hdom : Integrable (fun q : E × (Vec m × (Fin K → ℝ)) => normSq (h q.1))
      (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) :=
    hh_int.comp_fst (ν := (stdGaussProd m).prod (stdGaussProd K))
  refine hdom.mono' (measurable_Sigma_quad_param sigma pol hpol h hh).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (Sigma_quad_nonneg (pol q.1) sigma _ (h q.1))]
  exact Sigma_quad_le (pol q.1) sigma _ (h q.1)

private lemma external_average_query_risk_enn {m K : ℕ} {sigma : ℝ} (hsigma : 0 < sigma)
    {E : Type*} [MeasurableSpace E] (μ_E : Measure E)
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E → Vec m) (hh : Measurable h)
    (D : E → (Fin K → ℝ) → ℝ) (hD : Measurable (Function.uncurry D)) :
    ∫⁻ q : E × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal (dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ≤
      ∫⁻ q : E × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal ((dot (h q.1) q.2.1 -
          D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  have hrun := measurable_runRecord_param pol hpol sigma
  have hquad_enn_meas : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      ENNReal.ofReal (dot (h q.1) (Sigma (pol q.1) sigma
        (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))) :=
    ENNReal.measurable_ofReal.comp (measurable_Sigma_quad_param sigma pol hpol h hh)
  have hrisk_meas : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2) :=
    ((measurable_dot (hh.comp measurable_fst) (measurable_fst.comp measurable_snd)).sub
      (hD.comp (measurable_fst.prodMk hrun))).pow_const 2
  have hrisk_enn_meas : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      ENNReal.ofReal ((dot (h q.1) q.2.1 -
        D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)) :=
    ENNReal.measurable_ofReal.comp hrisk_meas
  have hlhs := lintegral_prod (μ := μ_E) (ν := (stdGaussProd m).prod (stdGaussProd K)) _
    hquad_enn_meas.aemeasurable
  have hrhs := lintegral_prod (μ := μ_E) (ν := (stdGaussProd m).prod (stdGaussProd K)) _
    hrisk_enn_meas.aemeasurable
  dsimp only [Function.comp_def] at hlhs hrhs
  rw [hlhs, hrhs]
  refine lintegral_mono fun e => ?_
  have hDe : Measurable (D e) := hD.comp (measurable_const.prodMk measurable_id)
  rw [scalar_square_risk_split_enn (pol e) hsigma (h e) hDe]
  exact le_self_add

private lemma measurable_precision_entry_run {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (i j : Fin m) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      precision (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2) i j) := by
  have hrun := measurable_runRecord_param pol hpol sigma
  unfold precision outer
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine measurable_const.add (measurable_const.mul ?_)
  refine Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_
  have hact : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (pol q.1).act t (histPrefix t (runRecord (pol q.1) sigma q.2.1 q.2.2))) :=
    (hpol t).comp (measurable_fst.prodMk ((measurable_histPrefix t).comp hrun))
  exact ((measurable_pi_apply i).comp hact).mul ((measurable_pi_apply j).comp hact)

private lemma measurable_precision_det_run {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2)) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (precision (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2)).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => Measurable.const_smul ?_ _
  exact Finset.measurable_prod Finset.univ fun i _ =>
    measurable_precision_entry_run sigma pol hpol (σ i) i

private lemma measurable_precision_adjugate_entry_run {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (i j : Fin m) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (precision (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2)).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun r _ => ?_
  by_cases hr : σ r = j
  · simp only [Matrix.updateRow_apply, hr, ite_true]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, hr, ite_false]
    exact measurable_precision_entry_run sigma pol hpol (σ r) r

private lemma measurable_Sigma_entry_run {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (i j : Fin m) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      Sigma (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2) i j) := by
  unfold Sigma
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((measurable_precision_det_run sigma pol hpol).inv).mul
    (measurable_precision_adjugate_entry_run sigma pol hpol i j)

private lemma measurable_bVec_run {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2)) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      bVec (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2)) := by
  have hrun := measurable_runRecord_param pol hpol sigma
  rw [measurable_pi_iff]
  intro i
  unfold bVec
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine measurable_const.mul
    (Finset.measurable_sum (Finset.univ : Finset (Fin K)) fun t _ => ?_)
  have hact : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (pol q.1).act t (histPrefix t (runRecord (pol q.1) sigma q.2.1 q.2.2))) :=
    (hpol t).comp (measurable_fst.prodMk ((measurable_histPrefix t).comp hrun))
  exact ((measurable_pi_apply t).comp hrun).mul ((measurable_pi_apply i).comp hact)

private lemma measurable_postMean_run {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2)) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      postMean (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2)) := by
  rw [measurable_pi_iff]
  intro i
  unfold postMean
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
  exact (measurable_Sigma_entry_run sigma pol hpol i j).mul
    ((measurable_pi_apply j).comp (measurable_bVec_run sigma pol hpol))

private lemma measurable_opt_err_param {m K : ℕ} (sigma : ℝ)
    {E : Type*} [MeasurableSpace E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E → Vec m) (hh : Measurable h) :
    Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
        (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2) :=
  ((measurable_dot (hh.comp measurable_fst) (measurable_fst.comp measurable_snd)).sub
    (measurable_dot (hh.comp measurable_fst) (measurable_postMean_run sigma pol hpol))).pow_const 2

private lemma external_average_query_risk_opt {m K : ℕ} {sigma : ℝ} (hsigma : 0 < sigma)
    {E : Type*} [MeasurableSpace E] (μ_E : Measure E) [IsProbabilityMeasure μ_E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E → Vec m) (hh : Measurable h)
    (hh_int : Integrable (fun e : E => normSq (h e)) μ_E) :
    Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
        (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2)
      (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ∧
    ∫ q : E × (Vec m × (Fin K → ℝ)),
        (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) =
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  have hquad_int := integrable_Sigma_quad_param sigma μ_E pol hpol h hh hh_int
  have hquad_enn_meas : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      ENNReal.ofReal (dot (h q.1) (Sigma (pol q.1) sigma
        (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))) :=
    ENNReal.measurable_ofReal.comp (measurable_Sigma_quad_param sigma pol hpol h hh)
  have hopt_meas := measurable_opt_err_param sigma pol hpol h hh
  have hopt_enn_meas : Measurable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      ENNReal.ofReal ((dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
        (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2)) :=
    ENNReal.measurable_ofReal.comp hopt_meas
  have hopt_enn : ∫⁻ q : E × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal ((dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) =
      ∫⁻ q : E × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal (dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
    have hlhs := lintegral_prod (μ := μ_E) (ν := (stdGaussProd m).prod (stdGaussProd K)) _
      hopt_enn_meas.aemeasurable
    have hrhs := lintegral_prod (μ := μ_E) (ν := (stdGaussProd m).prod (stdGaussProd K)) _
      hquad_enn_meas.aemeasurable
    dsimp only [Function.comp_def] at hlhs hrhs
    rw [hlhs, hrhs]
    refine lintegral_congr fun e => ?_
    have hD_opt : Measurable (fun y => dot (h e) (postMean (pol e) sigma y)) :=
      measurable_dot measurable_const (measurable_postMean (pol e) sigma)
    have hsplit := scalar_square_risk_split_enn (pol e) hsigma (h e) hD_opt
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, lintegral_zero,
      add_zero] at hsplit
    exact hsplit
  have hopt_int : Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
      (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
        (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2)
      (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
    refine ⟨hopt_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hne : ∀ q : E × (Vec m × (Fin K → ℝ)),
        ‖(dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2‖ₑ =
          ENNReal.ofReal ((dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2) := fun q => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [hne]
    rw [hopt_enn, ← ofReal_integral_eq_lintegral_ofReal hquad_int
      (ae_of_all _ fun q => Sigma_quad_nonneg (pol q.1) sigma _ (h q.1))]
    exact ENNReal.ofReal_lt_top
  have hopt_eq : ∫ q : E × (Vec m × (Fin K → ℝ)),
        (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) =
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
    rw [integral_prod _ hopt_int, integral_prod _ hquad_int]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    exact (scalar_square_risk_opt (pol e) hsigma (h e)).2
  exact ⟨hopt_int, hopt_eq⟩

private lemma external_average_query_risk_general {m K : ℕ} {sigma : ℝ} (hsigma : 0 < sigma)
    {E : Type*} [MeasurableSpace E] (μ_E : Measure E) [IsProbabilityMeasure μ_E]
    (pol : E → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E → Vec m) (hh : Measurable h)
    (D : E → (Fin K → ℝ) → ℝ) (hD : Measurable (Function.uncurry D)) :
    (∫⁻ q : E × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal (dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ≤
      ∫⁻ q : E × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal ((dot (h q.1) q.2.1 -
          D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K)))) ∧
    (Integrable (fun e : E => normSq (h e)) μ_E →
      Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
        dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
        (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ∧
      (Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
        (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)
        (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) →
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ≤
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K)))) ∧
      Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
        (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2)
        (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ∧
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) =
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K)))) := by
  refine ⟨external_average_query_risk_enn hsigma μ_E pol hpol h hh D hD, fun hh_int => ?_⟩
  have hquad_int := integrable_Sigma_quad_param sigma μ_E pol hpol h hh hh_int
  have hreal_lb : Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
        (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)
        (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) →
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        dot (h q.1) (Sigma (pol q.1) sigma
          (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ≤
      ∫ q : E × (Vec m × (Fin K → ℝ)),
        (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2
        ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
    intro hrisk_int
    rw [integral_prod _ hquad_int, integral_prod _ hrisk_int]
    refine integral_mono_ae hquad_int.integral_prod_left hrisk_int.integral_prod_left ?_
    filter_upwards [hrisk_int.prod_right_ae] with e he_int
    have hDe : Measurable (D e) := hD.comp (measurable_const.prodMk measurable_id)
    exact (scalar_square_risk_split_real (pol e) hsigma (h e) hDe he_int).2.2
  obtain ⟨hopt_int, hopt_eq⟩ := external_average_query_risk_opt hsigma μ_E pol hpol h hh hh_int
  exact ⟨hquad_int, hreal_lb, hopt_int, hopt_eq⟩

private lemma blind_prior_sub_quad_eq {m K : ℕ} (sigma : ℝ)
    {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
    (μ_vis : Measure E_vis) (μ_rem : Measure E_rem)
    [IsFiniteMeasure μ_vis] [IsFiniteMeasure μ_rem]
    (pol : E_vis → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E_vis × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E_vis × E_rem → Vec m) (hh : Measurable h)
    (hh_int : Integrable (fun e : E_vis × E_rem => normSq (h e)) (μ_vis.prod μ_rem)) :
    Integrable (fun q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)) =>
      dot (h q.1) ((1 - Sigma (pol q.1.1) sigma
        (runRecord (pol q.1.1) sigma q.2.1 q.2.2)) *ᵥ h q.1))
      ((μ_vis.prod μ_rem).prod ((stdGaussProd m).prod (stdGaussProd K))) ∧
    ∫ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        ((dot (h q.1) q.2.1) ^ 2 -
          dot (h q.1) (Sigma (pol q.1.1) sigma
            (runRecord (pol q.1.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
        ∂((μ_vis.prod μ_rem).prod ((stdGaussProd m).prod (stdGaussProd K))) =
      ∫ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        dot (h q.1) ((1 - Sigma (pol q.1.1) sigma
          (runRecord (pol q.1.1) sigma q.2.1 q.2.2)) *ᵥ h q.1)
        ∂((μ_vis.prod μ_rem).prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  let μ_wz := (stdGaussProd m).prod (stdGaussProd K)
  have hpol_full : ∀ t : Fin K, Measurable (fun p : (E_vis × E_rem) × (Fin t.val → ℝ) =>
      (pol p.1.1).act t p.2) := fun t =>
    (hpol t).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hprior_meas : Measurable (fun q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)) =>
      (dot (h q.1) q.2.1) ^ 2) :=
    ((measurable_dot (hh.comp measurable_fst) (measurable_fst.comp measurable_snd)).pow_const 2)
  have hprior_int : Integrable (fun q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)) =>
      (dot (h q.1) q.2.1) ^ 2) ((μ_vis.prod μ_rem).prod μ_wz) := by
    have henn : ∫⁻ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        ENNReal.ofReal ((dot (h q.1) q.2.1) ^ 2) ∂((μ_vis.prod μ_rem).prod μ_wz) =
        ∫⁻ e : E_vis × E_rem, ENNReal.ofReal (normSq (h e)) ∂(μ_vis.prod μ_rem) := by
      have hl := lintegral_prod (μ := μ_vis.prod μ_rem) (ν := μ_wz) _
        (ENNReal.measurable_ofReal.comp hprior_meas).aemeasurable
      dsimp only [Function.comp_def] at hl
      rw [hl]
      refine lintegral_congr fun e => ?_
      have hint_p : Integrable (fun p : Vec m × (Fin K → ℝ) => (dot (h e) p.1) ^ 2) μ_wz :=
        (prior_w_integrable (h e)).comp_fst (ν := stdGaussProd K)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ fun _ => sq_nonneg _),
        prior_scalar_risk_eq (h e)]
    refine ⟨hprior_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hne : ∀ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        ‖(dot (h q.1) q.2.1) ^ 2‖ₑ = ENNReal.ofReal ((dot (h q.1) q.2.1) ^ 2) := fun q => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [hne]
    rw [henn, ← ofReal_integral_eq_lintegral_ofReal hh_int
      (ae_of_all _ fun e => normSq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hquad_int := integrable_Sigma_quad_param sigma (μ_vis.prod μ_rem)
    (fun e : E_vis × E_rem => pol e.1) hpol_full h hh hh_int
  have hnorm_int : Integrable (fun q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)) =>
      normSq (h q.1)) ((μ_vis.prod μ_rem).prod μ_wz) :=
    hh_int.comp_fst (ν := μ_wz)
  have hprior_eq_norm : ∫ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        (dot (h q.1) q.2.1) ^ 2 ∂((μ_vis.prod μ_rem).prod μ_wz) =
      ∫ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        normSq (h q.1) ∂((μ_vis.prod μ_rem).prod μ_wz) := by
    rw [integral_prod _ hprior_int, integral_prod _ hnorm_int]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    dsimp only
    rw [prior_scalar_risk_eq (h e), integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hg_eq : ∀ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
      dot (h q.1) ((1 - Sigma (pol q.1.1) sigma
          (runRecord (pol q.1.1) sigma q.2.1 q.2.2)) *ᵥ h q.1) =
        normSq (h q.1) - dot (h q.1) (Sigma (pol q.1.1) sigma
          (runRecord (pol q.1.1) sigma q.2.1 q.2.2) *ᵥ h q.1) := fun q => by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dot_sub_right, normSq]
  have hg_int : Integrable (fun q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)) =>
      dot (h q.1) ((1 - Sigma (pol q.1.1) sigma
        (runRecord (pol q.1.1) sigma q.2.1 q.2.2)) *ᵥ h q.1))
      ((μ_vis.prod μ_rem).prod μ_wz) := by
    have heq : (fun q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)) =>
        dot (h q.1) ((1 - Sigma (pol q.1.1) sigma
          (runRecord (pol q.1.1) sigma q.2.1 q.2.2)) *ᵥ h q.1)) =
        fun q => normSq (h q.1) - dot (h q.1) (Sigma (pol q.1.1) sigma
          (runRecord (pol q.1.1) sigma q.2.1 q.2.2) *ᵥ h q.1) := funext hg_eq
    rw [heq]
    exact hnorm_int.sub hquad_int
  refine ⟨hg_int, ?_⟩
  rw [integral_sub hprior_int hquad_int, hprior_eq_norm, ← integral_sub hnorm_int hquad_int]
  refine integral_congr_ae (ae_of_all _ fun q => (hg_eq q).symm)

private lemma measurable_one_sub_Sigma_entry_param {m K : ℕ} (sigma : ℝ)
    {E_vis : Type*} [MeasurableSpace E_vis]
    (pol : E_vis → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E_vis × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (j i : Fin m) :
    Measurable (fun p : E_vis × (Vec m × (Fin K → ℝ)) =>
      (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2)) j i) := by
  simp only [Matrix.sub_apply]
  exact measurable_const.sub (measurable_Sigma_entry_run sigma pol hpol j i)

private lemma blind_trace_aesm {m K : ℕ} (sigma : ℝ)
    {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
    (μ_vis : Measure E_vis) (μ_rem : Measure E_rem) [IsFiniteMeasure μ_rem]
    (pol : E_vis → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E_vis × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E_vis × E_rem → Vec m) (hh : Measurable h)
    (hh_int : Integrable (fun e : E_vis × E_rem => normSq (h e)) (μ_vis.prod μ_rem)) :
    AEStronglyMeasurable (fun p : E_vis × (Vec m × (Fin K → ℝ)) =>
      (blindQueryCov μ_rem h p.1 *
        (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2))).trace)
      (μ_vis.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  let μ_wz := (stdGaussProd m).prod (stdGaussProd K)
  have hcov_entry_int : ∀ i j : Fin m,
      Integrable (fun e : E_vis × E_rem => h e i * h e j) (μ_vis.prod μ_rem) := by
    intro i j
    refine hh_int.mono' ?_ (ae_of_all _ fun e => ?_)
    · exact (((measurable_pi_apply i).comp hh).mul
        ((measurable_pi_apply j).comp hh)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_mul_le_normSq (h e) i j
  have hcov_aesm : ∀ i j : Fin m,
      AEStronglyMeasurable (fun e_vis : E_vis => blindQueryCov μ_rem h e_vis i j) μ_vis :=
    fun i j => (hcov_entry_int i j).integral_prod_left.aestronglyMeasurable
  have hT_eq : (fun p : E_vis × (Vec m × (Fin K → ℝ)) =>
      (blindQueryCov μ_rem h p.1 *
        (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2))).trace) =
      fun p => ∑ i : Fin m, ∑ j : Fin m,
        blindQueryCov μ_rem h p.1 i j *
          (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2)) j i := by
    ext p
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hT_eq]
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin m)) fun i _ => ?_
  refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
  exact ((hcov_aesm i j).comp_fst (ν := μ_wz)).mul
    (measurable_one_sub_Sigma_entry_param sigma pol hpol j i).aestronglyMeasurable

private lemma blind_trace_bound_pointwise {m K : ℕ} (sigma : ℝ)
    {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
    (μ_rem : Measure E_rem) [IsFiniteMeasure μ_rem]
    (pol : E_vis → HistoryPolicy m K)
    (h : E_vis × E_rem → Vec m) (hh : Measurable h)
    (p : E_vis × (Vec m × (Fin K → ℝ)))
    (hp_int : Integrable (fun e_rem : E_rem => normSq (h (p.1, e_rem))) μ_rem) :
    ‖(blindQueryCov μ_rem h p.1 *
        (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2))).trace‖ ≤
      ∫ e_rem : E_rem, normSq (h (p.1, e_rem)) ∂μ_rem := by
  set M := 1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2)
  have hM_symm : M.IsSymm := by
    have hS_symm := Sigma_isSymm (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2)
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply]
    have h1 : ((if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0) := by
      split_ifs with h1 h2 <;> simp_all
    rw [h1, Matrix.IsSymm.apply hS_symm j i]
  have hint_ij : ∀ i j : Fin m,
      Integrable (fun e_rem : E_rem => h (p.1, e_rem) i * h (p.1, e_rem) j) μ_rem := by
    intro i j
    refine hp_int.mono' ?_ (ae_of_all _ fun e_rem => ?_)
    · exact (((measurable_pi_apply i).comp (hh.comp (measurable_const.prodMk measurable_id))).mul
        ((measurable_pi_apply j).comp
          (hh.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_mul_le_normSq (h (p.1, e_rem)) i j
  have hTp_eq : (blindQueryCov μ_rem h p.1 * M).trace =
      ∫ e_rem : E_rem, dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem)) ∂μ_rem := by
    have hpt : ∀ e_rem : E_rem, dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem)) =
        ∑ i : Fin m, ∑ j : Fin m, (h (p.1, e_rem) i * h (p.1, e_rem) j) * M j i := by
      intro e_rem
      unfold dot
      simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.IsSymm.apply hM_symm i j]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (f := fun i e_rem =>
        ∑ j : Fin m, (h (p.1, e_rem) i * h (p.1, e_rem) j) * M j i) fun i _ =>
        integrable_finsetSum Finset.univ (f := fun j e_rem =>
          (h (p.1, e_rem) i * h (p.1, e_rem) j) * M j i) fun j _ =>
          (hint_ij i j).mul_const _]
    have hrow : ∀ i : Fin m,
        ∫ e_rem : E_rem, ∑ j : Fin m, (h (p.1, e_rem) i * h (p.1, e_rem) j) * M j i ∂μ_rem =
          ∑ j : Fin m, blindQueryCov μ_rem h p.1 i j * M j i := by
      intro i
      rw [integral_finsetSum Finset.univ (f := fun j e_rem =>
          (h (p.1, e_rem) i * h (p.1, e_rem) j) * M j i) fun j _ =>
          (hint_ij i j).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const]
      rfl
    simp_rw [hrow]
    rfl
  rw [hTp_eq]
  have hint_dot : Integrable (fun e_rem : E_rem =>
      dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem))) μ_rem := by
    refine hp_int.mono' ?_ (ae_of_all _ fun e_rem => ?_)
    · have hme : Measurable (fun e_rem : E_rem =>
          dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem))) := by
        unfold dot
        simp only [Matrix.mulVec_apply_eq_sum]
        refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ => ?_
        refine ((measurable_pi_apply i).comp
          (hh.comp (measurable_const.prodMk measurable_id))).mul ?_
        refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
        exact measurable_const.mul ((measurable_pi_apply j).comp
          (hh.comp (measurable_const.prodMk measurable_id)))
      exact hme.aestronglyMeasurable
    · have hde : dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem)) =
          normSq (h (p.1, e_rem)) - dot (h (p.1, e_rem))
            (Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2) *ᵥ h (p.1, e_rem)) := by
        simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, dot_sub_right, normSq]
      rw [hde, Real.norm_of_nonneg (sub_nonneg.mpr (Sigma_quad_le (pol p.1) sigma _ _))]
      exact sub_le_self _ (Sigma_quad_nonneg (pol p.1) sigma _ _)
  have hnn_int : 0 ≤ ∫ e_rem : E_rem, dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem)) ∂μ_rem := by
    refine integral_nonneg fun e_rem => ?_
    have hde : dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem)) =
        normSq (h (p.1, e_rem)) - dot (h (p.1, e_rem))
          (Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2) *ᵥ h (p.1, e_rem)) := by
      simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, dot_sub_right, normSq]
    rw [hde]
    exact sub_nonneg.mpr (Sigma_quad_le (pol p.1) sigma _ _)
  rw [Real.norm_of_nonneg hnn_int]
  refine integral_mono hint_dot hp_int fun e_rem => ?_
  have hde : dot (h (p.1, e_rem)) (M *ᵥ h (p.1, e_rem)) =
      normSq (h (p.1, e_rem)) - dot (h (p.1, e_rem))
        (Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2) *ᵥ h (p.1, e_rem)) := by
    simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, dot_sub_right, normSq]
  rw [hde]
  exact sub_le_self _ (Sigma_quad_nonneg (pol p.1) sigma _ _)

private lemma blind_trace_integrable {m K : ℕ} (sigma : ℝ)
    {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
    (μ_vis : Measure E_vis) (μ_rem : Measure E_rem) [IsFiniteMeasure μ_vis]
    [IsFiniteMeasure μ_rem]
    (pol : E_vis → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E_vis × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E_vis × E_rem → Vec m) (hh : Measurable h)
    (hh_int : Integrable (fun e : E_vis × E_rem => normSq (h e)) (μ_vis.prod μ_rem)) :
    Integrable (fun p : E_vis × (Vec m × (Fin K → ℝ)) =>
      (blindQueryCov μ_rem h p.1 *
        (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2))).trace)
      (μ_vis.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  let μ_wz := (stdGaussProd m).prod (stdGaussProd K)
  have hT_aesm := blind_trace_aesm sigma μ_vis μ_rem pol hpol h hh hh_int
  have hT_bound : ∀ᵐ q ∂(μ_vis.prod μ_wz),
      ‖(blindQueryCov μ_rem h q.1 *
          (1 - Sigma (pol q.1) sigma (runRecord (pol q.1) sigma q.2.1 q.2.2))).trace‖ ≤
        ∫ e_rem : E_rem, normSq (h (q.1, e_rem)) ∂μ_rem := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ_vis) (ν := μ_wz)).ae
      hh_int.prod_right_ae] with p hp_int
    exact blind_trace_bound_pointwise sigma μ_rem pol h hh p hp_int
  exact (hh_int.integral_prod_left.comp_fst (ν := μ_wz)).mono' hT_aesm hT_bound

private lemma blind_inner_rem_eq {m K : ℕ} (sigma : ℝ)
    {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
    (μ_rem : Measure E_rem) [IsFiniteMeasure μ_rem]
    (pol : E_vis → HistoryPolicy m K)
    (h : E_vis × E_rem → Vec m) (hh : Measurable h)
    {e_vis : E_vis} (he_int : Integrable (fun e_rem : E_rem => normSq (h (e_vis, e_rem))) μ_rem) :
    (∫ e_rem : E_rem, ∫ p : Vec m × (Fin K → ℝ),
        dot (h (e_vis, e_rem)) ((1 - Sigma (pol e_vis) sigma
          (runRecord (pol e_vis) sigma p.1 p.2)) *ᵥ h (e_vis, e_rem))
        ∂((stdGaussProd m).prod (stdGaussProd K)) ∂μ_rem) =
      ∫ p : Vec m × (Fin K → ℝ),
        (blindQueryCov μ_rem h e_vis *
          (1 - Sigma (pol e_vis) sigma (runRecord (pol e_vis) sigma p.1 p.2))).trace
        ∂((stdGaussProd m).prod (stdGaussProd K)) := by
  let μ_wz := (stdGaussProd m).prod (stdGaussProd K)
  have hsub_meas : Measurable (fun q : E_rem × (Vec m × (Fin K → ℝ)) =>
      dot (h (e_vis, q.1)) ((1 - Sigma (pol e_vis) sigma
        (runRecord (pol e_vis) sigma q.2.1 q.2.2)) *ᵥ h (e_vis, q.1))) := by
    have h1 : (fun q : E_rem × (Vec m × (Fin K → ℝ)) =>
        dot (h (e_vis, q.1)) ((1 - Sigma (pol e_vis) sigma
          (runRecord (pol e_vis) sigma q.2.1 q.2.2)) *ᵥ h (e_vis, q.1))) =
        fun q => normSq (h (e_vis, q.1)) - dot (h (e_vis, q.1))
          (Sigma (pol e_vis) sigma (runRecord (pol e_vis) sigma q.2.1 q.2.2) *ᵥ
            h (e_vis, q.1)) := funext fun q => by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dot_sub_right, normSq]
    rw [h1]
    refine (measurable_normSq (hh.comp (measurable_const.prodMk measurable_fst))).sub ?_
    unfold dot
    simp only [Matrix.mulVec_apply_eq_sum]
    refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ => ?_
    refine ((measurable_pi_apply i).comp
      (hh.comp (measurable_const.prodMk measurable_fst))).mul ?_
    refine Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun j _ => ?_
    have hS := (measurable_Sigma_entry (pol e_vis) sigma i j).comp
      ((measurable_runRecord (pol e_vis) sigma).comp
        (measurable_snd : Measurable (Prod.snd : E_rem × (Vec m × (Fin K → ℝ)) → _)))
    exact hS.mul ((measurable_pi_apply j).comp
      (hh.comp (measurable_const.prodMk measurable_fst)))
  have hsub_int : Integrable (fun q : E_rem × (Vec m × (Fin K → ℝ)) =>
      dot (h (e_vis, q.1)) ((1 - Sigma (pol e_vis) sigma
        (runRecord (pol e_vis) sigma q.2.1 q.2.2)) *ᵥ h (e_vis, q.1)))
      (μ_rem.prod μ_wz) := by
    refine (he_int.comp_fst (ν := μ_wz)).mono' hsub_meas.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have hde : dot (h (e_vis, q.1)) ((1 - Sigma (pol e_vis) sigma
          (runRecord (pol e_vis) sigma q.2.1 q.2.2)) *ᵥ h (e_vis, q.1)) =
        normSq (h (e_vis, q.1)) - dot (h (e_vis, q.1))
          (Sigma (pol e_vis) sigma (runRecord (pol e_vis) sigma q.2.1 q.2.2) *ᵥ
            h (e_vis, q.1)) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dot_sub_right, normSq]
    rw [hde, Real.norm_of_nonneg (sub_nonneg.mpr (Sigma_quad_le (pol e_vis) sigma _ _))]
    exact sub_le_self _ (Sigma_quad_nonneg (pol e_vis) sigma _ _)
  rw [integral_integral_swap hsub_int]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  set M := 1 - Sigma (pol e_vis) sigma (runRecord (pol e_vis) sigma p.1 p.2)
  have hM_symm : M.IsSymm := by
    have hS_symm := Sigma_isSymm (pol e_vis) sigma (runRecord (pol e_vis) sigma p.1 p.2)
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply]
    have h1 : ((if j = i then (1 : ℝ) else 0) = if i = j then 1 else 0) := by
      split_ifs with h1 h2 <;> simp_all
    rw [h1, Matrix.IsSymm.apply hS_symm j i]
  have hint_ij : ∀ i j : Fin m,
      Integrable (fun e_rem : E_rem => h (e_vis, e_rem) i * h (e_vis, e_rem) j) μ_rem := by
    intro i j
    refine he_int.mono' ?_ (ae_of_all _ fun e_rem => ?_)
    · exact (((measurable_pi_apply i).comp (hh.comp (measurable_const.prodMk measurable_id))).mul
        ((measurable_pi_apply j).comp
          (hh.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_mul_le_normSq (h (e_vis, e_rem)) i j
  have hpt : ∀ e_rem : E_rem,
      dot (h (e_vis, e_rem)) (M *ᵥ h (e_vis, e_rem)) =
        ∑ i : Fin m, ∑ j : Fin m, (h (e_vis, e_rem) i * h (e_vis, e_rem) j) * M j i := by
    intro e_rem
    unfold dot
    simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.IsSymm.apply hM_symm i j]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ (f := fun i e_rem =>
      ∑ j : Fin m, (h (e_vis, e_rem) i * h (e_vis, e_rem) j) * M j i) fun i _ =>
      integrable_finsetSum Finset.univ (f := fun j e_rem =>
        (h (e_vis, e_rem) i * h (e_vis, e_rem) j) * M j i) fun j _ =>
        (hint_ij i j).mul_const _]
  have hrow : ∀ i : Fin m,
      ∫ e_rem : E_rem, ∑ j : Fin m, (h (e_vis, e_rem) i * h (e_vis, e_rem) j) * M j i ∂μ_rem =
        ∑ j : Fin m, blindQueryCov μ_rem h e_vis i j * M j i := by
    intro i
    rw [integral_finsetSum Finset.univ (f := fun j e_rem =>
        (h (e_vis, e_rem) i * h (e_vis, e_rem) j) * M j i) fun j _ =>
        (hint_ij i j).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    rfl
  simp_rw [hrow]
  rfl

private lemma external_average_query_risk_blind {m K : ℕ} {sigma : ℝ} (_hsigma : 0 < sigma)
    {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
    (μ_vis : Measure E_vis) (μ_rem : Measure E_rem)
    [IsProbabilityMeasure μ_vis] [IsProbabilityMeasure μ_rem]
    (pol : E_vis → HistoryPolicy m K)
    (hpol : ∀ t : Fin K, Measurable (fun p : E_vis × (Fin t.val → ℝ) => (pol p.1).act t p.2))
    (h : E_vis × E_rem → Vec m) (hh : Measurable h)
    (hh_int : Integrable (fun e : E_vis × E_rem => normSq (h e)) (μ_vis.prod μ_rem)) :
    ∫ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
        ((dot (h q.1) q.2.1) ^ 2 -
          dot (h q.1) (Sigma (pol q.1.1) sigma
            (runRecord (pol q.1.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
        ∂((μ_vis.prod μ_rem).prod ((stdGaussProd m).prod (stdGaussProd K))) =
      ∫ p : E_vis × (Vec m × (Fin K → ℝ)),
        (blindQueryCov μ_rem h p.1 *
          (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2))).trace
        ∂(μ_vis.prod ((stdGaussProd m).prod (stdGaussProd K))) := by
  obtain ⟨hg_int, hf_eq_g⟩ := blind_prior_sub_quad_eq sigma μ_vis μ_rem pol hpol h hh hh_int
  have hT_int := blind_trace_integrable sigma μ_vis μ_rem pol hpol h hh hh_int
  rw [hf_eq_g, integral_prod _ hg_int, integral_prod _ hg_int.integral_prod_left]
  have houter_ae : ∀ᵐ e_vis ∂μ_vis,
      (∫ e_rem : E_rem, ∫ p : Vec m × (Fin K → ℝ),
          dot (h (e_vis, e_rem)) ((1 - Sigma (pol e_vis) sigma
            (runRecord (pol e_vis) sigma p.1 p.2)) *ᵥ h (e_vis, e_rem))
          ∂((stdGaussProd m).prod (stdGaussProd K)) ∂μ_rem) =
        ∫ p : Vec m × (Fin K → ℝ),
          (blindQueryCov μ_rem h e_vis *
            (1 - Sigma (pol e_vis) sigma (runRecord (pol e_vis) sigma p.1 p.2))).trace
          ∂((stdGaussProd m).prod (stdGaussProd K)) := by
    filter_upwards [hh_int.prod_right_ae] with e_vis he_int
    exact blind_inner_rem_eq sigma μ_rem pol h hh he_int
  rw [integral_congr_ae houter_ae, ← integral_prod _ hT_int]

/-- **Root Theorem 4 (`external_average_query_risk`)**:
(a) Over any external probability space `(E, μ_E)` with context-dependent measurable policy `pol`,
    query `h`, and decoder `D`, average scalar query MSE is at least
    `E_{e,w,z}[⟨h(e), Σ(pol(e), Y) h(e)⟩]` (both unconditionally in `ENNReal` and under
    `Integrable` in `ℝ`), with equality attained at `D e y = ⟨h(e), μ(pol(e), y)⟩`.
(b) In the blind-policy model `E = E_vis × E_rem` with product measure `μ_vis.prod μ_rem` and
    `pol : E_vis → HistoryPolicy m K`, the Bayes risk reduction equals
    `E_{e_vis, w, z}[tr(H(e_vis) (I - Σ(pol(e_vis), Y)))]` where `H(e_vis) = E_{e_rem}[h hᵀ]`. -/
theorem external_average_query_risk {m K : ℕ} {sigma : ℝ} (hsigma : 0 < sigma) :
    (∀ {E : Type*} [MeasurableSpace E] (μ_E : Measure E) [IsProbabilityMeasure μ_E]
      (pol : E → HistoryPolicy m K),
      (∀ t : Fin K, Measurable (fun p : E × (Fin t.val → ℝ) => (pol p.1).act t p.2)) →
      ∀ (h : E → Vec m), Measurable h →
      ∀ (D : E → (Fin K → ℝ) → ℝ), Measurable (Function.uncurry D) →
      (∫⁻ q : E × (Vec m × (Fin K → ℝ)),
          ENNReal.ofReal (dot (h q.1) (Sigma (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
          ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ≤
        ∫⁻ q : E × (Vec m × (Fin K → ℝ)),
          ENNReal.ofReal ((dot (h q.1) q.2.1 -
            D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)
          ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K)))) ∧
      (Integrable (fun e : E => normSq (h e)) μ_E →
        Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
          dot (h q.1) (Sigma (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
          (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ∧
        (Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
          (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2)
          (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) →
        ∫ q : E × (Vec m × (Fin K → ℝ)),
          dot (h q.1) (Sigma (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
          ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ≤
        ∫ q : E × (Vec m × (Fin K → ℝ)),
          (dot (h q.1) q.2.1 - D q.1 (runRecord (pol q.1) sigma q.2.1 q.2.2)) ^ 2
          ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K)))) ∧
        Integrable (fun q : E × (Vec m × (Fin K → ℝ)) =>
          (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2)
          (μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) ∧
        ∫ q : E × (Vec m × (Fin K → ℝ)),
          (dot (h q.1) q.2.1 - dot (h q.1) (postMean (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2))) ^ 2
          ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))) =
        ∫ q : E × (Vec m × (Fin K → ℝ)),
          dot (h q.1) (Sigma (pol q.1) sigma
            (runRecord (pol q.1) sigma q.2.1 q.2.2) *ᵥ h q.1)
          ∂(μ_E.prod ((stdGaussProd m).prod (stdGaussProd K))))) ∧
    (∀ {E_vis E_rem : Type*} [MeasurableSpace E_vis] [MeasurableSpace E_rem]
      (μ_vis : Measure E_vis) (μ_rem : Measure E_rem)
      [IsProbabilityMeasure μ_vis] [IsProbabilityMeasure μ_rem]
      (pol : E_vis → HistoryPolicy m K),
      (∀ t : Fin K, Measurable (fun p : E_vis × (Fin t.val → ℝ) => (pol p.1).act t p.2)) →
      ∀ (h : E_vis × E_rem → Vec m), Measurable h →
      Integrable (fun e : E_vis × E_rem => normSq (h e)) (μ_vis.prod μ_rem) →
      ∫ q : (E_vis × E_rem) × (Vec m × (Fin K → ℝ)),
          ((dot (h q.1) q.2.1) ^ 2 -
            dot (h q.1) (Sigma (pol q.1.1) sigma
              (runRecord (pol q.1.1) sigma q.2.1 q.2.2) *ᵥ h q.1))
          ∂((μ_vis.prod μ_rem).prod ((stdGaussProd m).prod (stdGaussProd K))) =
        ∫ p : E_vis × (Vec m × (Fin K → ℝ)),
          (blindQueryCov μ_rem h p.1 *
            (1 - Sigma (pol p.1) sigma (runRecord (pol p.1) sigma p.2.1 p.2.2))).trace
          ∂(μ_vis.prod ((stdGaussProd m).prod (stdGaussProd K)))) :=
  ⟨fun μ_E _ pol hpol h hh D hD =>
      external_average_query_risk_general hsigma μ_E pol hpol h hh D hD,
   fun μ_vis μ_rem _ _ pol hpol h hh hh_int =>
      external_average_query_risk_blind hsigma μ_vis μ_rem pol hpol h hh hh_int⟩

#print axioms Stage7.TriangularGaussian.triangular_integral
#print axioms Stage7.TriangularGaussian.precision_density_moments
#print axioms Stage7.TriangularGaussian.adaptive_square_risk_split
#print axioms Stage7.TriangularGaussian.external_average_query_risk

end Stage7.TriangularGaussian
