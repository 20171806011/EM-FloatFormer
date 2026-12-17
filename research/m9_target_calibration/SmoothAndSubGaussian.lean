module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! Signed calibration on a pseudometric space, local curvature on a frequency
grid, and simultaneous confidence for dependent, real-valued probe noise. -/
namespace M9.Smooth

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

section Envelopes
variable {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]

/-- A nonnegative candidate rate is supplied separately. -/
def Lip (L : ℝ) (f : X → ℝ) : Prop :=
  ∀ x z, |f x - f z| ≤ L * dist x z

def Fits (s : I → X) (y : I → ℝ) (L e : ℝ) (f : X → ℝ) : Prop :=
  Lip L f ∧ ∀ i, |y i - f (s i)| ≤ e

noncomputable def lower (s : I → X) (y : I → ℝ) (L e : ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => y i - e - L * dist x (s i))

noncomputable def upper (s : I → X) (y : I → ℝ) (L e : ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => y i + e + L * dist x (s i))

private theorem term_le_lower (s : I → X) (y : I → ℝ) (L e : ℝ) (x : X) (i : I) :
    y i - e - L * dist x (s i) ≤ lower s y L e x :=
  Finset.le_sup' (fun i => y i - e - L * dist x (s i)) (Finset.mem_univ i)

private theorem upper_le_term (s : I → X) (y : I → ℝ) (L e : ℝ) (x : X) (i : I) :
    upper s y L e x ≤ y i + e + L * dist x (s i) :=
  Finset.inf'_le (fun i => y i + e + L * dist x (s i)) (Finset.mem_univ i)

/-- The inequalities hold simultaneously on the entire query space. -/
theorem envelope_sandwich {s : I → X} {y : I → ℝ} {L e : ℝ} {f : X → ℝ}
    (hf : Fits s y L e f) (x : X) :
    lower s y L e x ≤ f x ∧ f x ≤ upper s y L e x := by
  constructor
  · apply Finset.sup'_le
    intro i _
    have h := abs_le.mp (hf.1 x (s i))
    have h' := abs_le.mp (hf.2 i)
    linarith
  · apply Finset.le_inf'
    intro i _
    have h := abs_le.mp (hf.1 x (s i))
    have h' := abs_le.mp (hf.2 i)
    linarith

private theorem lower_step (s : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (e : ℝ) (x z : X) : lower s y L e x ≤ lower s y L e z + L * dist x z := by
  apply Finset.sup'_le
  intro i _
  have ht := mul_le_mul_of_nonneg_left (dist_triangle z x (s i)) hL
  rw [dist_comm z x] at ht
  linarith [term_le_lower s y L e z i]

private theorem upper_step (s : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (e : ℝ) (x z : X) : upper s y L e x - L * dist x z ≤ upper s y L e z := by
  apply Finset.le_inf'
  intro i _
  have ht := mul_le_mul_of_nonneg_left (dist_triangle x z (s i)) hL
  linarith [upper_le_term s y L e x i]

/-- Both envelopes themselves are feasible profiles, attaining every endpoint
of the corresponding bound simultaneously. Repeated probe locations are allowed. -/
theorem endpoints_fit (s : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L) (e : ℝ)
    (hc : ∀ i j, |y i - y j| ≤ 2 * e + L * dist (s i) (s j)) :
    Fits s y L e (lower s y L e) ∧ Fits s y L e (upper s y L e) := by
  constructor
  · constructor
    · intro x z
      have h := lower_step s y hL e z x
      rw [dist_comm z x] at h
      exact abs_le.mpr ⟨by linarith, by linarith [lower_step s y hL e x z]⟩
    · intro i
      have ht := term_le_lower s y L e (s i) i
      simp only [dist_self, mul_zero, sub_zero] at ht
      have hu : lower s y L e (s i) ≤ y i + e := by
        apply Finset.sup'_le
        intro j _
        have hc' := (abs_le.mp (hc i j)).1
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · constructor
    · intro x z
      have h := upper_step s y hL e z x
      rw [dist_comm z x] at h
      exact abs_le.mpr ⟨by linarith, by linarith [upper_step s y hL e x z]⟩
    · intro i
      have ht := upper_le_term s y L e (s i) i
      simp only [dist_self, mul_zero, add_zero] at ht
      have hl : y i - e ≤ upper s y L e (s i) := by
        apply Finset.le_inf'
        intro j _
        have hc' := (abs_le.mp (hc i j)).2
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pairwise falsification is exact for the noisy real-valued extension problem. -/
theorem feasible_iff_pairwise (s : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L) (e : ℝ) :
    (∃ f, Fits s y L e f) ↔ ∀ i j, |y i - y j| ≤ 2 * e + L * dist (s i) (s j) := by
  constructor
  · rintro ⟨f, hf⟩ i j
    have hi := abs_le.mp (hf.2 i)
    have hj := abs_le.mp (hf.2 j)
    have hd := abs_le.mp (hf.1 (s i) (s j))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact fun hc => ⟨_, (endpoints_fit s y hL e hc).1⟩

/-- Least nonnegative rate compatible with distinct-location measurement pairs.
Lean's real division gives zero at distance zero; such pairs are checked separately. -/
noncomputable def minimumRate (s : I → X) (y : I → ℝ) (e : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : I × I =>
    max 0 ((|y p.1 - y p.2| - 2*e) / dist (s p.1) (s p.2))

/-- The data determine a lower bound on a viable rate and a consistency test on
coincident sites. Any larger rate remains observationally feasible. -/
theorem feasible_iff_minimum_rate (s : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L) (e : ℝ) :
    (∃ f, Fits s y L e f) ↔
      (∀ i j, dist (s i) (s j) = 0 → |y i-y j| ≤ 2*e) ∧ minimumRate s y e ≤ L := by
  rw [feasible_iff_pairwise s y hL e]
  constructor
  · intro pairs
    constructor
    · intro i j hz
      simpa [hz] using pairs i j
    · apply Finset.sup'_le
      rintro ⟨i,j⟩ _
      apply max_le hL
      rcases eq_or_lt_of_le (dist_nonneg (x := s i) (y := s j)) with hz | hp
      · simpa [hz.symm] using hL
      · exact (div_le_iff₀ hp).mpr (by linarith [pairs i j])
  · rintro ⟨same,hr⟩ i j
    rcases eq_or_lt_of_le (dist_nonneg (x := s i) (y := s j)) with hz | hp
    · simpa [hz.symm] using same i j hz.symm
    · have hpair : max 0 ((|y i-y j|-2*e)/dist (s i) (s j)) ≤ minimumRate s y e :=
        Finset.le_sup' (fun p : I × I => max 0 ((|y p.1-y p.2|-2*e)/dist (s p.1) (s p.2)))
          (Finset.mem_univ (i,j))
      have h := (div_le_iff₀ hp).mp ((le_max_right _ _).trans (hpair.trans hr))
      linarith

/-- Although Lipschitz constraints couple the rows, the single upper envelope
simultaneously attains all positive midpoint residuals and hence the energy maximum. -/
theorem feasible_midpoint_energy {J : Type*} [Fintype J] (s : I → X) (y : I → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (e : ℝ) (rows : J → X)
    (hc : ∀ i j, |y i - y j| ≤ 2*e + L*dist (s i) (s j)) :
    let l := fun j => lower s y L e (rows j)
    let u := fun j => upper s y L e (rows j)
    let m := fun j => (l j + u j)/2
    let r := fun j => (u j - l j)/2
    IsGreatest {q : ℝ | ∃ f, Fits s y L e f ∧ q = ∑ j, (f (rows j)-m j)^2}
      (∑ j, (r j)^2) := by
  dsimp only
  constructor
  · refine ⟨upper s y L e, (endpoints_fit s y hL e hc).2, ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro q hq
    obtain ⟨f,hf,rfl⟩ := hq
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨hl,hu⟩ := envelope_sandwich hf (rows j)
    exact sq_le_sq' (by linarith) (by linarith)

end Envelopes

/-- Noisy neighboring tones plus a curvature bound restrict a missing tone. -/
theorem second_difference_refinement (f : ℕ → ℝ) (k : ℕ) {a b e κ lo hi : ℝ}
    (hκ : |f (k+2) - 2 * f (k+1) + f k| ≤ κ)
    (ha : |a - f k| ≤ e) (hb : |b - f (k+2)| ≤ e)
    (hlo : lo ≤ f (k+1)) (hhi : f (k+1) ≤ hi) :
    max lo ((a+b)/2 - (e+κ/2)) ≤ f (k+1) ∧
      f (k+1) ≤ min hi ((a+b)/2 + (e+κ/2)) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hκ
  obtain ⟨h3,h4⟩ := abs_le.mp ha
  obtain ⟨h5,h6⟩ := abs_le.mp hb
  exact ⟨max_le hlo (by linarith), le_min hhi (by linarith)⟩

/-- On a uniformly spaced grid, a convex sequence attains its maximum
at one of the two endpoints. -/
private theorem discrete_max (v : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i, i+2 ≤ n → 2*v (i+1) ≤ v i + v (i+2)) :
    ∀ t ≤ n, v t ≤ max (v 0) (v n) := by
  induction n with
  | zero =>
    intro t ht
    have : t = 0 := Nat.eq_zero_of_le_zero ht
    simp [this]
  | succ n ih =>
    have prev := ih (fun i hi => hc i (Nat.le_succ_of_le hi))
    have hn : v n ≤ max (v 0) (v (n+1)) := by
      cases n with
      | zero => exact le_max_left _ _
      | succ k =>
        by_contra! h
        have h0 : v 0 < v (k+1) := lt_of_le_of_lt (le_max_left _ _) h
        have h1 : v (k+2) < v (k+1) := lt_of_le_of_lt (le_max_right _ _) h
        have hp := prev k (Nat.le_succ _)
        rw [max_eq_right h0.le] at hp
        linarith [hc k (by omega)]
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · subst t
      exact le_max_right _ _
    · exact (prev t (by omega)).trans (max_le (le_max_left _ _) hn)

/-- Discrete interpolation error around a linear reference of intercept a and
slope b. Both endpoint residuals may have magnitude e. The curvature
contribution κ t (n-t)/2 is valid for every interior tone of an arbitrary gap. -/
theorem curvature_chord (f : ℕ → ℝ) (n : ℕ) (a b κ e : ℝ)
    (h0 : |f 0 - a| ≤ e) (hn : |f n - (a+b*n)| ≤ e)
    (hk : ∀ i, i+2 ≤ n → |f (i+2)-2*f (i+1)+f i| ≤ κ) (t : ℕ) (ht : t ≤ n) :
    |f t - (a+b*t)| ≤ e + κ*t*((n:ℝ)-t)/2 := by
  let rem := fun k : ℕ => f k - (a+b*k)
  let rad := fun k : ℕ => e + κ*k*((n:ℝ)-k)/2
  have half (q : ℝ) (hq : q = 1 ∨ q = -1) : q * rem t ≤ rad t := by
    let v := fun k : ℕ => q*rem k - rad k
    have conv (i : ℕ) (hi : i+2 ≤ n) : 2*v (i+1) ≤ v i + v (i+2) := by
      obtain ⟨hl,hu⟩ := abs_le.mp (hk i hi)
      dsimp [v,rem,rad]
      push_cast
      rcases hq with rfl | rfl <;> nlinarith
    have ends : max (v 0) (v n) ≤ 0 := by
      apply max_le
      · dsimp [v,rem,rad]
        push_cast
        rcases hq with rfl | rfl <;> nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
      · dsimp [v,rem,rad]
        rcases hq with rfl | rfl <;> nlinarith [(abs_le.mp hn).1, (abs_le.mp hn).2]
    exact sub_nonpos.mp ((discrete_max v n conv t ht).trans ends)
  have hu := half 1 (Or.inl rfl)
  have hl := half (-1) (Or.inr rfl)
  change |rem t| ≤ rad t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

section Confidence
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Two one-sided Chernoff bounds and Boole's inequality. Only marginal MGFs
are required; the errors may have arbitrary dependence. -/
theorem joint_tail (ξ : I → Ω → ℝ) (c : ℝ≥0) {e : ℝ} (he : 0 ≤ e)
    (hξ : ∀ i, HasSubgaussianMGF (ξ i) c μ) :
    μ.real {ω | ∃ i, e < |ξ i ω|} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-e^2 / (2 * c)) := by
  let P (i : I) : Set Ω := {ω | e ≤ ξ i ω}
  let N (i : I) : Set Ω := {ω | e ≤ -ξ i ω}
  have hone (i : I) : μ.real (P i ∪ N i) ≤ 2 * Real.exp (-e^2 / (2 * c)) := by
    have hp : μ.real (P i) ≤ _ := (hξ i).measure_ge_le he
    have hn : μ.real (N i) ≤ _ := (hξ i).neg.measure_ge_le he
    linarith [measureReal_union_le (μ := μ) (P i) (N i)]
  calc
    _ ≤ μ.real (⋃ i, P i ∪ N i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω ⟨i, hi⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rcases le_or_gt 0 (ξ i ω) with h | h
      · left
        change e ≤ ξ i ω
        simpa only [abs_of_nonneg h] using hi.le
      · right
        change e ≤ -ξ i ω
        simpa only [abs_of_neg h] using hi.le
    _ ≤ ∑ i, μ.real (P i ∪ N i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, 2 * Real.exp (-e^2 / (2 * c)) := Finset.sum_le_sum fun i _ => hone i
    _ = _ := by simp; ring

/-- Closed-form radius for positive variance proxy and a nonempty probe list. -/
noncomputable def confidenceRadius (n : ℕ) (c α : ℝ) : ℝ :=
  Real.sqrt (2*c*Real.log (2*n/α))

theorem radius_spends_alpha {n : ℕ} (hn : 0 < n) {c α : ℝ} (hc : 0 < c)
    (hα : 0 < α) (hα1 : α ≤ 1) :
    2*n*Real.exp (-(confidenceRadius n c α)^2 / (2*c)) = α := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 1 ≤ 2*(n:ℝ)/α := (le_div_iff₀ hα).mpr (by linarith)
  have hq' : 0 < 2*(n:ℝ)/α := lt_of_lt_of_le zero_lt_one hq
  have hlog := Real.log_nonneg hq
  have hr : (confidenceRadius n c α)^2 = 2*c*Real.log (2*n/α) :=
    Real.sq_sqrt (by positivity)
  rw [hr, neg_div, mul_div_cancel_left₀ _ (by positivity : 2*c ≠ 0), Real.exp_neg,
    Real.exp_log hq']
  field_simp

variable {X : Type*} [PseudoMetricSpace X] [Nonempty I]

omit [IsProbabilityMeasure μ] in
/-- At zero variance proxy each probe is exact almost surely. A single
probability-one event gives the zero-error envelope at every query point. -/
theorem zero_variance_confidence (s : I → X) (f : X → ℝ) {L : ℝ} (hf : Lip L f)
    (y : Ω → I → ℝ)
    (hnoise : ∀ i, HasSubgaussianMGF (fun ω => y ω i - f (s i)) 0 μ) :
    ∀ᵐ ω ∂μ, ∀ x, lower s (y ω) L 0 x ≤ f x ∧ f x ≤ upper s (y ω) L 0 x := by
  have exactReads : ∀ᵐ ω ∂μ, ∀ i, y ω i - f (s i) = 0 :=
    ae_all_iff.mpr (fun i => (hnoise i).ae_eq_zero_of_hasSubgaussianMGF_zero)
  filter_upwards [exactReads] with ω hω
  apply envelope_sandwich
  exact ⟨hf, fun i => by simp [hω i]⟩

/-- Every conclusion valid on the simultaneous envelope has failure
probability at most α. The rule may depend on all the observations. -/
theorem subGaussian_certificate (s : I → X) (f : X → ℝ) {L : ℝ} (hf : Lip L f)
    (y : Ω → I → ℝ) (c : ℝ≥0) (hc : 0 < (c : ℝ)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hnoise : ∀ i, HasSubgaussianMGF (fun ω => y ω i - f (s i)) c μ)
    (safe : Ω → Prop)
    (rule : ∀ ω, (∀ x, lower s (y ω) L (confidenceRadius (Fintype.card I) c α) x ≤ f x ∧
      f x ≤ upper s (y ω) L (confidenceRadius (Fintype.card I) c α) x) → safe ω) :
    μ.real {ω | ¬safe ω} ≤ α ∧ 1-α ≤ μ.real {ω | safe ω} := by
  let e := confidenceRadius (Fintype.card I) c α
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have bad : μ.real {ω | ¬safe ω} ≤ α := by
    calc
      _ ≤ μ.real {ω | ∃ i, e < |y ω i - f (s i)|} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra hn
        apply hω
        apply rule
        apply envelope_sandwich
        refine ⟨hf, fun i => ?_⟩
        exact le_of_not_gt fun h => hn ⟨i,h⟩
      _ ≤ _ := joint_tail _ c he hnoise
      _ = α := radius_spends_alpha Fintype.card_pos hc hα hα1
  refine ⟨bad, ?_⟩
  have hu := measureReal_union_le (μ := μ) {ω | safe ω} {ω | ¬safe ω}
  have hall : {ω | safe ω} ∪ {ω | ¬safe ω} = (Set.univ : Set Ω) :=
    Set.union_compl_self _
  rw [hall, probReal_univ] at hu
  linarith

/-- Explicit simultaneous McShane-Whitney confidence on all target tones. -/
theorem envelope_confidence (s : I → X) (f : X → ℝ) {L : ℝ} (hf : Lip L f)
    (y : Ω → I → ℝ) (c : ℝ≥0) (hc : 0 < (c : ℝ)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hnoise : ∀ i, HasSubgaussianMGF (fun ω => y ω i - f (s i)) c μ) :
    1-α ≤ μ.real {ω | ∀ x, lower s (y ω) L (confidenceRadius (Fintype.card I) c α) x ≤ f x ∧
      f x ≤ upper s (y ω) L (confidenceRadius (Fintype.card I) c α) x} :=
  (subGaussian_certificate s f hf y c hc hα hα1 hnoise _ (fun _ h => h)).2

/-- Actual task bias can have either sign. The rows and weights may be
chosen after seeing the entire calibration log. The quantity A collects the
remaining variance and anchor terms of the affine prediction risk. -/
theorem safe_transfer_confidence {J : Type*} [Fintype J]
    (s : I → X) (f : X → ℝ) {L : ℝ} (hf : Lip L f)
    (y : Ω → I → ℝ) (c : ℝ≥0) (hc : 0 < (c : ℝ)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hnoise : ∀ i, HasSubgaussianMGF (fun ω => y ω i - f (s i)) c μ)
    (row : Ω → J → X) (w : Ω → J → ℝ) (A β b baseline : Ω → ℝ)
    (hb : ∀ ω, |b ω| ≤ β ω) :
    let e := confidenceRadius (Fintype.card I) c α
    let l := fun ω j => lower s (y ω) L e (row ω j)
    let u := fun ω j => upper s (y ω) L e (row ω j)
    let m := fun ω j => (l ω j + u ω j)/2
    let r := fun ω j => (u ω j - l ω j)/2
    let cert := fun ω => A ω + ((∑ j, |w ω j| * r ω j) + β ω)^2
    let risk := fun ω => A ω + ((∑ j, w ω j * (f (row ω j) - m ω j)) - b ω)^2
    μ.real {ω | cert ω < baseline ω ∧ baseline ω ≤ risk ω} ≤ α ∧
      1-α ≤ μ.real {ω | cert ω < baseline ω → risk ω < baseline ω} := by
  dsimp only
  let e := confidenceRadius (Fintype.card I) c α
  let l := fun ω j => lower s (y ω) L e (row ω j)
  let u := fun ω j => upper s (y ω) L e (row ω j)
  let m := fun ω j => (l ω j + u ω j)/2
  let r := fun ω j => (u ω j - l ω j)/2
  let cap := fun ω => (∑ j, |w ω j| * r ω j) + β ω
  let err := fun ω => (∑ j, w ω j * (f (row ω j) - m ω j)) - b ω
  let safe := fun ω => A ω + (cap ω)^2 < baseline ω → A ω + (err ω)^2 < baseline ω
  have hcert := subGaussian_certificate (μ := μ) s f hf y c hc hα hα1 hnoise safe (by
    intro ω good gate
    have hres (j : J) : |f (row ω j) - m ω j| ≤ r ω j := by
      have h : l ω j ≤ f (row ω j) ∧ f (row ω j) ≤ u ω j := good _
      dsimp [m,r]
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    have hsum : |∑ j, w ω j * (f (row ω j) - m ω j)| ≤ ∑ j, |w ω j| * r ω j := by
      calc
        _ ≤ ∑ j, |w ω j * (f (row ω j) - m ω j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hres j) (abs_nonneg _)
    have he : |err ω| ≤ cap ω := by
      dsimp [err,cap]
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      exact add_le_add hsum (hb ω)
    have hs := sq_le_sq' (abs_le.mp he).1 (abs_le.mp he).2
    exact lt_of_le_of_lt (add_le_add le_rfl hs) gate)
  refine ⟨?_, hcert.2⟩
  apply le_trans (measureReal_mono (s₂ := {ω | ¬safe ω}) ?_) hcert.1
  rintro ω ⟨hg,hr⟩ h
  exact (not_lt_of_ge hr) (h hg)

end Confidence

#print axioms envelope_sandwich
#print axioms endpoints_fit
#print axioms feasible_iff_pairwise
#print axioms feasible_iff_minimum_rate
#print axioms feasible_midpoint_energy
#print axioms second_difference_refinement
#print axioms curvature_chord
#print axioms joint_tail
#print axioms radius_spends_alpha
#print axioms subGaussian_certificate
#print axioms envelope_confidence
#print axioms zero_variance_confidence
#print axioms safe_transfer_confidence
end M9.Smooth
