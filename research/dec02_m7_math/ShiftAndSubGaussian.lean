module
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Fixed observed cache rows, possibly shifted template frequencies, and pilot outliers.
An assignment selects a complete template (the entire response vector) at each row.
The exact deterministic formula trims the largest exceptional charges *within each
assignment*, before minimizing its gain. Thus it also works when the clean subset has
unbalanced bin counts. The probabilistic statements concern the draw of all pilots.
-/
public section
namespace M7.Shift
open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

section Assignment
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

def hist (x : I → T) (t : T) : ℕ := (univ.filter fun i => x i = t).card

omit [DecidableEq T] in
/-- At each type keep the matched copies, then pair the two residual multisets
arbitrarily. Each replacement changes one copy. -/
theorem multiplicity_identity (a b : T → ℕ) (h : ∑ t, a t = ∑ t, b t) :
    (∑ t, ((a t - b t) + (b t - a t))) =
      2 * ((∑ t, a t) - ∑ t, min (a t) (b t)) := by
  have split (c d : T → ℕ) :
      (∑ t, (c t - d t)) + (∑ t, min (c t) (d t)) = ∑ t, c t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by omega
  have ha := split a b
  have hb := split b a
  have hmin : (∑ t, min (b t) (a t)) = ∑ t, min (a t) (b t) :=
    Finset.sum_congr rfl fun _ _ => min_comm _ _
  rw [Finset.sum_add_distrib]
  omega

omit [DecidableEq I] in
theorem hist_mass (x : I → T) : ∑ t, hist x t = Fintype.card I := by
  classical
  simpa [hist] using (Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset I) (Finset.univ : Finset T) x)

omit [DecidableEq I] in
/-- Twice the unmatched count is exactly the empirical L1 discrepancy. -/
theorem shift_iff (a : T → ℕ) (x : I → T) (n : ∑ t, a t = Fintype.card I) (Δ : ℕ) :
    (∑ t, ((a t - hist x t) + (hist x t - a t))) ≤ 2 * Δ ↔
      Fintype.card I - (∑ t, min (a t) (hist x t)) ≤ Δ := by
  rw [multiplicity_identity a (hist x) (n.trans (hist_mass x).symm), n]
  omega

def masks (r : ℕ) : Finset (Finset I) := univ.powerset.filter fun b => b.card ≤ r

/-- Sum of the largest at most r charges, including ties and zero charges. -/
def trimmedOff (r : ℕ) (charge : I → ℕ) : ℕ :=
  (masks r).sup fun b => ∑ i ∈ b, charge i

theorem trim_exact (r k : ℕ) (charge : I → ℕ) :
    (∑ i, charge i) - trimmedOff r charge ≤ k ↔
      ∃ b : Finset I, b.card ≤ r ∧ (∑ i ∈ univ \ b, charge i) ≤ k := by
  have ne : (masks (I := I) r).Nonempty := ⟨∅, by simp [masks]⟩
  constructor
  · intro h
    obtain ⟨b, hb, heq⟩ := (masks r).exists_mem_eq_sup ne (fun b => ∑ i ∈ b, charge i)
    have part := Finset.sum_sdiff (f := charge) (Finset.subset_univ b)
    have hcard : b.card ≤ r := (Finset.mem_filter.mp hb).2
    change (∑ i, charge i) - (masks r).sup _ ≤ k at h
    rw [heq] at h
    exact ⟨b, hcard, by omega⟩
  · rintro ⟨b, hb, hk⟩
    have mem : b ∈ masks r := by simpa [masks] using hb
    have bound : (∑ i ∈ b, charge i) ≤ trimmedOff r charge :=
      Finset.le_sup (f := fun s => ∑ i ∈ s, charge i) mem
    have part := Finset.sum_sdiff (f := charge) (Finset.subset_univ b)
    omega

/-- k+1 encodes a forbidden bounded-noise edge. Other entries carry the local
boundary cost in the units used to specify k (e.g. upward cut crossings). -/
def edgeCharge (k : ℕ) (edge : I → T → Bool) (cost : I → T → ℕ) (x : I → T) (i : I) : ℕ :=
  if edge i (x i) then cost i (x i) else k + 1

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
theorem clean_iff (k : ℕ) (edge : I → T → Bool) (cost : I → T → ℕ) (x : I → T)
    (s : Finset I) : (∑ i ∈ s, edgeCharge k edge cost x i) ≤ k ↔
      (∀ i ∈ s, edge i (x i) = true) ∧ (∑ i ∈ s, cost i (x i)) ≤ k := by
  have eqsum (h : ∀ i ∈ s, edge i (x i) = true) :
      (∑ i ∈ s, edgeCharge k edge cost x i) = ∑ i ∈ s, cost i (x i) :=
    Finset.sum_congr rfl fun i hi => by simp [edgeCharge, h i hi]
  constructor
  · intro hk
    have h : ∀ i ∈ s, edge i (x i) = true := by
      intro i hi
      cases h' : edge i (x i) with
      | true => rfl
      | false =>
        have he := Finset.single_le_sum (f := edgeCharge k edge cost x)
          (fun j _ => Nat.zero_le _) hi
        have he' : k + 1 ≤ ∑ j ∈ s, edgeCharge k edge cost x j := calc
          k + 1 = edgeCharge k edge cost x i := by simp [edgeCharge, h']
          _ ≤ _ := he
        omega
    exact ⟨h, (eqsum h) ▸ hk⟩
  · rintro ⟨h, hk⟩
    rwa [eqsum h]

def worlds (a : T → ℕ) (Δ k r : ℕ) (edge : I → T → Bool) (cost : I → T → ℕ) :
    Finset (I → T) := univ.filter fun x =>
      Fintype.card I - (∑ t, min (a t) (hist x t)) ≤ Δ ∧
      (∑ i, edgeCharge k edge cost x i) - trimmedOff r (edgeCharge k edge cost x) ≤ k

theorem mem_worlds (a : T → ℕ) (hn : ∑ t, a t = Fintype.card I) (Δ k r : ℕ)
    (edge : I → T → Bool) (cost : I → T → ℕ) (x : I → T) :
    x ∈ worlds a Δ k r edge cost ↔
      (∑ t, ((a t - hist x t) + (hist x t - a t))) ≤ 2 * Δ ∧
      ∃ b : Finset I, b.card ≤ r ∧ (∀ i ∈ univ \ b, edge i (x i) = true) ∧
        (∑ i ∈ univ \ b, cost i (x i)) ≤ k := by
  simp only [worlds, Finset.mem_filter, Finset.mem_univ, true_and,
    shift_iff a x hn Δ, trim_exact, clean_iff]

omit [DecidableEq I] [Fintype T] [DecidableEq T] in
/-- Exact drop from any reference g. The maximum is attained at a whole-record
assignment, even if the histories of several questions are coupled. -/
theorem sharp_drop (w : Finset (I → T)) (hn : w.Nonempty) (score : I → T → ℝ) (g : ℝ) :
    ∃ x ∈ w, (∑ i, score i (x i)) = g - w.sup' hn (fun y => g - ∑ i, score i (y i)) ∧
      ∀ y ∈ w, g - w.sup' hn (fun z => g - ∑ i, score i (z i)) ≤ ∑ i, score i (y i) := by
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup' (s := w) hn (fun y => g - ∑ i, score i (y i))
  refine ⟨x, hx, by rw [heq]; ring, ?_⟩
  intro y hy
  have h := Finset.le_sup' (f := fun z => g - ∑ i, score i (z i)) hy
  linarith

/-- The attainable drop on the trimmed histogram-constrained panel. -/
theorem shifted_sharp_drop (a : T → ℕ) (Δ k r : ℕ) (edge : I → T → Bool)
    (cost : I → T → ℕ) (score : I → T → ℝ) (g : ℝ)
    (hn : (worlds a Δ k r edge cost).Nonempty) :
    let w := worlds a Δ k r edge cost
    let L := g - w.sup' hn (fun y => g - ∑ i, score i (y i))
    (∃ x ∈ w, (∑ i, score i (x i)) = L) ∧ ∀ y ∈ w, L ≤ ∑ i, score i (y i) := by
  obtain ⟨x, hx, hL, hmin⟩ := sharp_drop (worlds a Δ k r edge cost) hn score g
  exact ⟨⟨x, hx, hL⟩, hmin⟩

omit [Fintype I] in
/-- Separate model for unrestricted post-local score replacements. An affected
set fits the union of a replacement budget and a tail budget exactly when it
has size at most their sum. -/
theorem split_edit_budget (s : Finset I) (Δ r : ℕ) : s.card ≤ Δ + r ↔
    ∃ d e : Finset I, d.card ≤ Δ ∧ e.card ≤ r ∧ s = d ∪ e := by
  constructor
  · intro h
    obtain ⟨d, hd, hc⟩ := Finset.exists_subset_card_eq (s := s) (min_le_right Δ s.card)
    refine ⟨d, s \ d, hc.trans_le (min_le_left _ _), ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hd, hc]
      omega
    · rw [Finset.union_comm, Finset.sdiff_union_of_subset hd]
  · rintro ⟨d, e, hd, he, rfl⟩
    exact (Finset.card_union_le d e).trans (Nat.add_le_add hd he)

private theorem replace_floor (u l : I → ℝ) (s : Finset I) :
    (∑ i, if i ∈ s then l i else u i) = (∑ i, u i) - ∑ i ∈ s, (u i - l i) := by
  let f i := if i ∈ s then l i else u i
  have h := Finset.sum_sdiff (f := u) (Finset.subset_univ s)
  have hu : (∑ i ∈ univ \ s, f i) = ∑ i ∈ univ \ s, u i :=
    Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2
  have hl : (∑ i ∈ s, f i) = ∑ i ∈ s, l i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left hi
  change (∑ i, f i) = _
  rw [← Finset.sum_sdiff (f := f) (Finset.subset_univ s), hu, hl, Finset.sum_sub_distrib]
  linarith

/-- Given arbitrary independently attainable row floors after the local moves,
the sharp drop is the sum of the largest at most Δ+r downward rooms. This
special case allows arbitrary replacement rows and puts no histogram quota
on their final types. The fixed-cache endpoint above retains such quotas. -/
theorem sharp_free_edits (u l : I → ℝ) (Δ r : ℕ) (floor_le : ∀ i, l i ≤ u i) :
    let S := masks (I := I) (Δ + r)
    let hn : S.Nonempty := ⟨∅, by simp [S, masks]⟩
    let L := (∑ i, u i) - S.sup' hn (fun s => ∑ i ∈ s, (u i - l i))
    (∀ (d e : Finset I) (v : I → ℝ), d.card ≤ Δ → e.card ≤ r →
      (∀ i, l i ≤ v i) → (∀ i ∉ d ∪ e, v i = u i) → L ≤ ∑ i, v i) ∧
    ∃ (d e : Finset I) (v : I → ℝ), d.card ≤ Δ ∧ e.card ≤ r ∧
      (∀ i, l i ≤ v i) ∧ (∀ i ∉ d ∪ e, v i = u i) ∧ (∑ i, v i) = L := by
  dsimp only
  let S := masks (I := I) (Δ + r)
  have hn : S.Nonempty := ⟨∅, by simp [S, masks]⟩
  let room (s : Finset I) := ∑ i ∈ s, (u i - l i)
  constructor
  · intro d e v hd he hv hfix
    have hs : d ∪ e ∈ S := by
      simp only [S, masks, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ((split_edit_budget (d ∪ e) Δ r).2 ⟨d, e, hd, he, rfl⟩)
    have hroom : room (d ∪ e) ≤ S.sup' hn room := Finset.le_sup' (f := room) hs
    have hgain : (∑ i, if i ∈ d ∪ e then l i else u i) ≤ ∑ i, v i := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i ∈ d ∪ e
      · simpa only [ite_eq_left h] using hv i
      · simp only [ite_eq_right h, hfix i h, le_refl]
    rw [replace_floor] at hgain
    change (∑ i, u i) - room (d ∪ e) ≤ _ at hgain
    exact (sub_le_sub_left hroom _).trans hgain
  · obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) hn room
    have hcard : s.card ≤ Δ + r := (Finset.mem_filter.mp hs).2
    obtain ⟨d, e, hd, he, hs'⟩ := (split_edit_budget s Δ r).1 hcard
    refine ⟨d, e, (fun i => if i ∈ s then l i else u i), hd, he, ?_, ?_, ?_⟩
    · intro i
      change l i ≤ (if i ∈ s then l i else u i)
      by_cases h : i ∈ s
      · rw [ite_eq_left h]
      · simpa only [ite_eq_right h] using floor_le i
    · intro i hi
      exact ite_eq_right (by simpa only [hs'] using hi)
    · change (∑ i, if i ∈ s then l i else u i) = (∑ i, u i) - S.sup' hn room
      rw [replace_floor, hmax]
end Assignment

section Tail
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [DecidableEq I]

noncomputable def pilotTail (η : ℝ) (c : ℝ≥0) : ℝ := min 1 (2 * exp (-η ^ 2 / (2 * c)))

theorem two_sided {X : Ω → ℝ} {η : ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    (hη : 0 ≤ η) : μ.real {ω | η < |X ω|} ≤ pilotTail η c := by
  unfold pilotTail
  apply le_min measureReal_le_one
  calc
    _ ≤ μ.real ({ω | η ≤ X ω} ∪ {ω | η ≤ (-X) ω}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change η < |X ω| at hω
      change η ≤ X ω ∨ η ≤ -X ω
      by_cases hpos : 0 ≤ X ω
      · exact Or.inl ((abs_of_nonneg hpos) ▸ hω.le)
      · exact Or.inr ((abs_of_neg (lt_of_not_ge hpos)) ▸ hω.le)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith [h.measure_ge_le hη, h.neg.measure_ge_le hη]

noncomputable def flag (η x : ℝ) : ℝ := if η < |x| then 1 else 0

private theorem flag_meas (η : ℝ) : Measurable (flag η) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    measurable_const measurable_const

omit [MeasurableSpace Ω] in
private theorem flag_exp {X : Ω → ℝ} (η t : ℝ) :
    (fun ω => exp (t * flag η (X ω))) =
      fun ω => 1 + ({ω | η < |X ω|} : Set Ω).indicator (fun _ => exp t - 1) ω := by
  funext ω
  by_cases h : η < |X ω| <;> simp [flag, Set.indicator, h]

private theorem flag_int {X : Ω → ℝ} (hX : Measurable X) (η t : ℝ) :
    Integrable (fun ω => exp (t * flag η (X ω))) μ := by
  rw [flag_exp]
  exact (integrable_const _).add ((integrable_const _).indicator
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)))

theorem flag_mgf {X : Ω → ℝ} (hX : Measurable X) (η t : ℝ) :
    mgf (fun ω => flag η (X ω)) μ t = 1 + μ.real {ω | η < |X ω|} * (exp t - 1) := by
  have hm : MeasurableSet {ω | η < |X ω|} := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp hX)
  unfold mgf
  rw [flag_exp, integral_add (μ := μ) (f := fun _ : Ω => (1 : ℝ))
    (g := ({ω | η < |X ω|} : Set Ω).indicator (fun _ => exp t - 1))
    (integrable_const _) ((integrable_const _).indicator hm),
    integral_indicator_const _ hm]
  simp

noncomputable def badRows (X : I → Ω → ℝ) (η : ℝ) (ω : Ω) : Finset I :=
  univ.filter fun i => η < |X i ω|

noncomputable def envelope (n r : ℕ) (η : ℝ) (c : ℝ≥0) (t : ℝ) : ℝ :=
  exp (-t * (r + 1)) * (1 + pilotTail η c * (exp t - 1)) ^ n

omit [DecidableEq I] in
/-- Without independence Markov's inequality still bounds the failure count.
This uses only the marginals, including for pilots in the same session. -/
theorem pilot_count_arbitrary {X : I → Ω → ℝ} {η : ℝ} {c : ℝ≥0} (r : ℕ)
    (hm : ∀ i, Measurable (X i)) (hsub : ∀ i, HasSubgaussianMGF (X i) c μ) (hη : 0 ≤ η) :
    ((r : ℝ) + 1) * μ.real {ω | r < (badRows X η ω).card} ≤
      (Fintype.card I : ℝ) * pilotTail η c := by
  classical
  let A : I → Set Ω := fun i => {ω | η < |X i ω|}
  let Y : I → Ω → ℝ := fun i => (A i).indicator (fun _ => 1)
  have hA (i : I) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm i))
  have hY (i : I) : Integrable (Y i) μ := (integrable_const _).indicator (hA i)
  have count (ω : Ω) : (∑ i, Y i ω) = ((badRows X η ω).card : ℝ) := by
    simp [Y, A, badRows, Set.indicator, Finset.sum_boole]
  have event : {ω | r < (badRows X η ω).card} = {ω | (r : ℝ) + 1 ≤ ∑ i, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, count]
    exact_mod_cast (Nat.succ_le_iff.symm : r < _ ↔ r + 1 ≤ _)
  have nonneg : ∀ ω, 0 ≤ ∑ i, Y i ω := by
    intro ω
    rw [count]
    exact Nat.cast_nonneg _
  rw [event]
  refine (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall nonneg)
    (integrable_finsetSum univ (fun i _ => hY i)) _).trans ?_
  rw [integral_finsetSum univ (fun i _ => hY i)]
  calc
    _ ≤ ∑ _i : I, pilotTail η c := by
      apply Finset.sum_le_sum
      intro i _
      change (∫ ω, (A i).indicator (fun _ => (1 : ℝ)) ω ∂μ) ≤ _
      rw [integral_indicator_const (μ := μ) (1 : ℝ) (hA i), smul_eq_mul, mul_one]
      exact two_sided (hsub i) hη
    _ = _ := by simp

omit [DecidableEq I] in
/-- Optimizable Chernoff bound for the count. Unequal marginals are allowed.
Only the product step uses mutual independence. -/
theorem pilot_count {X : I → Ω → ℝ} {η t : ℝ} {c : ℝ≥0} (r : ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hsub : ∀ i, HasSubgaussianMGF (X i) c μ) (hη : 0 ≤ η) (ht : 0 ≤ t) :
    μ.real {ω | r < (badRows X η ω).card} ≤ envelope (Fintype.card I) r η c t := by
  classical
  let Y : I → Ω → ℝ := fun i ω => flag η (X i ω)
  have yi : iIndepFun Y μ := hi.comp (fun _ => flag η) (fun _ => flag_meas η)
  have ym : ∀ i, Measurable (Y i) := fun i => (flag_meas η).comp (hm i)
  have yn : Integrable (fun ω => exp (t * (∑ i, Y i) ω)) μ :=
    yi.integrable_exp_mul_sum ym (fun i _ => flag_int (hm i) η t)
  have count (ω : Ω) : (∑ i, Y i) ω = ((badRows X η ω).card : ℝ) := by
    simp [Y, flag, badRows, Finset.sum_apply, Finset.sum_boole]
  have event : {ω | r < (badRows X η ω).card} = {ω | (r : ℝ) + 1 ≤ (∑ i, Y i) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, count]
    exact_mod_cast (Nat.succ_le_iff.symm : r < _ ↔ r + 1 ≤ _)
  rw [event]
  refine (measure_ge_le_exp_mul_mgf _ ht yn).trans ?_
  unfold envelope
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [yi.mgf_sum ym univ]
  calc
    _ ≤ ∏ _i : I, (1 + pilotTail η c * (exp t - 1)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
      intro i _
      change mgf (fun ω => flag η (X i ω)) μ t ≤ _
      rw [flag_mgf (hm i)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (two_sided (hsub i) hη)
        (sub_nonneg.mpr (Real.one_le_exp ht)))
    _ = _ := by simp

end Tail

section Confidence
variable {Ω I T : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- A frozen certificate may depend on the observed caches. Its coverage is
unconditional over the pilot batch. The deterministic hypotheses apply to the
actual complete response rows on that same draw. -/
theorem gain_confidence (X : I → Ω → ℝ) (a : T → ℕ) (hn : ∑ z, a z = Fintype.card I)
    (Δ k r : ℕ) (η t α : ℝ) (c : ℝ≥0)
    (x : Ω → I → T) (edge : Ω → I → T → Bool) (cost : Ω → I → T → ℕ)
    (score : Ω → I → T → ℝ) (L : Ω → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hsub : ∀ i, HasSubgaussianMGF (X i) c μ) (hη : 0 ≤ η) (ht : 0 ≤ t)
    (level : (iIndepFun X μ ∧ envelope (Fintype.card I) r η c t ≤ α) ∨
      (Fintype.card I : ℝ) * pilotTail η c ≤ ((r : ℝ) + 1) * α)
    (shift : ∀ ω, (∑ z, ((a z - hist (x ω) z) + (hist (x ω) z - a z))) ≤ 2 * Δ)
    (clean : ∀ ω i, i ∈ univ \ badRows X η ω → edge ω i (x ω i) = true)
    (budget : ∀ ω, (∑ i ∈ univ \ badRows X η ω, cost ω i (x ω i)) ≤ k)
    (certificate : ∀ ω y, y ∈ worlds a Δ k r (edge ω) (cost ω) →
      L ω ≤ ∑ i, score ω i (y i)) :
    1 - α ≤ μ.real {ω | L ω ≤ ∑ i, score ω i (x ω i)} := by
  classical
  let bad : Set Ω := {ω | r < (badRows X η ω).card}
  have limit : μ.real bad ≤ α := by
    rcases level with ⟨hi, h⟩ | h
    · exact (pilot_count r hm hi hsub hη ht).trans h
    · have bound := (pilot_count_arbitrary r hm hsub hη).trans h
      exact le_of_mul_le_mul_left bound (by positivity : 0 < (r : ℝ) + 1)
  have bad_meas : MeasurableSet bad := by
    have eqbad : bad = {ω | (r : ℝ) < ∑ i, flag η (X i ω)} := by
      ext ω
      change r < (badRows X η ω).card ↔ _
      simp only [Set.mem_ofPred_eq, flag, Finset.sum_boole, badRows, Nat.cast_lt]
    rw [eqbad]
    exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ =>
      (flag_meas η).comp (hm i))
  have good : badᶜ ⊆ {ω | L ω ≤ ∑ i, score ω i (x ω i)} := by
    intro ω h
    apply certificate ω (x ω)
    apply (mem_worlds a hn Δ k r (edge ω) (cost ω) (x ω)).2
    exact ⟨shift ω, badRows X η ω, Nat.le_of_not_gt h, clean ω, budget ω⟩
  have h := measureReal_mono (μ := μ) good
  rw [probReal_compl_eq_one_sub bad_meas] at h
  linarith
end Confidence

#print axioms multiplicity_identity
#print axioms hist_mass
#print axioms shift_iff
#print axioms trim_exact
#print axioms clean_iff
#print axioms mem_worlds
#print axioms sharp_drop
#print axioms shifted_sharp_drop
#print axioms split_edit_budget
#print axioms sharp_free_edits
#print axioms two_sided
#print axioms flag_mgf
#print axioms pilot_count_arbitrary
#print axioms pilot_count
#print axioms gain_confidence
end M7.Shift
