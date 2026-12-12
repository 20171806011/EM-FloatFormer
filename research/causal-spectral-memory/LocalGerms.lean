import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Filter Finset
open scoped Topology
noncomputable section
namespace Spectral

variable {X E R : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommRing R] [IsNoetherianRing R]

/-- Real scalar germs at a point. Representatives need agree only eventually. -/
structure LocalModel (R : Type) [CommRing R] (p : X) (V : X → E →L[ℝ] ℝ) where
  rep : R → X → ℝ
  zero : ∀ᶠ x in 𝓝 p, rep 0 x = 0
  add : ∀ i j, ∀ᶠ x in 𝓝 p, rep (i+j) x = rep i x + rep j x
  mul : ∀ i j, ∀ᶠ x in 𝓝 p, rep (i*j) x = rep i x * rep j x
  bounded : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, |rep i x| ≤ C
  germ : E → R
  test : ∀ c, ∀ᶠ x in 𝓝 p, rep (germ c) x = V x c

def Dominated (p : X) (f m : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, |f x| ≤ C * m x

variable {p : X} {V : X → E →L[ℝ] ℝ}

omit [IsNoetherianRing R] in
theorem span_domination (L : LocalModel R p V) (m : X → ℝ) (s : Set R)
    (hs : ∀ i ∈ s, Dominated p (L.rep i) m) (i : R) (hi : i ∈ Submodule.span R s) :
    Dominated p (L.rep i) m := by
  induction hi using Submodule.span_induction with
  | mem i h => exact hs i h
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [L.zero] with x hx
    simp [hx]
  | add i j _ _ ih jh =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, k⟩ := jh
    refine ⟨a+b, add_nonneg ha hb, ?_⟩
    filter_upwards [h, k, L.add i j] with x hx kx he
    rw [he, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hx kx)
  | smul a i _ ih =>
    obtain ⟨b, hb, h⟩ := ih
    obtain ⟨c, hc, k⟩ := L.bounded a
    refine ⟨c*b, mul_nonneg hc hb, ?_⟩
    filter_upwards [h, k, L.mul a i] with x hx kx he
    rw [smul_eq_mul, he, abs_mul, mul_assoc]
    exact mul_le_mul kx hx (abs_nonneg _) hc

theorem finite_generators (L : LocalModel R p V) :
    ∃ s : Finset E, ∀ c, Dominated p (fun x => V x c)
      (fun x => ∑ i ∈ s, |V x i|) := by
  classical
  obtain ⟨t, ht, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range L.germ)).mp
      (IsNoetherian.noetherian _)
  have hchoose : ∀ i : R, ∃ e : E, i ∈ t → L.germ e = i := by
    intro i
    by_cases h : i ∈ t
    · obtain ⟨e, he'⟩ := ht h
      exact ⟨e, fun _ => he'⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose d hd using hchoose
  refine ⟨t.image d, ?_⟩
  intro c
  have hc : L.germ c ∈ Submodule.span R (↑t : Set R) := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self _)
  let m := fun x => ∑ i ∈ t.image d, |V x i|
  have hs : ∀ i ∈ (↑t : Set R), Dominated p (L.rep i) m := by
    intro i hi
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [L.test (d i)] with x hx
    rw [hd i hi] at hx
    rw [hx, one_mul]
    exact Finset.single_le_sum (f := fun e => |V x e|)
      (fun _ _ => abs_nonneg _) (Finset.mem_image_of_mem d hi)
  obtain ⟨b, hb, hk⟩ := span_domination L m _ hs (L.germ c) hc
  refine ⟨b, hb, ?_⟩
  filter_upwards [hk, L.test c] with x hx h
  rw [h] at hx
  exact hx

theorem uniform_neighborhood [CompleteSpace E] {m : X → ℝ} (hm : ∀ x, 0 ≤ m x)
    (h : ∀ c, Dominated p (fun x => V x c) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ c : E, ‖c‖ ≤ 1 → |V x c| ≤ C*m x := by
  let S : ℕ → Set E := fun n => {c | ∀ x, dist x p < 1/((n:ℝ)+1) →
      |V x c| ≤ ((n:ℝ)+1) * m x}
  have hc : ∀ n, IsClosed (S n) := by
    intro n
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      isClosed_le (V x).continuous.abs continuous_const))
  have hu : ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    obtain ⟨a, _, ha⟩ := h c
    obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp ha
    obtain ⟨n, hn⟩ := exists_nat_gt (max a (1/d))
    obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    intro x hx
    have hl : 1 / ((n:ℝ)+1) < d := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < n+1)]
      rw [div_lt_iff₀ hd] at hn₂
      nlinarith
    exact (hs (Metric.mem_ball.mpr (hx.trans hl))).trans
      (mul_le_mul_of_nonneg_right (by linarith : a ≤ (n:ℝ)+1) (hm x))
  obtain ⟨n, c₀, hc₀⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc₀)
  let t := d/2
  have ht : 0 < t := half_pos hd
  refine ⟨(2*((n:ℝ)+1))/t, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p (show 0 < 1/((n:ℝ)+1) by positivity)] with x hx
  intro c hnorm
  have hb : c₀ + t • c ∈ Metric.ball c₀ d := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le hnorm).trans_lt (half_lt_self hd)
  have h1 := hs hb x (Metric.mem_ball.mp hx)
  have h2 := (interior_subset hc₀) x (Metric.mem_ball.mp hx)
  rw [map_add, map_smul, smul_eq_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  have ht' := abs_sub (V x c₀ + t * V x c) (V x c₀)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht] at ht'
  linarith

theorem local_norming [CompleteSpace E] (L : LocalModel R p V) :
    ∃ s : Finset E, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x in 𝓝 p, ∀ c : E, ‖c‖ ≤ 1 → |V x c| ≤ C*(∑ i ∈ s, |V x i|) := by
  obtain ⟨s, hs⟩ := finite_generators L
  exact ⟨s, uniform_neighborhood (fun x => sum_nonneg (fun _ _ => abs_nonneg _)) hs⟩

theorem compact_norming [CompleteSpace E] [CompactSpace X] (models : ∀ p, LocalModel R p V) :
    ∃ s : Finset E, ∃ C : ℝ, 0 < C ∧ ∀ x, ‖V x‖ ≤ C*(∑ i ∈ s, |V x i|) := by
  classical
  choose s C hC h using fun p => local_norming (models p)
  let U : X → Set X := fun p =>
    {x | ∀ c : E, ‖c‖ ≤ 1 → |V x c| ≤ C p * (∑ i ∈ s p, |V x i|)}
  obtain ⟨J, hJ⟩ := CompactSpace.elim_nhds_subcover U h
  have hC₀ : 0 ≤ ∑ p ∈ J, C p := sum_nonneg (fun p _ => (hC p).le)
  refine ⟨J.biUnion s, (∑ p ∈ J, C p) + 1, by linarith, ?_⟩
  intro x
  have hx : x ∈ ⋃ p ∈ J, U p := by rw [hJ]; exact Set.mem_univ _
  obtain ⟨p, hp, hu⟩ := Set.mem_iUnion₂.mp hx
  have hs : s p ⊆ J.biUnion s := fun i hi => mem_biUnion.mpr ⟨p, hp, hi⟩
  have hcp : C p ≤ (∑ p ∈ J, C p) + 1 :=
    (single_le_sum (f := C) (fun q _ => (hC q).le) hp).trans (by linarith)
  have hloc : ‖V x‖ ≤ C p * (∑ i ∈ s p, |V x i|) :=
    ContinuousLinearMap.opNorm_le_of_unit_norm
      (mul_nonneg (hC p).le (sum_nonneg (fun _ _ => abs_nonneg _)))
      (fun c hc => by rw [Real.norm_eq_abs]; exact hu c hc.le)
  exact hloc.trans (mul_le_mul hcp
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by linarith))

end Spectral

#print axioms Spectral.span_domination
#print axioms Spectral.finite_generators
#print axioms Spectral.uniform_neighborhood
#print axioms Spectral.local_norming
#print axioms Spectral.compact_norming
