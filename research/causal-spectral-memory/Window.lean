import LocalGerms
import Horizon

noncomputable section
open Finset
namespace Spectral

variable {X U Y E R : Type} [PseudoMetricSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : X → U → X} {g : X → Y} {V : X × X → E →L[ℝ] ℝ}

/-- Finite linear combinations of weighted word coordinates have this property. -/
def FiniteTest (F : X → U → X) (g : X → Y) (V : X × X → E →L[ℝ] ℝ) (c : E) :=
  ∃ n : ℕ, ∃ k : ℝ, 0 ≤ k ∧ ∀ x y b, 0 ≤ b → Short F g n x y b → |V (x,y) c| ≤ k*b

theorem approx_finite (hd : Dense {c | FiniteTest F g V c}) (c : E)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ k : ℝ, 0 ≤ k ∧
      ∀ x y b, 0 ≤ b → Short F g n x y b →
        |V (x,y) c| ≤ k*b + δ*‖V (x,y)‖ := by
  obtain ⟨e, hec, he⟩ := Metric.dense_iff.mp hd c δ hδ
  obtain ⟨n, k, hk, h⟩ := he
  refine ⟨n, k, hk, ?_⟩
  intro x y b hb hxy
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hec
  have htail := (V (x,y)).le_opNorm (c-e)
  rw [Real.norm_eq_abs, map_sub] at htail
  have hδ' := mul_le_mul_of_nonneg_left hec.le (norm_nonneg (V (x,y)))
  have htt := abs_add_le (V (x,y) e) (V (x,y) c - V (x,y) e)
  rw [add_sub_cancel] at htt
  linarith [h x y b hb hxy]

theorem finite_sum_control (hd : Dense {c | FiniteTest F g V c}) (s : Finset E)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ k : ℝ, 0 ≤ k ∧
      ∀ x y b, 0 ≤ b → Short F g n x y b →
        ∑ i ∈ s, |V (x,y) i| ≤ k*b + δ*‖V (x,y)‖ := by
  classical
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    refine ⟨0,0,le_rfl,?_⟩
    intro x y b _ _
    simp only [sum_empty, zero_mul, zero_add]
    exact mul_nonneg hδ.le (norm_nonneg _)
  | @insert i s hi ih =>
    obtain ⟨n, k, hk, h⟩ := ih (δ/2) (half_pos hδ)
    obtain ⟨m, l, hl, h'⟩ := approx_finite hd i (δ/2) (half_pos hδ)
    refine ⟨max n m, l+k, add_nonneg hl hk, ?_⟩
    intro x y b hb hxy
    have hn : Short F g n x y b := fun w hw => hxy w (hw.trans (le_max_left n m))
    have hm : Short F g m x y b := fun w hw => hxy w (hw.trans (le_max_right n m))
    rw [sum_insert hi]
    linarith [h x y b hb hn, h' x y b hb hm]

variable [MetricSpace X] [CompactSpace X] [CompleteSpace E] [CommRing R] [IsNoetherianRing R]

theorem observability (models : ∀ p, LocalModel R p V) (hd : Dense {c | FiniteTest F g V c}) :
    ∃ n : ℕ, ∃ k : ℝ, 0 ≤ k ∧
      ∀ x y b, 0 ≤ b → Short F g n x y b → ‖V (x,y)‖ ≤ k*b := by
  obtain ⟨s, C, hC, h⟩ := compact_norming models
  obtain ⟨n, k, hk, hs⟩ := finite_sum_control hd s (1/(2*C)) (by positivity)
  refine ⟨n, 2*C*k, by positivity, ?_⟩
  intro x y b hb hxy
  have he : C*(1/(2*C)) = 1/2 := by
    rw [← mul_div_assoc, mul_one, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have ht := mul_le_mul_of_nonneg_left (hs x y b hb hxy) hC.le
  rw [mul_add, ← mul_assoc C (1/(2*C)), he] at ht
  linarith [h (x,y)]

theorem analytic_certificate (models : ∀ p, LocalModel R p V)
    (hd : Dense {c | FiniteTest F g V c}) {a β : ℝ} (ha : 1 < a) (hβ : a < β)
    (reads : ∀ x y w, β^(List.length w) *
      dist (g (advance F x w)) (g (advance F y w)) ≤ ‖V (x,y)‖) :
    ∃ N : ℕ, Certificate F g N a := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hβ₀ : 0 < β := ha₀.trans hβ
  obtain ⟨n, C, hC, h⟩ := observability models hd
  have hr : a/β < 1 := (div_lt_one hβ₀).mpr hβ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(C+1) by positivity) hr
  let N := max n m
  have hm' : (a/β)^(N+1) ≤ 1/(C+1) :=
    (pow_le_pow_of_le_one (by positivity) hr.le
      (show m ≤ N+1 by exact (le_max_right n m).trans (Nat.le_succ N))).trans hm.le
  have hsize := (le_div_iff₀ (show 0 < C+1 by positivity)).mp hm'
  have hn : 0 ≤ (a/β)^(N+1) := by positivity
  have hc : (a/β)^(N+1) * C ≤ 1 := by linarith
  refine ⟨N, ha, ?_⟩
  intro x y b hb hxy w hw
  have ht := reads x y w
  rw [hw] at ht
  have hp := ht.trans (h x y b hb (fun v hv => hxy v (hv.trans (le_max_left n m))))
  have hres := mul_le_mul_of_nonneg_left hp hn
  rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ a hβ₀.ne', ← mul_assoc] at hres
  exact hres.trans (mul_le_of_le_one_left hb hc)

end Spectral

#print axioms Spectral.approx_finite
#print axioms Spectral.finite_sum_control
#print axioms Spectral.observability
#print axioms Spectral.analytic_certificate
