import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Selected algebraic and risk-transfer kernels for the single-read A2 model. -/

namespace A2Frontier

open MeasureTheory
open scoped BigOperators

/-- The endpoint estimator and its original action are reused for a nearby query. -/
theorem cluster_mse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e f : Ω → ℝ) {r t u : ℝ}
    (hbound : ∀ x, |(t-u) * f x| ≤ r/2)
    (he : Integrable (fun x => (e x)^2) μ)
    (ht : Integrable (fun x => (e x + (t-u)*f x)^2) μ)
    (hmse : ∫ x, (e x)^2 ∂μ ≤ r^2/4) :
    ∫ x, (e x + (t-u)*f x)^2 ∂μ ≤ r^2 := by
  have hdom (x : Ω) : (e x + (t-u)*f x)^2 ≤ 2*(e x)^2 + r^2/2 := by
    have hs := sq_le_sq' (abs_le.mp (hbound x)).1 (abs_le.mp (hbound x)).2
    nlinarith [sq_nonneg (e x - (t-u)*f x)]
  have hi := integral_mono ht ((he.const_mul 2).add (integrable_const (r^2/2))) hdom
  simp only [Pi.add_apply] at hi
  rw [integral_add (he.const_mul 2) (integrable_const (r^2/2)), integral_const_mul,
    integral_const] at hi
  simp only [probReal_univ, one_smul] at hi
  linarith

/-- Action t and a local anchor-dependent output gain d. -/
theorem tangent_read {d t s v z d₀ rem q σ g : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t ∈ Set.Icc (0 : ℝ) 1 ∧
    (q + d*(v-t*s+σ*g) - t*d₀) - (z-t*(d*s+d₀+rem)) =
      (q-(z-d*v)) + t*rem + d*σ*g := by
  exact ⟨⟨ht₀, ht₁⟩, by ring⟩

/-- Condition on the source state to supply the zero mixed moment. -/
theorem centered_mse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (bias amplifiedNoise : Ω → ℝ) {v w : ℝ}
    (hb : Integrable (fun x => (bias x)^2) μ)
    (hn : Integrable (fun x => (amplifiedNoise x)^2) μ)
    (hm : Integrable (fun x => bias x * amplifiedNoise x) μ)
    (h0 : ∫ x, bias x * amplifiedNoise x ∂μ = 0)
    (hv : ∫ x, (bias x)^2 ∂μ ≤ v) (hw : ∫ x, (amplifiedNoise x)^2 ∂μ ≤ w) :
    ∫ x, (bias x + amplifiedNoise x)^2 ∂μ ≤ v+w := by
  have hfun : (fun x => (bias x + amplifiedNoise x)^2) =
      (fun x => ((bias x)^2 + 2*(bias x * amplifiedNoise x)) + (amplifiedNoise x)^2) := by
    funext x; ring
  have hbm : Integrable (fun x => (bias x)^2 + 2*(bias x*amplifiedNoise x)) μ :=
    hb.add (hm.const_mul 2)
  rw [hfun, integral_add hbm hn,
    integral_add hb (hm.const_mul 2), integral_const_mul, h0]
  linarith

theorem strict_ray_budget {κ A r : ℝ} (h : κ^2 * A < 1) (hr : 0 < r) :
    0 < (1-κ^2*A)*r^2 ∧ ((1-κ^2*A)*r^2) + (κ*r)^2*A = r^2 := by
  exact ⟨mul_pos (sub_pos.mpr h) (sq_pos_of_pos hr), by ring⟩

/-- Two approximate lines through two common points constrain the product of
their slope separation and the horizontal separation of the common points. -/
theorem thick_line_multiplicity {x x' y y' m m' b b' e : ℝ}
    (h₁ : |m*x+b-y| ≤ e) (h₂ : |m'*x+b'-y| ≤ e)
    (h₃ : |m*x'+b-y'| ≤ e) (h₄ : |m'*x'+b'-y'| ≤ e) :
    |(m-m')*(x-x')| ≤ 4*e := by
  obtain ⟨h₁a,h₁b⟩ := abs_le.mp h₁
  obtain ⟨h₂a,h₂b⟩ := abs_le.mp h₂
  obtain ⟨h₃a,h₃b⟩ := abs_le.mp h₃
  obtain ⟨h₄a,h₄b⟩ := abs_le.mp h₄
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁a,h₁b,h₂a,h₂b,h₃a,h₃b,h₄a,h₄b]

/-- Exact exponential-to-line change of variables for curved target projections. -/
theorem exponential_chart {θ U V f g : ℝ} (hθ : θ ≠ 0) :
    (g/θ-V) - ((f/θ-U) - Real.exp U * Real.exp (-V)) =
      -(f-g-θ*((U-V)+Real.exp (U-V))) / θ := by
  have he : Real.exp (U-V) = Real.exp U * Real.exp (-V) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [he]
  field_simp [hθ]; ring

/-- Product bound on row-rank distance k and column-rank distance l for two
common columns. N is the number of sensor bins in the block. -/
theorem common_column_bound {m m' x x' c k l N e : ℝ}
    (hc : 0 ≤ c) (hl : 0 ≤ l) (hN : 0 < N)
    (hsl : c*k/N ≤ |m-m'|) (hcol : c*l/N ≤ |x-x'|)
    (hpair : |(m-m')*(x-x')| ≤ 4*e/N) :
    c^2*k*l ≤ 4*e*N := by
  have hprod := mul_le_mul hsl hcol (show 0 ≤ c*l/N by positivity) (abs_nonneg _)
  rw [abs_mul] at hpair
  calc c^2*k*l = ((c*k/N)*(c*l/N))*N^2 := by field_simp [hN.ne']
       _ ≤ (4*e/N)*N^2 := mul_le_mul_of_nonneg_right (hprod.trans hpair) (sq_nonneg N)
       _ = 4*e*N := by field_simp [hN.ne']

/-- Lower bound on query separation controls the spatial diameter of a collision. -/
theorem two_query_bin {θ P s₁ s₂ F₁ F₂ C r : ℝ} (hP : 0 ≤ P)
    (hsep : 1 ≤ P*|θ|) (hF : |s₁-s₂| ≤ |F₁-F₂|)
    (hpair : |θ| * |F₁-F₂| ≤ 2*C*r) : |s₁-s₂| ≤ 2*C*r*P := by
  calc |s₁-s₂| ≤ |F₁-F₂| := hF
       _ ≤ (P*|θ|)*|F₁-F₂| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hsep (abs_nonneg (F₁-F₂))
       _ = (|θ| * |F₁-F₂|)*P := by ring
       _ ≤ (2*C*r)*P := mul_le_mul_of_nonneg_right hpair hP

/-- Scalar last step of the mass-culling proof. The mesh loss is xi.
The hypotheses are exactly the pair test and the chosen width h*u. -/
theorem crowding_converse {H D p r h u A c κ η ξ : ℝ}
    (hH : 0 ≤ H) (hp : 0 < p) (hr : 0 < r)
    (hmesh : ξ ≤ η*p^2) (hwidth : h*u=c*κ*r)
    (hpair : H*D^2*u^2*(p^2-ξ)*A^2*h^2 ≤ 24*r^2*p^2) :
    H*D^2*c^2*κ^2*A^2*(1-η) ≤ 24 := by
  have hnon : 0 ≤ H*D^2*u^2*A^2*h^2 := by positivity
  have hm := mul_le_mul_of_nonneg_left (show p^2*(1-η) ≤ p^2-ξ by nlinarith) hnon
  have hscaled : (H*D^2*c^2*κ^2*A^2*(1-η))*(r^2*p^2) ≤ 24*(r^2*p^2) := by
    calc (H*D^2*c^2*κ^2*A^2*(1-η))*(r^2*p^2)
        = H*D^2*(c*κ*r)^2*A^2*(p^2*(1-η)) := by ring
      _ = H*D^2*u^2*A^2*h^2*(p^2*(1-η)) := by rw [← hwidth]; ring
      _ ≤ H*D^2*u^2*A^2*h^2*(p^2-ξ) := hm
      _ = H*D^2*u^2*(p^2-ξ)*A^2*h^2 := by ring
      _ ≤ 24*r^2*p^2 := hpair
      _ = 24*(r^2*p^2) := by ring
  exact le_of_mul_le_mul_right hscaled (mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hp))


/-- Closed integer-lattice second moment about an arbitrary center. -/
theorem grid_square_sum (n : ℕ) (center : ℝ) :
    12 * (∑ i ∈ Finset.range n, ((i : ℝ)-center)^2) =
      (n : ℝ)*((n : ℝ)^2-1) + 3*(n : ℝ)*(2*center-((n : ℝ)-1))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Unit spacing of neighboring ranks propagates to every pair on a finite grid. -/
theorem rank_gap {f : ℕ → ℝ} {n : ℕ} (h : ∀ i, i+1 < n → 1 ≤ f (i+1)-f i) :
    ∀ i < n, ∀ j < n, |(i:ℝ)-(j:ℝ)| ≤ |f i-f j| := by
  have hdir : ∀ j i, i ≤ j → j < n → (j:ℝ)-(i:ℝ) ≤ f j-f i := by
    intro j
    induction j with
    | zero =>
      intro i hi _
      have hz : i = 0 := by omega
      simp [hz]
    | succ j ih =>
      intro i hij hj
      by_cases heq : i = j + 1
      · subst i; simp
      · have hprev := ih i (by omega) (by omega)
        have hnext := h j hj
        push_cast
        linarith
  intro i hi j hj
  rcases le_total i j with hij | hji
  · have hnat : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    have hdiff := hdir j i hij hj
    rw [abs_of_nonpos (by linarith : (i:ℝ)-(j:ℝ) ≤ 0),
      abs_of_nonpos (by linarith : f i-f j ≤ 0)]
    linarith
  · have hnat : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast hji
    have hdiff := hdir i j hji hi
    rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)-(j:ℝ)),
      abs_of_nonneg (by linarith : 0 ≤ f i-f j)]
    exact hdiff

/-- Pairing symmetric ranks gives the discrete bathtub lower bound with
sharp 1/12 constant, for every center. The spacing premise is supplied by
an increasing enumeration of the selected integer mesh points. -/
theorem spaced_grid_variance (n : ℕ) (f : ℕ → ℝ) (center : ℝ)
    (hgap : ∀ i < n, ∀ j < n, |(i : ℝ)-(j : ℝ)| ≤ |f i-f j|) :
    (n : ℝ)*((n : ℝ)^2-1) ≤ 12 * ∑ i ∈ Finset.range n, (f i-center)^2 := by
  by_cases hn : n=0
  · simp [hn]
  have hp : ∀ i ∈ Finset.range n,
      2*((i : ℝ)-((n : ℝ)-1)/2)^2 ≤ (f i-center)^2+(f (n-1-i)-center)^2 := by
    intro i hi
    have hin := Finset.mem_range.mp hi
    have hji : n-1-i < n := by omega
    have hre : ((n-1-i : ℕ) : ℝ) = (n:ℝ)-1-(i:ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hgap i hin (n-1-i) hji) 2
    rw [sq_abs, sq_abs, hre] at hsq
    nlinarith only [hsq, sq_nonneg (f i+f (n-1-i)-2*center)]
  have hs := Finset.sum_le_sum hp
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun j => (f j-center)^2) n] at hs
  have hid := grid_square_sum n (((n:ℝ)-1)/2)
  have zero_shift : 2*(((n:ℝ)-1)/2) - ((n:ℝ)-1) = 0 := by ring
  rw [zero_shift] at hid
  linarith

end A2Frontier

#print axioms A2Frontier.cluster_mse
#print axioms A2Frontier.tangent_read
#print axioms A2Frontier.centered_mse
#print axioms A2Frontier.strict_ray_budget
#print axioms A2Frontier.thick_line_multiplicity
#print axioms A2Frontier.exponential_chart
#print axioms A2Frontier.common_column_bound
#print axioms A2Frontier.two_query_bin
#print axioms A2Frontier.crowding_converse

#print axioms A2Frontier.grid_square_sum
#print axioms A2Frontier.spaced_grid_variance

#print axioms A2Frontier.rank_gap
