import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Finite and real-variable kernels for the single-read estimates. -/

namespace A2Sharp

open scoped BigOperators

/-- The two endpoint tangent equations force a large common readout gain,
even when each equation is only satisfied to tolerance `e`. -/
theorem endpoint_gain_obstruction {d c b a₀ a₁ e : ℝ}
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : |b - c * a₀| ≤ e) (h₁ : |d - b + c * a₁| ≤ e) :
    |d| ≤ |c| + 2 * e := by
  have hw : |a₀ - a₁| ≤ 1 := abs_le.mpr ⟨by linarith [ha₀.1, ha₁.2],
    by linarith [ha₀.2, ha₁.1]⟩
  calc
    |d| = |((d - b + c * a₁) + (b - c * a₀)) + c * (a₀ - a₁)| := by ring_nf
    _ ≤ |(d - b + c * a₁) + (b - c * a₀)| + |c * (a₀ - a₁)| := abs_add_le _ _
    _ ≤ (e + e) + |c| * 1 := by
      rw [abs_mul]
      exact add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₀))
        (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    _ = _ := by ring

/-- Choosing the best constant on an interval of width h leaves an error
of at least half the endpoint spread of the uncancelled linear term. -/
theorem residual_width {c s h b e : ℝ} (h₀ : |c * s - b| ≤ e)
    (h₁ : |c * (s + h) - b| ≤ e) : |c * h| ≤ 2 * e := by
  calc
    |c * h| = |(c * (s + h) - b) - (c * s - b)| := by ring_nf
    _ ≤ |c * (s + h) - b| + |c * s - b| := abs_sub _ _
    _ ≤ 2 * e := by linarith

/-- In an enlarged sensor tile, quantitative query separation forces
the fine spatial diameter as soon as the noise scale exceeds the overlap loss. -/
theorem enlarged_tile_bootstrap {h u W B r : ℝ}
    (hsep : min u W ≤ h * u) (htest : h * u ≤ B * r)
    (hsmall : B * r < W) : u ≤ B * r := by
  obtain hu | hf := min_le_iff.mp (hsep.trans htest)
  · exact hu
  · linarith

/-- If an intermediate diameter is already below the fine sensor scale,
one can repeat the query test at a fixed width. -/
theorem fine_diameter_from_query {u f t₀ t₁ z c E : ℝ}
    (hc : 0 < c) (ht : c ≤ |t₁ - t₀|) (hu : u ≤ |f|)
    (h₀ : |z - t₀ * f| ≤ E) (h₁ : |z - t₁ * f| ≤ E) :
    u ≤ 2 * E / c := by
  apply (le_div_iff₀ hc).mpr
  calc
    u * c ≤ |f| * c := mul_le_mul_of_nonneg_right hu hc.le
    _ ≤ |f| * |t₁ - t₀| := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    _ = |(z - t₀ * f) - (z - t₁ * f)| := by rw [← abs_mul]; ring_nf
    _ ≤ |z - t₀ * f| + |z - t₁ * f| := abs_sub _ _
    _ ≤ 2 * E := by linarith

/-- Occupied tiles of dimensions H by W, area O(sqrt H), and mass
O(W r²) give the square-root H factor in the global count. -/
theorem occupancy_cancellation {N tiles H W r A B mass : ℝ}
    (hn : 0 ≤ N) (hh : 0 < H) (hB : 0 ≤ B)
    (harea : tiles * H * W ≤ A * Real.sqrt H)
    (hsum : mass ≤ N * tiles * (B * W * r^2)) :
    mass * Real.sqrt H ≤ N * A * B * r^2 := by
  have hroot := Real.sq_sqrt hh.le
  have hrootpos := Real.sqrt_pos.mpr hh
  apply le_of_mul_le_mul_right (a := Real.sqrt H) _ hrootpos
  calc
    mass * Real.sqrt H * Real.sqrt H = mass * H := by nlinarith only [congrArg (mass * ·) hroot]
    _ ≤ N * tiles * (B * W * r^2) * H := mul_le_mul_of_nonneg_right hsum hh.le
    _ = (N * B * r^2) * (tiles * H * W) := by ring
    _ ≤ (N * B * r^2) * (A * Real.sqrt H) :=
      mul_le_mul_of_nonneg_left harea (by positivity)
    _ = _ := by ring

/-- A pointwise lower bound on overlap, improved on the inner query set,
sums to the outer floor plus the additional inner contribution. -/
theorem nested_overlap_sum {ι : Type*} [DecidableEq ι] (I J : Finset ι)
    (hsub : J ⊆ I) (weight loss : ι → ℝ) {lo hi : ℝ}
    (houter : ∀ i ∈ I, lo ≤ weight i) (hinner : ∀ i ∈ J, hi ≤ weight i)
    (hpos : ∀ i ∈ I, 0 ≤ loss i) :
    lo * (∑ i ∈ I, loss i) + (hi - lo) * (∑ i ∈ J, loss i) ≤
      ∑ i ∈ I, weight i * loss i := by
  have split (f : ι → ℝ) :
      (∑ i ∈ I, f i) = (∑ i ∈ I \ J, f i) + ∑ i ∈ J, f i :=
    (Finset.sum_sdiff hsub).symm
  rw [split loss, split (fun i => weight i * loss i)]
  calc
    _ = lo * (∑ i ∈ I \ J, loss i) + hi * (∑ i ∈ J, loss i) := by ring
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply add_le_add <;> apply Finset.sum_le_sum
      · intro i hiS
        have hiI := (Finset.mem_sdiff.mp hiS).1
        exact mul_le_mul_of_nonneg_right (houter i hiI) (hpos i hiI)
      · intro i hiS
        exact mul_le_mul_of_nonneg_right (hinner i hiS) (hpos i (hsub hiS))

/-- A tangent minorant for the cubic variational profile, including the
positive surplus from the inner overlap layer. -/
theorem cubic_overlap_minorant {x s H q : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hH : 0 ≤ H) (hq : 2 * H * s^2 * (s - 1) ≤ q) :
    H * s^2 * (3 * x - 2) ≤ H * x^3 + q := by
  have hnon := mul_nonneg hH (mul_nonneg (sq_nonneg (x-s))
    (show 0 ≤ x + 2 * s by linarith))
  nlinarith only [hnon, hq]

/-- Ray inequality after linear local culling and the extra inner-layer
test. The profile variable drops out if its risk-side factor is positive. -/
theorem layer_ray_certificate {x s H q A K : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hK : 0 ≤ K) (hstrict : 0 < 3 * x - 2)
    (hq : 2 * H * s^2 * (s-1) ≤ q)
    (htest : K * A^3 * (H * x^3 + q) ≤ 24 * (3 * x - 2)) :
    K * A^3 * H * s^2 ≤ 24 := by
  apply le_of_mul_le_mul_right (a := 3 * x - 2) _ hstrict
  calc
    (K * A^3 * H * s^2) * (3 * x - 2) =
        (K * A^3) * (H * s^2 * (3*x - 2)) := by ring
    _ ≤ (K * A^3) * (H * x^3 + q) :=
      mul_le_mul_of_nonneg_left (cubic_overlap_minorant hx hs hH hq) (by positivity)
    _ ≤ 24 * (3 * x - 2) := htest

/-- The squared gain deficit is dominated by the positive oriented
derivative deficit for any difference of two legal actions. -/
theorem oriented_gain_deficit {b c d : ℝ} (hd : 0 ≤ d) (hb : |b| ≤ 1) :
    max 0 (d^2 - c^2) ≤ 2 * d * max 0 (d - b*c) := by
  have hp : b*c ≤ |c| := by
    calc
      b*c ≤ |b*c| := le_abs_self _
      _ = |b| * |c| := abs_mul _ _
      _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |c| := one_mul _
  apply max_le
  · exact mul_nonneg (by positivity) (le_max_left _ _)
  · have hbnd : d - |c| ≤ max 0 (d - b*c) :=
      (sub_le_sub_left hp d).trans (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hbnd (show 0 ≤ 2*d by positivity)
    nlinarith only [sq_nonneg (d - |c|), sq_abs c, hmul]

/-- A variance surplus bounded by a geometric mean gives the sharp
quadratic-discriminant obstruction at a supercritical noise level. -/
theorem surplus_obstruction {B e r K N : ℝ} (hr : 0 < r)
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (h : B + 2 * e * r^2 ≤ K * r^2 * Real.sqrt (N * B)) :
    8 * e ≤ K^2 * N * r^2 := by
  rw [Real.sqrt_mul hN B] at h
  have hsq := sq_nonneg (K * r^2 * Real.sqrt N - 2 * Real.sqrt B)
  have hNroot := Real.sq_sqrt hN
  have hBroot := Real.sq_sqrt hB
  have hcalc : 8 * e * r^2 ≤ K^2 * r^4 * N := by
    calc
      _ ≤ 4 * (K * r^2 * (Real.sqrt N * Real.sqrt B) - B) := by nlinarith only [h]
      _ ≤ K^2 * r^4 * N := by
        rw [← hNroot, ← hBroot]
        rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]
        nlinarith only [hsq]
  apply le_of_mul_le_mul_right (a := r^2) _ (sq_pos_of_pos hr)
  nlinarith only [hcalc]

/-- At equality the geometric-mean bound on the squared bias becomes
a bound linear in the number of messages. -/
theorem critical_bias_bound {B K r N : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B)
    (h : B ≤ K * r^2 * Real.sqrt (N * B)) : B ≤ K^2 * N * r^4 := by
  by_cases hz : B = 0
  · rw [hz]; positivity
  have hbpos := lt_of_le_of_ne hB (Ne.symm hz)
  have hsq := pow_le_pow_left₀ hB h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hN hB)] at hsq
  apply le_of_mul_le_mul_right (a := B) _ hbpos
  nlinarith only [hsq]

/-- Discrete summation by parts converts cumulative third moments of
nested intervals to the sum over overlap layers, keeping both endpoints. -/
theorem overlap_summation_by_parts (weight mass : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), weight (j+1) * (mass (j+1) - mass j)) =
      weight (n+1) * mass (n+1) - weight 1 * mass 0 +
      ∑ j ∈ Finset.range n, (weight (j+1) - weight (j+2)) * mass (j+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- The maximum of x minus a positive cubic is attained at the unique
positive solution of the tangent equation. -/
theorem cubic_peak {x s C : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hpeak : 3 * C * s^2 = 1) : x - C * x^3 ≤ 2 * s / 3 := by
  have hrest := mul_nonneg hC (mul_nonneg (sq_nonneg (x-s))
    (show 0 ≤ x + 2*s by linarith))
  nlinarith only [hrest, congrArg (· * x) hpeak, congrArg (· * s) hpeak]

open MeasureTheory

/-- The projection of the normalized measurement noise onto the oracle
information is the score. Orthogonality of the residual supplies the MSE
floor for every oracle-measurable reconstruction. -/
theorem oracle_residual_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g score est : Ω → ℝ)
    (hb : Integrable (fun x => (est x - score x)^2) μ)
    (hc : Integrable (fun x => (g x)^2) μ)
    (hd : Integrable (fun x => (score x)^2) μ)
    (he : Integrable (fun x => (est x - score x) * (g x - score x)) μ)
    (hf : Integrable (fun x => score x * (g x - score x)) μ)
    (hunit : ∫ x, (g x)^2 ∂μ = 1)
    (hest : ∫ x, (est x - score x) * (g x - score x) ∂μ = 0)
    (hscore : ∫ x, score x * (g x - score x) ∂μ = 0) :
    1 - (∫ x, (score x)^2 ∂μ) ≤ ∫ x, (est x - g x)^2 ∂μ := by
  have hpoint : (fun x => (est x - g x)^2) = (fun x =>
      (((est x - score x)^2 + (g x)^2) - (score x)^2) -
      2 * ((est x - score x) * (g x - score x) + score x * (g x - score x))) := by
    funext x; ring
  have hnum := integral_nonneg (μ := μ) (fun x => sq_nonneg (est x - score x))
  have hab : Integrable (fun x => (est x - score x)^2 + (g x)^2) μ := hb.add hc
  have habc : Integrable (fun x => ((est x - score x)^2 + (g x)^2) - (score x)^2) μ :=
    hab.sub hd
  have hm : Integrable (fun x => 2 * ((est x - score x) * (g x - score x) +
      score x * (g x - score x))) μ := (he.add hf).const_mul 2
  rw [hpoint, integral_sub habc hm, integral_sub hab hd, integral_add hb hc, integral_const_mul,
    integral_add he hf, hunit, hest, hscore]
  linarith

/-- Lifting a rounded height modulo K and a rounded source coordinate
modulo PK changes every uniform-grid target by an integer multiple of K steps. -/
theorem grid_residue_lift {P K j u z a b : ℤ} (hp : P ≠ 0) (step : ℝ) :
    step * ((z + K*a : ℤ) - (j : ℝ) / (P : ℝ) * (u + P*K*b : ℤ)) =
      step * ((z : ℝ) - (j : ℝ) / (P : ℝ) * (u : ℝ)) +
      (step * (K : ℝ)) * (a-j*b : ℤ) := by
  have hreal : (P : ℝ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp [hreal]
  ring

end A2Sharp

#print axioms A2Sharp.endpoint_gain_obstruction
#print axioms A2Sharp.residual_width
#print axioms A2Sharp.enlarged_tile_bootstrap
#print axioms A2Sharp.fine_diameter_from_query
#print axioms A2Sharp.occupancy_cancellation
#print axioms A2Sharp.nested_overlap_sum
#print axioms A2Sharp.cubic_overlap_minorant
#print axioms A2Sharp.layer_ray_certificate
#print axioms A2Sharp.oriented_gain_deficit
#print axioms A2Sharp.surplus_obstruction
#print axioms A2Sharp.critical_bias_bound
#print axioms A2Sharp.overlap_summation_by_parts
#print axioms A2Sharp.cubic_peak
#print axioms A2Sharp.oracle_residual_floor
#print axioms A2Sharp.grid_residue_lift
