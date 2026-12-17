import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Algebraic, finite, and variational kernels for the growing-query problem. -/

namespace M3GridFrontier

open scoped BigOperators

/-- Error budget when the query is replaced by a nearby representative and
the known horizontal anchor is used to correct the target. -/
theorem centered_query_transfer {z u anchor t q read E h δ : ℝ}
    (he : |read - (z - q * u)| ≤ E) (hu : |u - anchor| ≤ h)
    (ht : |t - q| ≤ δ) :
    |read - (t - q) * anchor - (z - t * u)| ≤ E + δ * h := by
  calc
    _ = |(read - (z - q * u)) + (t - q) * (u - anchor)| := by ring_nf
    _ ≤ |read - (z - q * u)| + |(t - q) * (u - anchor)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add he (mul_le_mul ht hu (abs_nonneg _) ((abs_nonneg _).trans ht))

/-- Centering the wrap index makes the error from replacing qt by an integer
proportional to its distance from that integer and the remaining wrap range. -/
theorem centered_wrap_drift {q t b k l j z u K D : ℝ} (hb : 0 ≤ b)
    (hk : |k - l| ≤ K) (hj : |q * t - j| ≤ D) :
    |(z - t * (u + q * b * k)) -
      (z - t * (u + q * b * l) - b * j * (k-l))| ≤ b * D * K := by
  calc
    _ = |-(b * (q*t-j) * (k-l))| := by ring_nf
    _ = b * |q*t-j| * |k-l| := by rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hb]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hj hb) hk
      (abs_nonneg _) (mul_nonneg hb ((abs_nonneg _).trans hj))

/-- A wrong lift differing by a nonzero integer period loses strictly to
the correct lift whenever the coarse predictor is within half a period. -/
theorem guarded_lift_unique {x u B : ℝ} (k : ℤ) (hk : k ≠ 0) (h : |x-u| < B/2) :
    |x-u| < |x - (u + B * k)| := by
  have hb : 0 ≤ B := by linarith [abs_nonneg (x-u)]
  have habs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hz : (1 : ℤ) ≤ |k| := by
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · rw [abs_of_neg hneg]; omega
      · rw [abs_of_pos hpos]; omega
    exact_mod_cast hz
  have low : B ≤ |B * (k : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hb]; nlinarith only [mul_le_mul_of_nonneg_left habs hb]
  have tri : |B * (k : ℝ)| ≤ |x-u| + |x-(u+B*k)| := by
    calc
      _ = |(x-u) - (x-(u+B*k))| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

/-- A second sensor bin bounds horizontal variation, with its action
difference as divisor and both bin diameters in the numerator. -/
theorem conditional_sensor_diameter {a b s s' v v' d h k : ℝ}
    (hd : 0 < d) (ha : d ≤ |b-a|)
    (h₀ : |(v-a*s) - (v'-a*s')| ≤ h)
    (h₁ : |(v-b*s) - (v'-b*s')| ≤ k) :
    |s-s'| ≤ (h+k)/d := by
  apply (le_div_iff₀ hd).mpr
  calc
    |s-s'| * d ≤ |s-s'| * |b-a| := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = |((v-a*s)-(v'-a*s')) - ((v-b*s)-(v'-b*s'))| := by rw [← abs_mul]; ring_nf
    _ ≤ |(v-a*s)-(v'-a*s')| + |(v-b*s)-(v'-b*s')| := abs_sub _ _
    _ ≤ _ := add_le_add h₀ h₁

/-- The third sensor mean ranges over a window equal to the row diameter
plus the product of horizontal range and action separation. -/
theorem third_sensor_window {w w' s s' a b h H : ℝ} (hw : |w-w'| ≤ h)
    (hs : |s-s'| ≤ H) :
    |(w-(b-a)*s) - (w'-(b-a)*s')| ≤ h + |b-a| * H := by
  calc
    _ = |(w-w') - (b-a)*(s-s')| := by ring_nf
    _ ≤ |w-w'| + |(b-a)*(s-s')| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add hw (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

/-- Exact minimax residual of three reported scalars against a free affine
target. The endpoint corrections can share the same sign and magnitude. -/
theorem three_query_compatibility {y₀ y₁ y₂ θ E : ℝ}
    (hl : 0 ≤ θ) (hr : θ ≤ 1) :
    (∃ l u : ℝ, |l-y₀| ≤ E ∧ |u-y₂| ≤ E ∧ |(1-θ)*l+θ*u-y₁| ≤ E) ↔
    |y₁ - ((1-θ)*y₀+θ*y₂)| ≤ 2*E := by
  constructor
  · rintro ⟨l,u,h₀,h₂,h₁⟩
    calc
      _ = |((1-θ)*(l-y₀) + θ*(u-y₂)) - ((1-θ)*l+θ*u-y₁)| := by ring_nf
      _ ≤ |(1-θ)*(l-y₀) + θ*(u-y₂)| + |(1-θ)*l+θ*u-y₁| := abs_sub _ _
      _ ≤ (|(1-θ)*(l-y₀)| + |θ*(u-y₂)|) + E :=
        add_le_add (abs_add_le _ _) h₁
      _ ≤ ((1-θ)*E + θ*E) + E := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg hl]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr))
          (mul_le_mul_of_nonneg_left h₂ hl)) le_rfl
      _ = _ := by ring
  · intro h
    let e := (y₁ - ((1-θ)*y₀ + θ*y₂))/2
    have he : |e| ≤ E := by dsimp [e]; rw [abs_div]; norm_num; linarith
    refine ⟨y₀+e,y₂+e,?_,?_,?_⟩
    · simpa using he
    · simpa using he
    · have hid : (1-θ)*(y₀+e) + θ*(y₂+e) - y₁ = -e := by dsimp [e]; ring
      rw [hid, abs_neg]; exact he

/-- Energy of all common-good query differences splits into a squared
intercept error and a slope error weighted by the query variance. -/
theorem query_energy_decomposition {ι : Type*} (I : Finset ι)
    (w t : ι → ℝ) (c z u : ℝ) (hc : ∑ i ∈ I, w i * (t i-c) = 0) :
    ∑ i ∈ I, w i * (z-t i*u)^2 =
    (∑ i ∈ I, w i) * (z-c*u)^2 + (∑ i ∈ I, w i*(t i-c)^2)*u^2 := by
  have hexp : ∀ i : ι, w i * (z-t i*u)^2 =
      (w i*(z-c*u)^2 + (w i*(t i-c)^2)*u^2) -
        (w i*(t i-c))*(2*u*(z-c*u)) := by intro i; ring
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, hc, zero_mul, sub_zero]

/-- An all-query quadratic error test controls the slope whenever the
retained queries have positive spread; its intercept incurs no loss. -/
theorem query_energy_converse {ι : Type*} (I : Finset ι) (w t : ι → ℝ)
    (c z u E V : ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∑ i ∈ I, w i * (t i-c) = 0)
    (hv : V ≤ ∑ i ∈ I, w i*(t i-c)^2)
    (he : ∀ i ∈ I, (z-t i*u)^2 ≤ E) :
    V*u^2 ≤ (∑ i ∈ I, w i)*E := by
  calc
    _ ≤ (∑ i ∈ I, w i*(t i-c)^2)*u^2 := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ ≤ ∑ i ∈ I, w i * (z-t i*u)^2 := by
      rw [query_energy_decomposition I w t c z u hc]
      exact le_add_of_nonneg_left (mul_nonneg (Finset.sum_nonneg hw) (sq_nonneg _))
    _ ≤ ∑ i ∈ I, w i * E := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
    _ = _ := (Finset.sum_mul ..).symm

/-- An approximately integral arithmetic progression with errors strictly
below 1/3 has constant integer increments. At x=q/P this forces divisibility
of q by P, by evaluating the endpoint. -/
theorem uniform_denominator_rigidity (P : ℕ) (x : ℝ) (k : ℕ → ℤ) (h₀ : k 0 = 0)
    (hs : ∀ j ≤ P, |(j:ℝ)*x-(k j:ℝ)| < 1/3) :
    ∀ j ≤ P, k j = (j:ℤ)*k 1 := by
  intro j hj
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    have hcur := abs_lt.mp (hs j (by omega))
    have hnext := abs_lt.mp (hs (j+1) hj)
    have hone := abs_lt.mp (hs 1 (by omega))
    simp only [Nat.cast_one, one_mul] at hone
    simp only [Nat.cast_add, Nat.cast_one] at hnext
    have hr : |((k (j+1)-k j-k 1:ℤ):ℝ)| < 1 := by
      push_cast
      apply abs_lt.mpr
      constructor <;> linarith [hcur.1,hcur.2,hnext.1,hnext.2,hone.1,hone.2]
    have hi : |k (j+1)-k j-k 1| < (1:ℤ) := by exact_mod_cast hr
    have hstep := abs_lt.mp hi
    have heq : k (j+1) = k j + k 1 := by omega
    rw [heq, ih (by omega), Nat.cast_succ]; ring

/-- Fractional clique-cover certificate. For every admissible set A, each
constraint row charges at most its stated capacity, and the dual weights
cover every vertex of A by at least one. -/
theorem fractional_capacity_certificate {ι ν : Type*} (A : Finset ι) (J : Finset ν)
    (p : ν → ℝ) (x : ν → ι → ℝ) (c : ν → ℝ)
    (hp : ∀ j ∈ J, 0 ≤ p j)
    (hcov : ∀ i ∈ A, 1 ≤ ∑ j ∈ J, p j*x j i)
    (hcap : ∀ j ∈ J, ∑ i ∈ A, x j i ≤ c j) :
    (A.card : ℝ) ≤ ∑ j ∈ J, p j*c j := by
  calc
    _ = ∑ _i ∈ A, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ A, ∑ j ∈ J, p j*x j i := Finset.sum_le_sum hcov
    _ = ∑ j ∈ J, p j*(∑ i ∈ A, x j i) := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hcap j hj) (hp j hj))

/-- A query near zero coarsens the set of candidates enough that the
unit query must be a fine collision. Both scale inequalities are strict. -/
theorem three_projection_gap_collapse {z u τ D e B : ℝ}
    (ht : 0 < τ) (hz : |z| ≤ e) (hu : |u| ≤ D)
    (hsmall : τ*D+e < B) (hsep : e+2*e/τ < B)
    (hnear : |z-τ*u| ≤ e ∨ B ≤ |z-τ*u|)
    (hfar : |z-u| ≤ e ∨ B ≤ |z-u|) :
    |u| ≤ 2*e := by
  have hτ : |z-τ*u| < B := calc
    _ ≤ |z| + |τ*u| := abs_sub _ _
    _ ≤ e+τ*D := by rw [abs_mul, abs_of_pos ht]; exact add_le_add hz (mul_le_mul_of_nonneg_left hu ht.le)
    _ < _ := by linarith
  have hnear' := hnear.resolve_right (not_le_of_gt hτ)
  have coarse : |u| ≤ 2*e/τ := by
    apply (le_div_iff₀ ht).mpr
    calc
      _ = |z-(z-τ*u)| := by rw [sub_sub_cancel, abs_mul, abs_of_pos ht, mul_comm]
      _ ≤ |z| + |z-τ*u| := abs_sub _ _
      _ ≤ _ := by linarith
  have hf : |z-u| < B := lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add hz coarse)) hsep
  have fine := hfar.resolve_right (not_le_of_gt hf)
  calc
    _ = |z-(z-u)| := by rw [sub_sub_cancel]
    _ ≤ |z| + |z-u| := abs_sub _ _
    _ ≤ _ := by linarith

/-- Summing edge errors around a three-query cycle eliminates all vertex
heights. Different edge error bounds may be used. -/
theorem cycle_telescope {v₁ v₂ v₃ s₁ s₂ s₃ a b c A B C : ℝ}
    (h₁ : |v₁-v₂-a*(s₁-s₂)| ≤ A)
    (h₂ : |v₂-v₃-b*(s₂-s₃)| ≤ B)
    (h₃ : |v₃-v₁-c*(s₃-s₁)| ≤ C) :
    |(b-a)*s₂ - (c-a)*s₁ - (b-c)*s₃| ≤ A+B+C := by
  calc
    _ = |-(((v₁-v₂-a*(s₁-s₂)) + (v₂-v₃-b*(s₂-s₃))) + (v₃-v₁-c*(s₃-s₁)))| := by ring_nf
    _ ≤ (|(v₁-v₂-a*(s₁-s₂)) + (v₂-v₃-b*(s₂-s₃))| + |v₃-v₁-c*(s₃-s₁)|) := by
      rw [abs_neg]; exact abs_add_le _ _
    _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃

/-- Convert a cycle identity into the source-coordinate barycenter, provided
the extreme actions have a nonzero gap. -/
theorem cycle_barycenter {a b c x y z E : ℝ} (hab : a < b)
    (he : |(b-a)*y - (c-a)*x - (b-c)*z| ≤ E) :
    |y - ((c-a)/(b-a)*x + (1-(c-a)/(b-a))*z)| ≤ E/(b-a) := by
  have hp : 0 < b-a := sub_pos.mpr hab
  apply (le_div_iff₀ hp).mpr
  calc
    _ = |(y - ((c-a)/(b-a)*x + (1-(c-a)/(b-a))*z)) * (b-a)| := by
      rw [abs_mul, abs_of_pos hp]
    _ = |(b-a)*y - (c-a)*x - (b-c)*z| := by
      congr 1; field_simp [ne_of_gt hp]; ring
    _ ≤ _ := he

/-- Strong convexity controls a three-cycle's endpoint span. Mismatched
action and query barycenters contribute a linear error in that span. -/
theorem mismatched_jensen_span {l m x z Fx Fz Fy Fb A D : ℝ}
    (hcurv : l*(1-l)*(x-z)^2/2 ≤ l*Fx+(1-l)*Fz - Fb)
    (hs : |Fb-Fy| ≤ 3*A) (ht : |Fy-(m*Fx+(1-m)*Fz)| ≤ D)
    (hlip : |Fx-Fz| ≤ 3* |x-z|) :
    l*(1-l)*(x-z)^2/2 ≤ 3*A + D + 3* |l-m| * |x-z| := by
  have hs' := (abs_le.mp hs).1
  have ht' := (abs_le.mp ht).1
  have hw : (l-m)*(Fx-Fz) ≤ |l-m| * (3* |x-z|) := calc
    _ ≤ |(l-m)*(Fx-Fz)| := le_abs_self _
    _ = |l-m| * |Fx-Fz| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  linarith

/-- Midpoint alignment removes the linear mismatch term entirely. -/
theorem aligned_midpoint_span {x z Fx Fz Fy Fb A D : ℝ}
    (hcurv : (x-z)^2/8 ≤ (Fx+Fz)/2-Fb)
    (hs : |Fb-Fy| ≤ 3*A) (ht : |Fy-(Fx+Fz)/2| ≤ D) :
    (x-z)^2 ≤ 24*A+8*D := by
  linarith [(abs_le.mp hs).1, (abs_le.mp ht).1]

/-- Necessary cycle-mean certificate for the optimal common-bin error.
Edge tolerances may be heterogeneous; opposite edge orientations are
represented by negating the drift. -/
theorem closed_walk_drift (z d E : ℕ → ℝ) (n : ℕ) (hclosed : z n = z 0)
    (he : ∀ i < n, |d i-(z i-z (i+1))| ≤ E i) :
    |∑ i ∈ Finset.range n, d i| ≤ ∑ i ∈ Finset.range n, E i := by
  have hp (m : ℕ) (hm : m ≤ n) :
      |(∑ i ∈ Finset.range m, d i) - (z 0 - z m)| ≤ ∑ i ∈ Finset.range m, E i := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        _ = |((∑ i ∈ Finset.range k, d i) - (z 0-z k)) +
            (d k - (z k-z (k+1)))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ih (by omega)) (he k (by omega)))
  simpa [hclosed] using hp n le_rfl

end M3GridFrontier

#print axioms M3GridFrontier.centered_query_transfer
#print axioms M3GridFrontier.centered_wrap_drift
#print axioms M3GridFrontier.guarded_lift_unique
#print axioms M3GridFrontier.conditional_sensor_diameter
#print axioms M3GridFrontier.third_sensor_window
#print axioms M3GridFrontier.three_query_compatibility
#print axioms M3GridFrontier.query_energy_decomposition
#print axioms M3GridFrontier.query_energy_converse
#print axioms M3GridFrontier.uniform_denominator_rigidity
#print axioms M3GridFrontier.fractional_capacity_certificate
#print axioms M3GridFrontier.three_projection_gap_collapse
#print axioms M3GridFrontier.cycle_telescope
#print axioms M3GridFrontier.cycle_barycenter
#print axioms M3GridFrontier.mismatched_jensen_span
#print axioms M3GridFrontier.aligned_midpoint_span
#print axioms M3GridFrontier.closed_walk_drift
