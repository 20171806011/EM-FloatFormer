import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Positive retained mass in one-primary-mean cells of the critical strip
code. The s-projection of an arbitrary retained set need not be measurable:
the covering intervals and the shear fibres below are measurable envelopes. -/
open Set MeasureTheory
namespace M2StripMass

def separated (w : ℝ) (c : Finset ℝ) : Prop :=
  ∀ x ∈ c, ∀ y ∈ c, x ≠ y → w ≤ |x-y|

/-- A packing bound implies a cover; no measurability or compactness of A. -/
theorem cover_from_packing (A : Set ℝ) {w : ℝ} (hw : 0 < w) (k : ℕ)
    (bound : ∀ c : Finset ℝ, (↑c : Set ℝ) ⊆ A → separated w c → c.card ≤ k) :
    ∃ c : Finset ℝ, (↑c : Set ℝ) ⊆ A ∧ c.card ≤ k ∧
      ∀ x ∈ A, ∃ y ∈ c, |x-y| ≤ w := by
  classical
  by_contra! h
  have grow (n : ℕ) : ∃ c : Finset ℝ, (↑c : Set ℝ) ⊆ A ∧
      separated w c ∧ c.card = n := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp [separated], by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, hs, hn⟩ := ih
      obtain ⟨x, hx, far⟩ := h c hc (bound c hc hs)
      have hxc : x ∉ c := by
        intro he
        have hh := far x he
        simpa using (not_lt_of_ge hw.le) (by simpa using hh)
      refine ⟨insert x c, ?_, ?_, by simp [hxc, hn]⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact hc hy
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with hyx | hyc
        · rcases Finset.mem_insert.mp hz with hzx | hzc
          · exact (hyz (hyx.trans hzx.symm)).elim
          · rw [hyx]; exact (far z hzc).le
        · rcases Finset.mem_insert.mp hz with hzx | hzc
          · rw [hzx, abs_sub_comm]; exact (far y hyc).le
          · exact hs y hyc z hzc hyz
  obtain ⟨c,hc,hs,hn⟩ := grow (k+1)
  have hh := bound c hc hs
  omega

/-- Volume integral of ONE longitudinal covering slab at a fixed label and
one primary-mean bin. Both interval centres may depend on preceding coordinates. -/
theorem sheared_slab (x w b B q D t d M : ℝ)
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    (∫ s in Icc (x-w) (x+w), ∫ v in Icc (b+t*s) (b+t*s+B),
      ∫ _z in Icc (q+d*v) (q+d*v+D), M) = 2*w*B*D*M := by
  have hz (v : ℝ) : (∫ _z in Icc (q+d*v) (q+d*v+D), M) = D*M := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have hv (s : ℝ) : (∫ v in Icc (b+t*s) (b+t*s+B), D*M) = B*(D*M) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  simp only [hz, hv]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

/-- Sum over the low-packing cells. The product of the counts cancels both
the primary-bin width B and the tangent-quantizer width D. -/
theorem small_mass {α : Type*} (low : Finset α) (mass : α → ℝ)
    {M w B D h A k : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) (hh : 0 < h) (hk : 0 ≤ k)
    (each : ∀ j ∈ low, mass j ≤ 2*w*B*D*M*k)
    (count : (low.card : ℝ)*B*D*h ≤ A) :
    (∑ j ∈ low, mass j)*h ≤ 2*M*A*k*w := by
  have tot := Finset.sum_le_sum each
  simp only [Finset.sum_const, nsmul_eq_mul] at tot
  calc
    _ ≤ ((low.card : ℝ)*(2*w*B*D*M*k))*h := mul_le_mul_of_nonneg_right tot hh.le
    _ = (2*M*k*w)*((low.card : ℝ)*B*D*h) := by ring
    _ ≤ (2*M*k*w)*A := mul_le_mul_of_nonneg_left count (by positivity)
    _ = _ := by ring

theorem retained_half {total low high h cap : ℝ} (hh : 0 < h)
    (split : total = low + high) (budget : low*h ≤ cap)
    (choice : cap ≤ total*h/2) : total/2 ≤ high := by
  have hlow : low ≤ total/2 := (le_of_mul_le_mul_right (a := h) (by linarith) hh)
  linarith

/-- Two separated primary queries, if jointly binned, do constrain diameter. -/
theorem two_mean_bins {s s' v v' t u B : ℝ}
    (ht : |(v-t*s)-(v'-t*s')| ≤ B) (hu : |(v-u*s)-(v'-u*s')| ≤ B) :
    |t-u| * |s-s'| ≤ 2*B := by
  rw [← abs_mul, show (t-u)*(s-s') = ((v-u*s)-(v'-u*s'))-((v-t*s)-(v'-t*s')) by ring]
  linarith [abs_sub ((v-u*s)-(v'-u*s')) ((v-t*s)-(v'-t*s'))]

theorem screen_mass {A β ρ H μ ν : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ β)
    (hb1 : β ≤ 1) (hm : 0 ≤ μ) (hg : H ≤ μ) (hn : ν ≤ ρ*μ)
    (hs : A*(β+(1-β)*ρ) ≤ 1) :
    A*(β*H+(1-β)*ν) ≤ μ := by
  calc
    _ ≤ A*(β*μ+(1-β)*(ρ*μ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg hb)
        (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hb1))) hA
    _ = (A*(β+(1-β)*ρ))*μ := by ring
    _ ≤ 1*μ := mul_le_mul_of_nonneg_right hs hm
    _ = _ := one_mul _

/-- A grid may have any cardinality and any probability weights. On a set
S of states where bad principal queries have total weight at least lambda,
lambda * source mass(S) is bounded by the one-query small-mass cap. -/
theorem grid_bad_mass {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (grid : Finset I) (weight : I → ℝ) (bad : I → X → ℝ)
    {cap level : ℝ} (S : Set X) (hS : MeasurableSet S)
    (wi : ∀ j ∈ grid, 0 ≤ weight j) (wt : ∑ j ∈ grid, weight j = 1)
    (hb : ∀ j ∈ grid, Integrable (bad j) μ)
    (pos : ∀ j ∈ grid, ∀ x, 0 ≤ bad j x)
    (one : ∀ j ∈ grid, (∫ x, bad j x ∂μ) ≤ cap)
    (heavy : ∀ x ∈ S, level ≤ ∑ j ∈ grid, weight j * bad j x) :
    μ.real S * level ≤ cap := by
  classical
  have it (j) (hj : j ∈ grid) : Integrable (fun x => weight j * bad j x) μ :=
    (hb j hj).const_mul _
  have ism : Integrable (fun x => ∑ j ∈ grid, weight j * bad j x) μ :=
    integrable_finsetSum _ it
  have ii : Integrable (S.indicator (fun _ : X => level)) μ :=
    (integrable_const _).indicator hS
  have hm := integral_mono ii ism (fun x => by
    by_cases hx : x ∈ S
    · simpa [hx] using heavy x hx
    · simp only [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun j hj => mul_nonneg (wi j hj) (pos j hj x))
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, integral_finsetSum grid it] at hm
  simp only [integral_const_mul] at hm
  calc
    _ ≤ ∑ j ∈ grid, weight j * (∫ x, bad j x ∂μ) := hm
    _ ≤ ∑ j ∈ grid, weight j * cap :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (one j hj) (wi j hj)
    _ = cap := by rw [← Finset.sum_mul, wt, one_mul]

#print axioms cover_from_packing
#print axioms sheared_slab
#print axioms small_mass
#print axioms retained_half
#print axioms two_mean_bins
#print axioms screen_mass
#print axioms grid_bad_mass
end M2StripMass
