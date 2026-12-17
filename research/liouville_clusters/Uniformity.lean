import Mathlib.Tactic
namespace QueryUniformity

/-- A continuous query can put a diagonal pattern difference in any intermediate annulus.
This concerns the strong projection guard only, NOT continuous-source MSE. -/
theorem continuum_spoiler (d lo hi : ℝ) (hlo : 0<lo) (hgap : lo<hi) (hd : hi≤d) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, lo < |(1-t)*d| ∧ |(1-t)*d|<hi := by
  have hd0 : 0<d := by linarith
  let v : ℝ := (lo+hi)/2
  have hv0 : 0<v := by dsimp [v]; linarith
  have hvd : v≤d := by dsimp [v]; linarith
  refine ⟨1-v/d,?_,?_⟩
  · have h1 : 0≤v/d := div_nonneg hv0.le hd0.le
    have h2 : v/d≤1 := (div_le_one hd0).mpr hvd
    constructor <;> linarith
  · have he : (1-(1-v/d))*d=v := by field_simp; ring
    rw [he,abs_of_pos hv0]
    dsimp [v]
    constructor <;> linarith

/-- A whole Cartesian scalar pattern satisfying this guard for EVERY real query
must have diameter at most the allowed within-cluster tolerance. -/
theorem uniform_guard_diameter (d lo hi : ℝ) (hd : 0≤d) (hlo : 0<lo) (hgap : lo<hi)
    (hguard : ∀ t ∈ Set.Icc (0:ℝ) 1, |(1-t)*d|≤lo ∨ hi≤|(1-t)*d|) : d≤lo := by
  by_contra hn
  have hdl : lo<d := by linarith
  by_cases hdh : hi≤d
  · obtain ⟨t,ht,ha,hb⟩:=continuum_spoiler d lo hi hlo hgap hdh
    rcases hguard t ht with h|h <;> linarith
  · have h0:=hguard 0 (by constructor <;> norm_num)
    simp only [sub_zero,one_mul,abs_of_nonneg hd] at h0
    rcases h0 with h|h <;> linarith
end QueryUniformity
#print axioms QueryUniformity.continuum_spoiler
#print axioms QueryUniformity.uniform_guard_diameter
