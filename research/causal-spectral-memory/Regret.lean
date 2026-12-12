import Signals
open scoped InnerProductSpace
noncomputable section
namespace Spectral
variable {U E Z X : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Two decoders for a binary receipt. No oddness assumption. -/
structure Policy (U E : Type) [NormedAddCommGroup U] where
  command : Probe U
  plus : E
  minus : E

def lossPart (H : Channel X U E) (x : X) (a : Probe U) (b : E) : ℝ :=
  ‖b‖^2 - 2 * ⟪b, H.response x a⟫_ℝ + ‖slope H x‖^2

def cost (H : Channel X U E) (x : X) (p : Policy U E) : ℝ :=
  (lossPart H x p.command p.plus + lossPart H x p.command (-p.minus))/2

def ideal (H : Channel X U E) (x : X) : Policy U E where
  command := H.best x
  plus := slope H x
  minus := -slope H x

theorem deviation (H : Channel X U E) (T : Outer U E Z) (x : X)
    (a : Probe U) (b : E) :
    lossPart H x a b =
      dist (T.make (probeVec a) b) (feature H T x) ^ 2 -
        2 * ⟪b, H.response x a - cosProbe a (H.best x) • slope H x⟫_ℝ := by
  rw [feature, outer_distance, inner_sub_right, real_inner_smul_right, lossPart]
  ring

theorem sandwich (H : Channel X U E) (T : Outer U E Z) (x : X) (a : Probe U) (b : E) :
    let d := dist (feature H T x) (T.make (probeVec a) b)
    (1-H.gapRatio)*d^2 ≤ lossPart H x a b ∧
      lossPart H x a b ≤ (1+H.gapRatio)*d^2 := by
  dsimp
  rw [dist_comm, deviation H T]
  obtain ⟨h, k⟩ := abs_le.mp (residual_bound H T x a b)
  constructor <;> linarith

theorem part_nonneg (H : Channel X U E) (T : Outer U E Z) (x : X)
    (a : Probe U) (b : E) : 0 ≤ lossPart H x a b :=
  (mul_nonneg (sub_nonneg.mpr H.strict.le) (sq_nonneg _)).trans (sandwich H T x a b).1

theorem positive_side (H : Channel X U E) (T : Outer U E Z) (x : X)
    (p : Policy U E) :
    ((1-H.gapRatio)/2)*dist (feature H T x) (T.make (probeVec p.command) p.plus)^2 ≤
      cost H x p := by
  rw [cost]
  linarith [(sandwich H T x p.command p.plus).1, part_nonneg H T x p.command (-p.minus)]

theorem negative_side (H : Channel X U E) (T : Outer U E Z) (x : X)
    (p : Policy U E) :
    ((1-H.gapRatio)/2)*dist (feature H T x) (T.make (probeVec p.command) (-p.minus))^2 ≤
      cost H x p := by
  rw [cost]
  linarith [(sandwich H T x p.command (-p.minus)).1, part_nonneg H T x p.command p.plus]

theorem ideal_within (H : Channel X U E) (T : Outer U E Z) (x y : X) :
    cost H x (ideal H y) ≤ (1+H.gapRatio)*dist (feature H T x) (feature H T y)^2 := by
  simp only [cost,ideal,neg_neg,add_self_div_two]
  exact (sandwich H T x (H.best y) (slope H y)).2

theorem ideal_zero (H : Channel X U E) (x : X) : cost H x (ideal H x) = 0 := by
  simp only [cost,ideal,neg_neg,lossPart,slope,real_inner_self_eq_norm_sq]
  ring

def task (H : Channel X U E) (T : Outer U E Z) : Experiment X Z (Policy U E) where
  target := feature H T
  image p := T.make (probeVec p.command) p.plus
  regret := cost H
  lo := (1-H.gapRatio)/2
  hi := 1+H.gapRatio
  positive := half_pos (sub_pos.mpr H.strict)
  upper_nonneg := add_nonneg zero_le_one H.nonneg
  lower := positive_side H T
  select := ideal H
  attain := ideal_within H T

theorem no_gap_iff (H : Channel X U E) (T : Outer U E Z) (x y : X) :
    (∃ p, cost H x p ≤ 0 ∧ cost H y p ≤ 0) ↔ feature H T x = feature H T y := by
  constructor
  · rintro ⟨p, hx, hy⟩
    have h := common_plan (task H T) x y p (r := 0) le_rfl
      (by simpa [task] using hx) (by simpa [task] using hy)
    simpa [task] using h
  · intro h
    refine ⟨ideal H y, ?_, (ideal_zero H y).le⟩
    simpa [h] using ideal_within H T x y

end Spectral

#print axioms Spectral.deviation
#print axioms Spectral.sandwich
#print axioms Spectral.part_nonneg
#print axioms Spectral.positive_side
#print axioms Spectral.negative_side
#print axioms Spectral.ideal_within
#print axioms Spectral.ideal_zero
#print axioms Spectral.no_gap_iff
