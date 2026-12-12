import SeamPair

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {P V M : Type} [Fintype M]

/-- Probability of reporting true at each receipt. -/
structure Reader where
  p : Bool → ℝ
  prob : ∀ y, 0 ≤ p y ∧ p y ≤ 1

def repeatBit : Reader where
  p y := if y then 1 else 0
  prob y := by cases y <;> norm_num

/-- Fair immutable bit sent through a binary symmetric channel. -/
def bitLoss (err : ℝ) (d : Reader) : ℝ :=
  ((1-err) * d.p false + err * d.p true +
   (1-err) * (1-d.p true) + err * (1-d.p false)) / 2

theorem bit_lower (err : ℝ) (h : err ≤ 1/2) (d : Reader) : err ≤ bitLoss err d := by
  have h₀ : 0 ≤ 1-2*err := by linarith
  have h₁ : 0 ≤ d.p false + (1-d.p true) :=
    add_nonneg (d.prob false).1 (sub_nonneg.mpr (d.prob true).2)
  unfold bitLoss
  nlinarith only [mul_nonneg h₀ h₁]

theorem bit_exact (err : ℝ) : bitLoss err repeatBit = err := by
  simp [bitLoss,repeatBit]

/-- One choice of probe, then one readout. No second chance after observing a receipt. -/
structure ProbePlan (M : Type) where
  buy : M → ℝ
  prob : ∀ m, 0 ≤ buy m ∧ buy m ≤ 1
  free : M → Reader
  paid : M → Reader

def RiskAt (η gap : ℝ) (p : ProbePlan M) (m : M) : ℝ :=
  p.buy m * bitLoss η (p.paid m) + (1-p.buy m) * bitLoss (η+gap) (p.free m)

def LegalBuy (F : Channel V M) (expensive : V) (p : ProbePlan M) : Prop :=
  ∀ m, 0 < F.p expensive m → p.buy m = 0

def EdgeLoss (η gap : ℝ) (F : Channel V M) (a b : V) (p : ProbePlan M) : ℝ :=
  ((∑ m, F.p a m * RiskAt η gap p m) + ∑ m, F.p b m * RiskAt η 0 p m) / 2

omit [Fintype M] in
theorem risk_at_lower {η gap : ℝ} (hg : 0 ≤ gap) (hu : η+gap ≤ 1/2) (p : ProbePlan M) (m : M) :
    η + (1-p.buy m)*gap ≤ RiskAt η gap p m := by
  have a := mul_le_mul_of_nonneg_left (bit_lower η (by linarith) (p.paid m)) (p.prob m).1
  have b := mul_le_mul_of_nonneg_left (bit_lower _ hu (p.free m)) (sub_nonneg.mpr (p.prob m).2)
  unfold RiskAt
  nlinarith only [a,b]

theorem edge_lower {η gap : ℝ} (hg : 0 ≤ gap) (hu : η+gap ≤ 1/2)
    (F : Channel V M) (a b : V) (p : ProbePlan M) (safe : LegalBuy F b p) :
    η + gap * (exposure F a b / 2) ≤ EdgeLoss η gap F a b p := by
  have lo : η + exposure F a b * gap ≤ ∑ m, F.p a m * RiskAt η gap p m := by
    calc
      η + exposure F a b * gap =
        ∑ m, (F.p a m * η + (if 0 < F.p b m then F.p a m else 0) * gap) := by
          rw [sum_add_distrib,← sum_mul,← sum_mul,F.rows,one_mul]
          rfl
      _ ≤ _ := by
        apply sum_le_sum
        intro m _
        have le := mul_le_mul_of_nonneg_left (risk_at_lower hg hu p m) (F.nn a m)
        split
        · rw [safe m ‹_›,sub_zero,one_mul,mul_add] at le
          exact le
        · have ll : η ≤ RiskAt η gap p m :=
            (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (p.prob m).2) hg)).trans
              (risk_at_lower hg hu p m)
          simp only [zero_mul,add_zero]
          exact mul_le_mul_of_nonneg_left ll (F.nn a m)
  have hi : η ≤ ∑ m, F.p b m * RiskAt η 0 p m := by
    calc
      η = ∑ m, F.p b m * η := by rw [← sum_mul,F.rows,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro m _
        apply mul_le_mul_of_nonneg_left _ (F.nn b m)
        simpa only [mul_zero,add_zero] using
          (risk_at_lower (η := η) (gap := 0) le_rfl (by linarith) p m)
  unfold EdgeLoss
  linarith

def readIfPossible (F : Channel V M) (b : V) : ProbePlan M where
  buy m := if 0 < F.p b m then 0 else 1
  prob m := by split <;> norm_num
  free _ := repeatBit
  paid _ := repeatBit

theorem plan_safe (F : Channel V M) (b : V) : LegalBuy F b (readIfPossible F b) :=
  fun _ h => ite_eq_left h

theorem plan_optimal (η gap : ℝ) (F : Channel V M) (a b : V) :
    EdgeLoss η gap F a b (readIfPossible F b) = η + gap * (exposure F a b / 2) := by
  have low (m) : F.p a m * RiskAt η gap (readIfPossible F b) m =
      F.p a m * η + (if 0 < F.p b m then F.p a m else 0) * gap := by
    simp only [RiskAt,readIfPossible,bit_exact]
    split <;> ring
  have high (m) : F.p b m * RiskAt η 0 (readIfPossible F b) m = F.p b m * η := by
    simp only [RiskAt,readIfPossible,bit_exact]
    ring
  simp only [EdgeLoss,low,high,sum_add_distrib,← sum_mul,F.rows,one_mul,exposure]
  ring

def ActiveAt (η gap e : ℝ) (low high : P → V) (F : Channel V M) : Prop :=
  ∃ q : P → ProbePlan M, ∀ i, LegalBuy F (high i) (q i) ∧
    EdgeLoss η gap F (low i) (high i) (q i) ≤ η + gap*e

theorem active_value {η gap : ℝ} (hg : 0 < gap) (hu : η+gap ≤ 1/2)
    (low high : P → V) (F : Channel V M) (e : ℝ) :
    ActiveAt η gap e low high F ↔ ∀ i, exposure F (low i) (high i) / 2 ≤ e := by
  constructor
  · rintro ⟨q,h⟩ i
    have g := (edge_lower hg.le hu F (low i) (high i) (q i) (h i).1).trans (h i).2
    exact le_of_mul_le_mul_left (le_of_add_le_add_left g) hg
  · intro h
    refine ⟨fun i => readIfPossible F (high i),?_⟩
    intro i
    refine ⟨plan_safe F _,?_⟩
    rw [plan_optimal]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h i) hg.le)

theorem active_context [Fintype P] {η gap : ℝ} (hg : 0 < gap) (hu : η+gap ≤ 1/2)
    (low high : P → V) (F : Channel V M) (e : ℝ) :
    ActiveAt η gap e low high F ↔
      ContextMargin (freeGate Unit (P × Bool) Unit)
        (decoded (pairPlant P) (sendPair low high F) Set.univ) {pairPlant P} e := by
  rw [active_value hg hu,contextual_pair]

end Seam

#print axioms Seam.bit_lower
#print axioms Seam.bit_exact
#print axioms Seam.risk_at_lower
#print axioms Seam.edge_lower
#print axioms Seam.plan_safe
#print axioms Seam.plan_optimal
#print axioms Seam.active_value
#print axioms Seam.active_context
