import SeamUniform
import SeamActive

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {n : ℕ} {M : Type} [Fintype M]

/-- A public threshold k chooses the price n-k for the better sensor.
The budget n-1 applies to every supported receipt and includes its sunk cost. -/
def Budgeted (F : Channel (Fin n) M) (k : Fin n) (P : ProbePlan M) :=
  ∀ r m, 0 < F.p r m → 0 < P.buy m → r.val + (n-k.val) ≤ n-1

def ProbeRisk (p : Mass n) (F : Channel (Fin n) M) (η g : ℝ) (P : ProbePlan M) :=
  ∑ m, labelMass p F m * RiskAt η g P m

def fullRisk (p : Mass n) (η g : ℝ) (k : Fin n) := η + (1-below p k.val)*g

def thresholdProbe (t : M → Fin n) (k : Fin n) : ProbePlan M where
  buy m := if (t m).val < k.val then 1 else 0
  prob _ := by split <;> norm_num
  free _ := repeatBit
  paid _ := repeatBit

theorem threshold_safe (F : Channel (Fin n) M) (t : M → Fin n)
    (ht : PeakLabel F t) (k : Fin n) : Budgeted F k (thresholdProbe t k) := by
  intro r m hr hp
  have le := ht.1 r m hr
  simp only [thresholdProbe] at hp
  split at hp
  · omega
  · exact False.elim (lt_irrefl _ hp)

theorem threshold_risk (p : Mass n) (F : Channel (Fin n) M)
    (t : M → Fin n) (η g : ℝ) (k : Fin n) :
    ProbeRisk p F η g (thresholdProbe t k) = fullRisk (imageMass p F t) η g k := by
  have h (m : M) : labelMass p F m * RiskAt η g (thresholdProbe t k) m =
      labelMass p F m * η + (labelMass p F m -
       (if (t m).val < k.val then labelMass p F m else 0))*g := by
    simp only [RiskAt,thresholdProbe,bit_exact]
    split <;> ring
  unfold ProbeRisk fullRisk
  simp only [h,sum_add_distrib,← sum_mul,sum_sub_distrib,label_total,one_mul,image_below]

theorem threshold_optimal (p : Mass n) (F : Channel (Fin n) M) (t : M → Fin n)
    (ht : PeakLabel F t) {η g : ℝ} (hg : 0 ≤ g) (hu : η+g ≤ 1/2)
    (k : Fin n) (P : ProbePlan M) (safe : Budgeted F k P) :
    fullRisk (imageMass p F t) η g k ≤ ProbeRisk p F η g P := by
  rw [← threshold_risk]
  unfold ProbeRisk
  apply sum_le_sum
  intro m _
  by_cases live : ∃ r, 0 < F.p r m
  · apply mul_le_mul_of_nonneg_left _ (label_nn _ _ _)
    apply le_trans _ (risk_at_lower hg hu P m)
    unfold RiskAt
    simp only [thresholdProbe,bit_exact]
    split
    · have nn := mul_nonneg (sub_nonneg.mpr (P.prob m).2) hg
      linarith
    · rename_i no
      have z : P.buy m = 0 := by
        apply le_antisymm _ (P.prob m).1
        by_contra! positive
        have lim := safe _ m (ht.2 m live) positive
        omega
      simp [z]
  · have zero : labelMass p F m = 0 := by
      apply sum_eq_zero
      intro r _
      have z := le_antisymm (le_of_not_gt fun h => live ⟨r,h⟩) (F.nn r m)
      rw [z,mul_zero]
    simp [zero]

def withRecord (n : ℕ) := deterministic (id : Fin n → Fin n)

theorem identity_label (n : ℕ) : PeakLabel (withRecord n) id := by
  constructor
  · intro r m h
    exact ((deterministic_pos _ _ _).mp h).le
  · exact fun _ _ => (deterministic_pos _ _ _).mpr rfl

theorem identity_below (p : Mass n) (k : Fin n) :
    below (imageMass p (withRecord n) id) k.val = below p k.val := by
  rw [image_below]
  simp [withRecord,labelMass,deterministic,below,mul_ite]

theorem identity_value (p : Mass n) {η g : ℝ} (hg : 0 ≤ g) (hu : η+g ≤ 1/2)
    (k : Fin n) (b : ℝ) :
    (∃ P, Budgeted (withRecord n) k P ∧ ProbeRisk p (withRecord n) η g P ≤ b) ↔
      fullRisk p η g k ≤ b := by
  have same : fullRisk (imageMass p (withRecord n) id) η g k = fullRisk p η g k := by
    rw [fullRisk,fullRisk,identity_below]
  constructor
  · rintro ⟨P,hs,h⟩
    exact same.ge.trans ((threshold_optimal p _ _ (identity_label n) hg hu k P hs).trans h)
  · intro h
    exact ⟨thresholdProbe id k,threshold_safe _ _ (identity_label n) k,
      (threshold_risk _ _ _ _ _ _).le.trans (same.le.trans h)⟩

def AllPrices (p : Mass n) (F : Channel (Fin n) M) (η g e : ℝ) :=
  ∃ P : Fin n → ProbePlan M, ∀ k, Budgeted F k (P k) ∧
    ProbeRisk p F η g (P k) ≤ fullRisk p η g k + e*g

/-- A concrete family of public sensor prices realizes the universal comparison.
Only k and the persistent symbol are visible when choosing the sensor. -/
theorem prices_complete (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M)
    {η g : ℝ} (hg : 0 < g) (hu : η+g ≤ 1/2) (e : ℝ) :
    AllPrices p F η g e ↔ TierPrice p full F e := by
  obtain ⟨t,ht⟩ := max_label F ⟨0,mass_nonempty p⟩
  rw [tier_formula p full F t ht]
  constructor
  · rintro ⟨P,h⟩ k
    have le := (threshold_optimal p F t ht hg.le hu k (P k) (h k).1).trans (h k).2
    unfold fullRisk at le
    apply le_of_mul_le_mul_right _ hg
    linarith
  · intro h
    refine ⟨thresholdProbe t,fun k => ⟨threshold_safe F t ht k,?_⟩⟩
    rw [threshold_risk]
    unfold fullRisk
    linarith [mul_le_mul_of_nonneg_right (h k) hg.le]

theorem sensor_price {m : ℕ} (hn : 0 < n) (hm : 0 < m) {η g : ℝ}
    (hg : 0 < g) (hu : η+g ≤ 1/2) (e : ℝ) :
    (∃ F : Channel (Fin n) (Fin m), AllPrices (flatMass hn) F η g e) ↔
      (↑((n-1)/m : ℕ) : ℝ) / n ≤ e := by
  rw [← flat_price hn hm]
  exact exists_congr fun F => prices_complete _ _ F hg hu e

end Seam

#print axioms Seam.threshold_safe
#print axioms Seam.threshold_risk
#print axioms Seam.threshold_optimal
#print axioms Seam.identity_label
#print axioms Seam.identity_below
#print axioms Seam.identity_value
#print axioms Seam.prices_complete
#print axioms Seam.sensor_price
