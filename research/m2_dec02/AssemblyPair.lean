import Assembly
import Mathlib.Tactic.FinCases

/-! Derive the close-pair geometric input from weighted per-query risks. -/
open scoped BigOperators
namespace Dec02.Assembly

theorem weighted_risk_witness {P : ℕ} (w ρ : Fin P → ℝ) {L : ℝ}
    (hw : ∀ j, 0 ≤ w j) (mass : 0 < ∑ j, w j)
    (budget : (∑ j, w j * ρ j) ≤ (∑ j, w j) * L) :
    ∃ j, 0 < w j ∧ ρ j ≤ L := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! all
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ => all i)) mass
  by_contra! high
  have comp (i : Fin P) : w i * L ≤ w i * ρ i := by
    rcases (hw i).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (high i hp).le hp.le
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => comp i)
    ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (high j hj) hj⟩
  rw [← Finset.sum_mul] at strict
  exact strict.not_ge budget

/-- Master sensor bin, bounded sensor action, a Lipschitz target, and the
positive-weight binary risk budget imply the three real coordinate widths. -/
theorem companion_from_risk {P : ℕ} (x y : State) (F : ℝ → ℝ)
    (t w ρ : Fin P → ℝ) {r H q a E L A : ℝ}
    (hr : 0 ≤ r) (hH : 0 < H) (hq : 0 ≤ q) (ha : |a| ≤ 1) (hL : 0 ≤ L)
    (hw : ∀ j, 0 ≤ w j) (mass : 0 < ∑ j, w j) (ht : ∀ j, |t j| ≤ 1)
    (budget : (∑ j, w j * ρ j) ≤ (∑ j, w j) * (H * (q*r)^2))
    (pair : ∀ j, 0 < w j → H * ((y 2 - x 2) - t j * (F (y 0) - F (x 0)))^2 ≤ ρ j)
    (close : |y 0 - x 0| ≤ A*r)
    (mean : |(y 1 - a*y 0) - (x 1 - a*x 0)| ≤ E*r)
    (lip : |F (y 0) - F (x 0)| ≤ L * |y 0 - x 0|) :
    ∀ i, |y i - x i| ≤ max A (max (E+A) (q+L*A)) * r := by
  obtain ⟨j, hj, risk⟩ := weighted_risk_witness w ρ hw mass budget
  have htgt := abs_le_of_sq_le_sq ((mul_le_mul_iff_right₀ hH).mp ((pair j hj).trans risk))
    (mul_nonneg hq hr)
  have scale (u v : ℝ) (hu : |u| ≤ 1) : |u*v| ≤ |v| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg v)).trans_eq (one_mul _)
  have second : |y 1 - x 1| ≤ (E+A)*r := by
    calc
      _ = |((y 1-a*y 0)-(x 1-a*x 0)) + a*(y 0-x 0)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ E*r + A*r := add_le_add mean ((scale _ _ ha).trans close)
      _ = _ := by ring
  have third : |y 2 - x 2| ≤ (q+L*A)*r := by
    calc
      _ = |((y 2-x 2)-t j*(F (y 0)-F (x 0))) + t j*(F (y 0)-F (x 0))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ q*r + L*(A*r) := add_le_add htgt ((scale _ _ (ht j)).trans
        (lip.trans (mul_le_mul_of_nonneg_left close hL)))
      _ = _ := by ring
  intro i
  fin_cases i
  · exact close.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  · exact second.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr)
  · exact third.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr)

#print axioms weighted_risk_witness
#print axioms companion_from_risk
end Dec02.Assembly
