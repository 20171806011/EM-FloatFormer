import CoinSpread
import CoinCompare

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {T w : ℕ}

/-- A bounded-width, small-error device must report differently on some
permutations at *each* sufficiently late cut, even if designed for that cut. -/
theorem late_split [Fintype S] (v : 0 < w) (d : Fintype.card S ≤ w)
    (t : 386*w^2 ≤ T) (u : risk D mix truth T ≤ 1/16) : ¬ ByCount D T := by
  intro c
  have a : w ≤ w^2 := by nlinarith
  have h : 2*(w+192*w^2) ≤ T := by omega
  have q := report_gap (b := 12*w) c d h (by push_cast; linarith)
  have p : (0:ℝ) < w := by exact_mod_cast v
  have e : avg true T (out D) - avg false T (out D) ≤ 1/3 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [q]
  exact u.not_gt (risk_away e (by omega))

theorem eventually_asymmetric [Fintype S] (D : Device S)
    (u : ∀ n, risk D mix truth n ≤ 1/16) :
    ∀ t ≥ 386*(Fintype.card S)^2, ¬ ByCount D t := by
  have : Nonempty S := ⟨D.start⟩
  exact fun t h => late_split Fintype.card_pos le_rfl h (u t)

end Needle

#print axioms Needle.late_split
#print axioms Needle.eventually_asymmetric
