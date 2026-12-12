import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

/-- Reaching the stopping threshold is allowed without a full factor of growth. -/
theorem cappedBootstrap {R : ℕ → ℕ} {a b S J : ℕ}
    (hseed : a ≤ R 0)
    (hstep : ∀ j < J, R j < S → min (b * R j) S ≤ R (j + 1))
    (hstop : S ≤ a * b ^ J) :
    ∃ j ≤ J, S ≤ R j := by
  by_contra! fail
  have grow : ∀ j ≤ J, a * b ^ j ≤ R j := by
    intro j
    induction j with
    | zero => simpa using hseed
    | succ j ih =>
      intro hj
      have jlt : j < J := hj
      have step := hstep j jlt (fail j jlt.le)
      have next : R (j + 1) < S := fail (j + 1) hj
      have uncapped : b * R j ≤ R (j + 1) := by
        rcases le_total (b * R j) S with le | le
        · simpa [min_eq_left le] using step
        · rw [min_eq_right le] at step
          exact (next.not_ge step).elim
      calc
        a * b ^ (j + 1) = b * (a * b ^ j) := by rw [pow_succ, Nat.mul_comm b, Nat.mul_assoc]
        _ ≤ b * R j := Nat.mul_le_mul_left _ (ih jlt.le)
        _ ≤ R (j + 1) := uncapped
  exact (fail J le_rfl).not_ge (hstop.trans (grow J le_rfl))

set_option exponentiation.threshold 1024 in
theorem round4CappedBootstrap {R : ℕ → ℕ} {S J : ℕ}
    (hseed : 2^748 ≤ R 0)
    (hstep : ∀ j < J, R j < S → min (2^40 * R j) S ≤ R (j + 1))
    (hstop : S ≤ 2^(748+40*J)) :
    ∃ j ≤ J, S ≤ R j := by
  apply cappedBootstrap hseed hstep
  rwa [← pow_mul, ← pow_add]

#print axioms cappedBootstrap
#print axioms round4CappedBootstrap
