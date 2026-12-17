import NullTree
import Mathlib.Data.Fintype.Prod

/-! Unequal old-label allocations among previous forecast vectors cannot buy
down the common target when those vectors are equiprobable. -/
noncomputable section
namespace Packet
open Finset
open scoped Classical
variable {Z : Type} [Fintype Z]

theorem rectangle (n M : ℝ) (hn : 0 < n) (hM : 0 < M) :
    1/n^2 - (1/M^2 - 2/M^3*(n-M)) =
       (n-M)^2*(2*n+M)/(n^2*M^3) := by
  field_simp
  ring

theorem supporting_line (n M : ℝ) (hn : 0 < n) (hM : 0 < M) :
    1/M^2 - 2/M^3*(n-M) ≤ 1/n^2 := by
  apply sub_nonneg.mp
  rw [rectangle n M hn hM]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
    (mul_nonneg (sq_nonneg _) (pow_nonneg hM.le _))

theorem strict_line (n M : ℝ) (hn : 0 < n) (hM : 0 < M) (hne : n ≠ M) :
    1/M^2 - 2/M^3*(n-M) < 1/n^2 := by
  apply sub_pos.mp
  rw [rectangle n M hn hM]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith))
    (mul_pos (sq_pos_of_pos hn) (pow_pos hM _))

theorem budget_support (n : Z → ℝ) (M : ℝ) (hM : 0 < M)
    (hcap : ∑ z, n z ≤ Fintype.card Z * M) :
    Fintype.card Z * (1/M^2) ≤ ∑ z, (1/M^2 - 2/M^3*(n z-M)) := by
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have ht : 0 ≤ 2/M^3 := div_nonneg (by norm_num) (pow_nonneg hM.le _)
  linarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hcap)]

theorem arbitrary_reencoding (n : Z → ℝ) (M : ℝ)
    (hn : ∀ z, 0 < n z) (hM : 0 < M)
    (hcap : ∑ z, n z ≤ Fintype.card Z * M) :
    Fintype.card Z * (1/M^2) ≤ ∑ z, 1/(n z)^2 :=
  (budget_support n M hM hcap).trans
    (sum_le_sum (fun z _ => supporting_line (n z) M (hn z) hM))

theorem allocation_forced (n : Z → ℝ) (M : ℝ)
    (hn : ∀ z, 0 < n z) (hM : 0 < M)
    (hcap : ∑ z, n z ≤ Fintype.card Z * M)
    (hrisk : ∑ z, 1/(n z)^2 ≤ Fintype.card Z * (1/M^2)) :
    ∀ z, n z = M := by
  intro i
  by_contra hi
  have hl : ∑ z, (1/M^2 - 2/M^3*(n z-M)) < ∑ z, 1/(n z)^2 := by
    apply sum_lt_sum (fun z _ => supporting_line (n z) M (hn z) hM)
    exact ⟨i,mem_univ _,strict_line (n i) M (hn i) hM hi⟩
  exact (not_lt_of_ge hrisk) ((budget_support n M hM hcap).trans_lt hl)

theorem handoff_capacity {L A : Type} [Fintype L] [Fintype A]
    (f : Z → A → L)
    (hold : ∀ i j a b, f i a = f j b → i = j)
    (localInj : ∀ i, Function.Injective (f i)) :
    Fintype.card Z * Fintype.card A ≤ Fintype.card L := by
  let g := fun p : Z × A => f p.1 p.2
  have hinj : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hij := hold i j a b he
    subst j
    have hab := localInj i he
    cases hab
    rfl
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective g hinj

end Packet
