import Elimination
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] [DecidableEq M]
variable {K : Kernel M} {A : Finset M} {h : M → ℝ} {f s r : Pay} {U m t : ℕ}
variable {E : Rate} {I : TestWindow}

def survive (E : Rate) (m : ℕ) := 1-tailCost E^m/16

theorem survive_nn (E : Rate) (m : ℕ) : 0 ≤ survive E m := by
  unfold survive; linarith [cost_cap E m]

theorem survive_le (E : Rate) (m : ℕ) : survive E m ≤ 1 :=
  sub_le_self _ (div_nonneg (pow_nonneg (cost_nn E) _) (by norm_num))

theorem taboo_bound (gap : 6*(I.W:ℝ) ≤ E.e*((I.L-m:ℕ):ℝ)) (n : ℕ)
    (b : Barrier K A h) (c : Certificate U E I t f s r) (en : A.card ≤ n)
    (len : t+n ≤ m) (i : M) : score K A h U f t i ≤ survive E m*h i := by
  induction n generalizing A h t f s r i with
  | zero =>
    have e : i ∉ A := by
      intro v
      have k := Finset.card_pos.mpr ⟨i,v⟩
      omega
    rw [score_out _ _ _ _ _ e,mul_comm (h i)]
    exact mul_le_mul_of_nonneg_right (payoff_cap c (by omega) (by omega) gap) (b.nn _)
  | succ n ih =>
    by_cases e : i ∈ A
    · let R := row K A U i
      rcases (wt_pos R).eq_or_lt with z|z
      · exact (closed_row b c.sF c.cF e z.symm t).trans
          (mul_nonneg (survive_nn E m) (b.nn i))
      have q : (A.erase i).card ≤ n := by rw [Finset.card_erase_of_mem e]; omega
      have a := ih (lower_residue b U i) (update R c) q (by omega)
      have v := avg_mono (K i) a
      rw [avg_mul] at v
      apply le_of_mul_le_mul_left _ z
      unfold R
      rw [eliminate K h c.cF e t,mul_left_comm]
      exact v.trans (mul_le_mul_of_nonneg_left (residue_avg b U e) (survive_nn E m))
    rw [score_out _ _ _ _ _ e,mul_comm (h i)]
    exact mul_le_mul_of_nonneg_right (payoff_cap c (by omega) (by omega) gap) (b.nn _)

/-- Probability of the first exit from A in the inclusive window [L,L+W].
    No hypothesis of eventual absorption or irreducibility. -/
def inWindow (K : Kernel M) (A : Finset M) (I : TestWindow) (i : M) :=
  score K A (fun _ => 1) (I.L+I.W) (payout I) 0 i

theorem window_obstruction (K : Kernel M) (A : Finset M) (i : M)
    (size : A.card ≤ m) (gap : 6*(I.W:ℝ) ≤ E.e*((I.L-m:ℕ):ℝ)) :
    inWindow K A I i ≤ survive E m := by
  have a := taboo_bound gap m (one_barrier K A) (basic E I) size (by omega) i
  rw [mul_one] at a
  exact a

end Marginal.Horizon
#print axioms Marginal.Horizon.survive_nn
#print axioms Marginal.Horizon.survive_le
#print axioms Marginal.Horizon.taboo_bound
#print axioms Marginal.Horizon.window_obstruction
