import Nine

/-! Exact integer certificate for the thousand-symbol lower bound.
The recurrence uses one division per binomial coefficient. -/
noncomputable section
namespace Twin
namespace Coins
set_option maxRecDepth 16384
set_option exponentiation.threshold 2000
set_option maxHeartbeats 1500000

def prefixStats (N : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | k+1 =>
    let a := prefixStats N k
    let up := a.1*(N-k)/(k+1)
    let area := a.2.1+up
    (up,area,a.2.2+area)

theorem prefix_formula (N k : ℕ) :
    (prefixStats N k).1 = N.choose k ∧
    (prefixStats N k).2.1 = (∑ j ∈ Finset.range (k+1), N.choose j) ∧
    (prefixStats N k).2.2 = (∑ j ∈ Finset.range (k+1), N.choose j * (k+1-j)) := by
  induction k with
  | zero => simp [prefixStats]
  | succ k ih =>
    obtain ⟨hc,ha,hv⟩ := ih
    have up : (prefixStats N k).1*(N-k)/(k+1) = N.choose (k+1) := by
      rw [hc,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    have hsum :
        (∑ j ∈ Finset.range (k+1), N.choose j * (k+1+1-j)) =
        (∑ j ∈ Finset.range (k+1), N.choose j * (k+1-j)) +
        (∑ j ∈ Finset.range (k+1), N.choose j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [show k+1+1-i=k+1-i+1 by omega,Nat.mul_add,mul_one]
    simp only [prefixStats,up,ha,hv,true_and]
    constructor
    · exact (Finset.sum_range_succ _ _).symm
    rw [Finset.sum_range_succ _ (k+1),hsum,show k+1+1-(k+1)=1 by omega,mul_one,add_assoc]

theorem prefix_real (n k : ℕ) (hk : k ≤ n+1) :
    vol n ((k:ℝ)+1) = ((prefixStats (n+1) k).2.2 : ℝ) := by
  rw [vol_formula,(prefix_formula _ _).2.2,Nat.cast_sum]
  symm
  calc
    _ = ∑ j ∈ Finset.range (k+1), ((n+1).choose j : ℝ) * max ((k:ℝ)+1-j) 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have he : j ≤ k+1 := by omega
      have hf : (j:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast he
      rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_add,Nat.cast_one,max_eq_left (sub_nonneg.mpr hf)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (show k+1 ≤ n+1+1 by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      have hh : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (not_lt.mp hj)
      rw [max_eq_right (sub_nonpos.mpr hh),mul_zero]

theorem count_check : 2^192 * (prefixStats 1000 250).2.2 ≤ 2^1000 := by
  decide +kernel

theorem thousand_volume : (2:ℝ)^192 * vol 999 251 ≤ 2^1000 := by
  have e := prefix_real 999 250 (by decide)
  norm_num at e
  rw [e]
  exact_mod_cast count_check

theorem thousand_three {M K L : Type} [Fintype M] [Fintype K]
    (hk : Fintype.card K < 4) {q : ℝ} (hq : 1/2 < q) (hu : q ≤ 1)
    (h : finite_tests 999 q (9/2048) M K L) :
    2^192 < Fintype.card M := by
  have hq' : 0 < q := by linarith only [hq]
  let p := (9/2048)/(scale*q)
  have hp : 2*p-1/2 < 1/4 := by
    have h₀ : p < 3/8 := by
      apply (div_lt_iff₀ (mul_pos scale_pos hq')).mpr
      unfold scale
      linarith only [hq]
    linarith only [h₀]
  have he : scale*q*p = 9/2048 := mul_div_cancel₀ _ (mul_pos scale_pos hq').ne'
  exact lower_example hk hq' hu p hp (by rw [he]; exact h) thousand_volume

end Coins
end Twin
