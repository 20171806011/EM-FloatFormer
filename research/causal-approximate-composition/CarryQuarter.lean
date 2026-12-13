import CarryRatio

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k t : ℕ} [NeZero n] {x d : ℝ}

omit [NeZero n] in
theorem last_at {f : ℕ → ℝ} (u : Monotone f) (a : 0 < t) (z : t < n)
    (v : f t ≤ d) (w : d < f (t+1)) :
    lastAffordable n f d = t := by
  have q := (last_iff u a z).mp v
  rcases last_member n f d with g|g
  · omega
  exact le_antisymm (le_of_not_gt (fun j => w.not_ge ((u j).trans g.2))) q

theorem zero_counts (n : ℕ) [NeZero n] (a : 2 ≤ n) :
    blockEnd n 0 (tightFee n) = 1 ∧ singleEnd n 0 (tightFee n) = n-1 := by
  have p := mass_pos n
  constructor
  · apply last_at (front_mono n le_rfl) (by decide) a
    all_goals norm_num [frontPrice,tightFee];linarith
  let f := fun i : ℕ => omitPrice n 0 (i-1)
  have v : Monotone f := fun _ _ k => omit_mono n le_rfl (Nat.sub_le_sub_right k _)
  have s : f (n-1) ≤ tightFee n := by unfold f;norm_num [omitPrice,tightFee];linarith
  have h := (last_iff v (by omega : 0 < n-1) (by omega : n-1<n)).mp s
  have g := (ends n (le_refl (0 : ℝ)) (tightFee n)).2.1
  exact le_antisymm (by omega) h

def largerFee (n k : ℕ) := ((2:ℝ)^k/3)*firstMass n

theorem quarter_counts (k : ℕ) [NeZero (2*k)] (a : 2 ≤ k) :
    blockEnd (2*k) (1/4) (largerFee (2*k) k) = k-1 ∧
    singleEnd (2*k) (1/4) (largerFee (2*k) k) = k+1 := by
  have x := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a
  norm_num at x
  have p := mass_pos (2*k)
  have h : (2:ℝ)^(k-1)*2 = 2^k := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  constructor
  · apply last_at (front_mono (2*k) (by norm_num : (0:ℝ) ≤ 1/4)) (by omega) (by omega)
    · exact mul_le_mul_of_nonneg_right (by linarith only [x,h]) p.le
    rw [Nat.sub_add_cancel (by omega)]
    exact mul_lt_mul_of_pos_right (by linarith only [x]) p
  have v : Monotone (fun i => omitPrice (2*k) (1/4) (i-1)) :=
    fun _ _ g => omit_mono (2*k) (by norm_num) (Nat.sub_le_sub_right g _)
  apply last_at v (by omega) (by omega)
  · exact mul_le_mul_of_nonneg_right (by dsimp;linarith only [x]) p.le
  exact mul_lt_mul_of_pos_right (by dsimp;rw [pow_succ];linarith only [x]) p

end Carry

#print axioms Carry.last_at
#print axioms Carry.zero_counts
#print axioms Carry.quarter_counts
