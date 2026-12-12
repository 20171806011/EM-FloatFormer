import Dual
noncomputable section
namespace Marginal.Horizon

structure Certificate (U : ℕ) (E : Rate) (I : TestWindow) (d : ℕ) (f s r : Pay) : Prop where
  sF : Safe f
  sS : Safe s
  sR : Safe r
  cF : Cut U f
  cS : Cut U s
  cR : Cut U r
  far : Far I.W f
  big : ∀ t, 2*f t ≤ 1+s t
  pair : Pair E I s r
  cost : Dual ((tailCost E)^d) f r

variable {U d : ℕ} {E : Rate} {I : TestWindow} {f s r : Pay}

theorem cost_cap (E : Rate) (d : ℕ) : tailCost E^d ≤ 1 := by
  simpa using pow_le_pow_left₀ (cost_nn E) (cost_le E) d

theorem update (R : Return U) (c : Certificate U E I d f s r) :
    Certificate U E I (d+1) (full R f) (short R I.W s) (thin R E r) where
  sF := full_safe R c.sF
  sS := short_safe R _ c.sS
  sR := thin_safe R E c.sR
  cF := solve_cut _ _ _
  cS := solve_cut _ _ _
  cR := solve_cut _ _ _
  far := full_far R c.cF c.sF c.far
  big := remove_long R c.cF c.cS c.far c.sF c.sS c.big
  pair := pair_step E I R c.cS c.cR c.sR c.pair
  cost := by
    rw [pow_succ]
    exact dual_step E R (pow_nonneg (cost_nn _) _) (cost_cap E _) c.cF c.cR c.cost

theorem payoff_cap (c : Certificate U E I d f s r) {m t : ℕ}
    (dm : d ≤ m) (tm : t ≤ m) (gap : 6*(I.W:ℝ) ≤ E.e*((I.L-m:ℕ):ℝ)) :
    f t ≤ 1-tailCost E^m/16 := by
  have g : E.e*((I.L-m:ℕ):ℝ) ≤ E.e*((I.L-t:ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (show I.L-m ≤ I.L-t by omega)) E.pos
  have rcap := rim_head E I t (gap.trans g)
  have cost := cost_cap E m
  by_cases h : f t ≤ 7/8
  · linarith
  have rmax : r t ≤ 3/4 := by linarith [c.big t,c.pair t t le_rfl]
  have k := c.cost t (1/4)
  have z := mul_le_mul_of_nonneg_left rmax (pow_nonneg (cost_nn E) d)
  have a := pow_le_pow_of_le_one (cost_nn E) (cost_le E) dm
  linarith

def payout (I : TestWindow) : Pay := fun t => if I.L ≤ t ∧ t ≤ I.L+I.W then 1 else 0

theorem basic (E : Rate) (I : TestWindow) :
    Certificate (I.L+I.W) E I 0 (payout I) (payout I) (payout I) := by
  have a : Safe (payout I) := by intro t; unfold payout; split <;> norm_num
  have b : Cut (I.L+I.W) (payout I) := by
    intro t u
    unfold payout
    rw [ite_eq_right (by omega)]
  refine ⟨a,a,a,b,b,b,?_,?_,?_,?_⟩
  · intro t v h
    unfold payout
    split <;> split <;> first | omega | norm_num
  · intro t; linarith [(a t).2]
  · intro t u le
    have q := rim_pos E I t u
    unfold payout
    split <;> split
    next x y =>
      have z : (t:ℝ) ≤ u+I.W := by exact_mod_cast (show t ≤ u+I.W by omega)
      rw [rim,ite_eq_right (show ¬u+I.W < t by omega)]
      have j : (1:ℝ) ≤ (4*(I.W:ℝ)-2*((t:ℝ)-u))/scale E I t := by
        rw [le_div_iff₀ (scale_pos _ _ _),scale,Nat.sub_eq_zero_of_le x.1]
        push_cast
        linarith
      linarith
    all_goals linarith
  intro t z
  unfold payout
  split
  · linarith [sq_nonneg z]
  linarith [sq_nonneg (z-1)]

end Marginal.Horizon
#print axioms Marginal.Horizon.cost_cap
#print axioms Marginal.Horizon.update
#print axioms Marginal.Horizon.payoff_cap
#print axioms Marginal.Horizon.basic
