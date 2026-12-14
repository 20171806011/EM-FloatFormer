import Bridge

/-! The arithmetic of the illustrative 1000-symbol experiment. The
majority code and binomial calculation are discharged by later Lean modules;
here the inequalities are explicit, in addition to independent CPU checks. -/
noncomputable section
namespace Twin
namespace Coins
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000

theorem majority_gate {N : ℕ} (hN : 22 ≤ N) (q : ℝ) (hn : (2*q)^N = 2) :
    scale*q*(93/256) < 9/2048 := by
  have h : ((31:ℝ)/32)^N < 1/2 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 31/32) (by norm_num) hN).trans_lt
      (by norm_num)
  have hlt : (2*q*(31/32))^N < 1 := by rw [mul_pow,hn]; linarith only [h]
  have hh : 2*q*(31/32) < 1 := by
    by_contra! he
    exact hlt.not_ge (one_le_pow₀ he)
  unfold scale
  linarith only [hh]

theorem majority_budget :
    Fintype.card (State 9 112 (Fin 256) Bool) ≤ 2^133 := by
  rw [budget]
  norm_num

theorem short_budget :
    Fintype.card (State 14 72 (Fin 1024) (Fin 16)) ≤ 2^316 := by
  rw [budget]
  norm_num

theorem majority_device {q : ℝ} (hq : 0 ≤ q) (hn : (2*q)^1000 = 2)
    (C : Code 9 (Fin 256) Bool)
    (h : ∀ v i, (∑ s, uniform s * miss (v i) (C.dec s (C.enc s v) i)) ≤ 93/256)
    (w : Ring.Word) (ask : Bool) :
    (∑ s, uniform s * excess (Ring.signal false 999 q w)
       ((device C (by decide) (by decide : 999 < 112*9) s).row w) ask)
    < 9/2048 :=
  (online C (by decide) (by decide : 999 < 112*9) (by decide) hq (by norm_num)
      uniform h w ask).trans_lt (majority_gate (by decide) q hn)

theorem lower_example {M K L : Type} [Fintype M] [Fintype K]
    (hk : Fintype.card K < 4) {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (p : ℝ)
    (hp : 2*p-1/2 < 1/4) (h : finite_tests 999 q (scale*q*p) M K L)
    (volcheck : (2:ℝ)^192 * vol 999 251 ≤ 2^1000) :
    2^192 < Fintype.card M := by
  have b := (two_rates hq hu p 251 h).2 hk
  have hv : 0 ≤ vol 999 251 :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  by_contra! hl
  have hupp := mul_le_mul_of_nonneg_right (show (Fintype.card M : ℝ) ≤ 2^192 by
    exact_mod_cast hl) hv
  have bad : (2:ℝ)^1000 < 2^(999+1)*((251:ℝ)-(999+1:ℝ)*(2*p-1/2)) := by
    have hh : (1:ℝ) < 251-(999+1:ℝ)*(2*p-1/2) := by linarith only [hp]
    exact (lt_mul_of_one_lt_right (by positivity : (0:ℝ) < 2^1000) hh)
  exact bad.not_ge (b.trans (hupp.trans volcheck))

end Coins
end Twin
