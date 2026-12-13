import Index

noncomputable section
namespace Marginal
variable {p : ℕ} {r s t z u : ℝ}

theorem grid_slack (hp : 2 ≤ p) (hr : 0 < r) (small : r ≤ 1) (h : 1 ≤ s)
    (j : s ≤ t) (k : t ≤ s+r) (l : u = phi (p-1) s) (m : z = phi (p-1) t) :
    z ≤ u ∧ u ≤ 1 ∧ u-z ≤ 4*r*z^p := by
  subst u z
  have q0 : 0 < p-1 := by omega
  have s0 : 0 < s := by linarith
  have t0 := s0.trans_le j
  have x := phi_pos (p-1) t
  have y := phi_pos (p-1) s
  have a := phi_law q0 s0
  have b := phi_law q0 t0
  obtain ⟨zu,d⟩ := age_shift q0 s0 x y j a b
  have w : phi (p-1) s - phi (p-1) t ≤ r*phi (p-1) s^p := by
    apply le_of_mul_le_mul_left _ s0
    have u := mul_le_mul_of_nonneg_right (show t-s ≤ r by linarith) y.le
    rw [show p = p-1+1 by omega] -- normalize exponent only below
    simpa only [Nat.add_sub_cancel] using
      (d.trans (u.trans_eq (show r*phi (p-1) s = s*(r*phi (p-1) s^(p-1+1)) by
        rw [pow_succ]; linear_combination -(r*phi (p-1) s)*a)))
  have hq : phi (p-1) s^(p-1) ≤ 2*phi (p-1) t^(p-1) := by
    apply le_of_mul_le_mul_left _ s0
    have c := mul_le_mul_of_nonneg_right (show t ≤ 2*s by linarith)
      (pow_nonneg x.le (p-1))
    linarith
  have uz : phi (p-1) s ≤ 2*phi (p-1) t := by
    apply le_of_pow_le_pow_left₀ q0.ne' (by positivity)
    rw [mul_pow]
    exact hq.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) q0.ne')
      (by positivity))
  have c := mul_le_mul hq uz y.le (by positivity)
  have w' : phi (p-1) s^p ≤ 4*phi (p-1) t^p := by
    rw [← pow_succ,show p-1+1=p by omega] at c
    have t' : phi (p-1) t^(p-1)*phi (p-1) t = phi (p-1) t^p := by
      rw [← pow_succ,show p-1+1=p by omega]
    linarith
  exact ⟨zu,phi_cap q0 h,w.trans (by linarith [mul_le_mul_of_nonneg_left w' hr.le])⟩

def longCount (K : Kit) := 1/((K.P:ℝ)*K.r^K.p)
def shortCount (K : Kit) := 2*K.η^(K.p-1)/K.r^K.p
def point (K : Kit) (k : ℕ) := phi (K.p-1) (1+k*K.r)

variable (K : Kit)

theorem gridpoint_exists (hz : 0 < z) (z1 : z ≤ 1) (early : K.r < (K.η-K.β)*z) :
    ∃ k : ℕ, (k:ℝ) ≤ longCount K ∧ z ≤ point K k ∧ point K k ≤ 1 ∧
      point K k-z ≤ 4*K.r*z^K.p := by
  have hp := K.index
  have q0 : 0 < K.p-1 := by omega
  have r0 := K.rp
  have P0 := period_pos K
  have nz : K.r*K.P ≤ z := by
    have m := mul_le_mul_of_nonneg_right early.le P0.le
    linarith [mul_le_mul_of_nonneg_right K.speed hz.le]
  let t := invAge (K.p-1) z
  have t1 : 1 ≤ t := inv_cap _ hz z1
  let k := ⌊(t-1)/K.r⌋₊
  have low : (k:ℝ)*K.r ≤ t-1 :=
    (le_div_iff₀ r0).mp (Nat.floor_le (div_nonneg (by linarith) r0.le))
  have high : t-1 < ((k:ℝ)+1)*K.r := (div_lt_iff₀ r0).mp (Nat.lt_floor_add_one _)
  have ok : (k:ℝ) ≤ longCount K := by
    unfold longCount
    rw [le_div_iff₀ (by positivity)]
    have nz' : K.P*K.r^(K.p-1) ≤ z^(K.p-1) := by
      have s := pow_le_pow_left₀ (by positivity) nz (K.p-1)
      rw [mul_pow] at s
      linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ (period_real K) q0.ne')
        (pow_nonneg r0.le (K.p-1))]
    have h : (k:ℝ)*K.r ≤ 1/z^(K.p-1) := by change _ ≤ t; linarith
    rw [le_div_iff₀ (by positivity)] at h
    have m := mul_le_mul_of_nonneg_left nz' (by positivity : 0 ≤ (k:ℝ)*K.r)
    have eq : K.r^(K.p-1)*K.r = K.r^K.p := by rw [← pow_succ,show K.p-1+1=K.p by omega]
    linear_combination m + h - (k*K.P:ℝ)*eq
  exact ⟨k,ok,grid_slack hp r0 (unit_lt_one K).le
    (show 1 ≤ 1+k*K.r by exact le_add_of_nonneg_right (by positivity))
    (show 1+k*K.r ≤ t by linarith) (by linarith) rfl (phi_inv q0 hz).symm⟩

end Marginal
#print axioms Marginal.grid_slack
#print axioms Marginal.gridpoint_exists
