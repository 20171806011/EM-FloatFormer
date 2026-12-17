import EchoBound
open Finset
noncomputable section
namespace Echo
open scoped Classical

section Tape

variable {X Y K L T : Type} [Fintype X] [Fintype Y] [Fintype K]
  [Fintype L] [Fintype T]

omit [Fintype K] [Fintype L] in
theorem mix_total (H : X → Y → ℝ) (p : T → ℝ) (e : T → X → K)
    (a : T → K → Y → Bool → L) (d : T → X → L → Bool) :
    (∑ x, ∑ y, ∑ b, ∑ t, p t * signedScore H (e t) (a t) (d t) x y b) =
      ∑ t, p t * total H (e t) (a t) (d t) := by
  simp only [total,mul_sum]
  rw [sum_comm (s := (univ : Finset T))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := (univ : Finset T))]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem tape_bound [Nonempty X] [Nonempty Y] (H : X → Y → ℝ) (ho : Ortho H)
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (e : T → X → K) (a : T → K → Y → Bool → L) (d : T → X → L → Bool)
    (β : ℝ) (hb : 0 ≤ β)
    (h : ∀ x y b, β ≤ ∑ t, p t * signedScore H (e t) (a t) (d t) x y b) :
    2 * (Fintype.card X : ℝ) * β ^ 2 ≤ (Fintype.card K : ℝ) * Fintype.card L := by
  let M := 2 * (Fintype.card K : ℝ) * Fintype.card L * Fintype.card X * Fintype.card Y ^ 2
  have high : (∑ t, p t * total H (e t) (a t) (d t)) ≤ Real.sqrt M := by
    calc
      _ ≤ ∑ t, p t * Real.sqrt M := sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
          (two_write_bound H ho (e t) (a t) (d t))) (hp t)
      _ = _ := by rw [← sum_mul, hn, one_mul]
  have low : 2 * (Fintype.card X : ℝ) * Fintype.card Y * β ≤ Real.sqrt M := by
    calc
      _ = ∑ _ : X, ∑ _ : Y, ∑ _ : Bool, β := by simp; ring
      _ ≤ ∑ x, ∑ y, ∑ b, ∑ t, p t * signedScore H (e t) (a t) (d t) x y b :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun b _ => h x y b
      _ ≤ _ := by rw [mix_total]; exact high
  have hs := pow_le_pow_left₀ (by positivity) low 2
  rw [Real.sq_sqrt (by unfold M; positivity)] at hs
  have hx : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hy : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (Fintype.card X : ℝ) *
    Fintype.card Y ^ 2 by positivity)
  unfold M at hs
  linarith

theorem risk_bias (p : T → ℝ) (hn : ∑ t, p t = 1) (score : T → ℝ)
    {g δ : ℝ} (hg : 0 < g)
    (hr : (∑ t, p t * (g * (1 - score t) / 2)) ≤ δ) :
    1 - 2 * δ / g ≤ ∑ t, p t * score t := by
  have he : (∑ t, p t * (g * (1 - score t) / 2)) =
      g / 2 * (1 - ∑ t, p t * score t) := by
    calc
      _ = g / 2 * ∑ t, (p t - p t * score t) := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring
      _ = _ := by rw [sum_sub_distrib, hn]
  rw [he] at hr
  rw [sub_le_comm, le_div_iff₀ hg]
  linarith

theorem parity_budget (n : ℕ) (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (e : T → Bits n → K) (a : T → K → Bits n → Bool → L)
    (d : T → Bits n → L → Bool) {g δ : ℝ} (hg : 0 < g) (hd : 2 * δ ≤ g)
    (hr : ∀ x y b, (∑ t, p t * (g *
      (1 - signedScore walsh (e t) (a t) (d t) x y b) / 2)) ≤ δ) :
    2 ^ (n+1) * (1 - 2 * δ / g)^2 ≤ (Fintype.card K : ℝ) * Fintype.card L := by
  have hb : 0 ≤ 1 - 2 * δ / g := sub_nonneg.mpr ((div_le_iff₀ hg).mpr (by linarith))
  have hh := tape_bound walsh (walsh_orthogonal n) p hp hn e a d _ hb
    (fun x y b => risk_bias p hn
      (fun t => signedScore walsh (e t) (a t) (d t) x y b) hg (hr x y b))
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] at hh
  rw [pow_succ,mul_comm _ (2 : ℝ)]
  exact hh

theorem whole_bits (n k : ℕ) {g δ : ℝ} (hg : 0 < g) (hd : 8 * δ ≤ g)
    (h : 2 ^ (n+1) * (1 - 2 * δ / g)^2 ≤ (2 : ℝ)^k * 2^k) :
    n / 2 + 1 ≤ k := by
  have hb : (3 : ℝ) / 4 ≤ 1 - 2 * δ / g := by
    rw [le_sub_comm,div_le_iff₀ hg]
    linarith
  by_contra! bad
  have hpow : (2 : ℝ)^k * 2^k ≤ 2^n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (show k + k ≤ n by omega)
  have hl : (1 : ℝ) < 2 * (1 - 2 * δ / g)^2 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hb 2]
  have hc := mul_lt_mul_of_pos_left hl (show 0 < (2 : ℝ)^n by positivity)
  rw [pow_succ,mul_assoc] at h
  exact (not_lt_of_ge (h.trans hpow)) (by simpa only [mul_one] using hc)

end Tape
end Echo

#print axioms Echo.mix_total
#print axioms Echo.tape_bound
#print axioms Echo.risk_bias
#print axioms Echo.parity_budget
#print axioms Echo.whole_bits
