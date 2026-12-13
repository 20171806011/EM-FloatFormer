import CoinGate
import CoinSide
import CoinPremium

noncomputable section
namespace Needle

variable {D : Device Tag} {t m k : ℕ}

def Pairs (D : Device Tag) (t m k : ℕ) :=
  ∀ i < k, Wired D (t+(m+m)*i) m true ∧ Wired D (t+(m+m)*i+m) m false

theorem buy_pairs (p : Pairs D t m k) (u : 0 < m) (r : Ready D t) :
    Ready D (t+(m+m)*k) ∧
    risk D mix truth (t+(m+m)*k) ≤
        (1-(3/4:ℝ)^m)^k * risk D mix truth t + k*(1/4:ℝ)^m / 2 ∧
    ∀ n, extra D t ((m+m)*k+n) ≤ k*(1/4:ℝ)^m/2 + extra D (t+(m+m)*k) n := by
  induction k with
  | zero => simp [r]
  | succ k ih =>
    obtain ⟨v,f,s⟩ := ih (fun i e => p i (by omega))
    obtain ⟨a,b⟩ := p k (by omega)
    obtain ⟨A,R⟩ := as_trial a u v
    obtain ⟨B,S⟩ := as_trial b u R
    have e : t+(m+m)*(k+1) = t+(m+m)*k+m+m := by rw [Nat.mul_succ];omega
    rw [e]
    refine ⟨S,?_,?_⟩
    · have l : 0 ≤ 1-(3/4:ℝ)^m := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      have w : (0:ℝ) ≤ (3/4:ℝ)^m * k * (1/4:ℝ)^m := by positivity
      rw [pow_succ,Nat.cast_succ]
      linarith only [two_trials A B,mul_le_mul_of_nonneg_left f l,w]
    intro n
    rw [show (m+m)*(k+1)+n = (m+m)*k+(m+(m+n)) by rw [Nat.mul_succ];omega,Nat.cast_succ]
    linarith only [s (m+(m+n)),trial_premium A (m+n),trial_premium B n]

theorem waiting_price (m : ℕ) : (↑(2^m:ℕ):ℝ)*(1/4:ℝ)^m = (1/2:ℝ)^m := by
  push_cast
  rw [← mul_pow]
  norm_num

theorem pass_price (m : ℕ) :
    (1-(3/4:ℝ)^m)^(2^m:ℕ) ≤ (2/3:ℝ)^m := by
  let p := (3/4:ℝ)^m
  let N := (2^m:ℕ)
  have h : 0 ≤ p := by unfold p; positivity
  have k : 0 ≤ 1-p := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have a : (1-p)^N * (1+p)^N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg k (by positivity)) (by nlinarith)
  have b : (N:ℝ)*p ≤ (1+p)^N := by
    linarith only [one_add_mul_le_pow (show -2 ≤ p by linarith) N]
  have q : (N:ℝ)*p*(2/3:ℝ)^m = 1 := by
    unfold N p
    push_cast
    rw [← mul_pow,← mul_pow]
    norm_num
  have e := mul_le_mul_of_nonneg_left b (pow_nonneg k N)
  have y : (0:ℝ) < N*p := by unfold N p;positivity
  exact le_of_mul_le_mul_left (by rw [q,mul_comm];exact e.trans a) y

end Needle

#print axioms Needle.buy_pairs
#print axioms Needle.waiting_price
#print axioms Needle.pass_price
