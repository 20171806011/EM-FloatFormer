import PrimeMenus
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

/-! Quantitative prime lists for the fixed-size and growing-size menu codes. -/
namespace M3PrimeMenus

/-- Bertrand places the successive prime radices in disjoint dyadic intervals. -/
theorem dyadic_prime_list (m K : ℕ) (hK : 0 < K) :
    ∃ ps : List ℕ, ps.length = m ∧ ps.Nodup ∧
      ∀ p ∈ ps, K < p ∧ p ≤ 2^m * K ∧ p.Prime := by
  induction m with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ m ih =>
    obtain ⟨ps, hlen, hnd, hall⟩ := ih
    have hpow : 0 < 2^m := by positivity
    obtain ⟨p, hp, hlow, hhigh⟩ := Nat.exists_prime_lt_and_le_two_mul (2^m*K)
      (Nat.mul_pos hpow hK).ne'
    have hfinish : 2 * (2^m*K) = 2^(m+1)*K := by rw [pow_succ]; ring
    have hk' : K ≤ 2^m*K := Nat.le_mul_of_pos_left _ hpow
    have hnew : p ∉ ps := fun h => (Nat.not_lt_of_ge (hall p h).2.1) hlow
    refine ⟨p :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hnew,hnd⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hk'.trans_lt hlow, hfinish ▸ hhigh, hp⟩
    · obtain ⟨hqK,hqb,hqprime⟩ := hall q hq
      exact ⟨hqK, hqb.trans (hlow.le.trans (hfinish ▸ hhigh)), hqprime⟩

private theorem quadratic_le_two_pow (K : ℕ) (hk : 8 ≤ K) : 2*K^2 ≤ 2^K := by
  induction K, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      2*(k+1)^2 ≤ 2*(2*k^2) := by nlinarith only [Nat.mul_le_mul_right k hk, hk]
      _ ≤ 2*(2^k) := Nat.mul_le_mul_left 2 ih
      _ = 2^(k+1) := by rw [pow_succ (2 : ℕ) k, Nat.mul_comm]

/-- A finite threshold for the slowly growing menu construction.
Chebyshev's count gives at least 2K primes up to 2K² once K ≥ 8. -/
theorem quadratic_prime_list (m K : ℕ) (hK : 8 ≤ K) (hm : m ≤ K) :
    ∃ ps : List ℕ, ps.length = m ∧ ps.Nodup ∧
      ∀ p ∈ ps, K < p ∧ p ≤ 2*K^2 ∧ p.Prime := by
  let n := 2*K^2
  have hKpos : 0 < K := by omega
  have hn : 4 ≤ n := by dsimp [n]; nlinarith [Nat.mul_le_mul hK hK]
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hsmall : (n : ℝ) ≤ (2:ℝ)^K := by exact_mod_cast quadratic_le_two_pow K hK
  have hlog : Real.log (n:ℝ) ≤ (K:ℝ)*Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log (by linarith : (0:ℝ) < n) hsmall
  have hcount : 2*K ≤ n.primeCounting := by
    have hmid : (2:ℝ)*K ≤ n*Real.log 2 / Real.log n := by
      apply (le_div_iff₀ (Real.log_pos hnreal)).mpr
      calc
        (2:ℝ)*K*Real.log n ≤ 2*K*(K*Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = n*Real.log 2 := by dsimp [n]; push_cast; ring
    exact_mod_cast hmid.trans (Chebyshev.pi_ge_of_four_le hn)
  have hcardK : K.primesLE.card ≤ K := by
    have hsub : K.primesLE ⊆ Finset.Icc 1 K := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt.le,
        Nat.le_of_mem_primesLE hp⟩
    simpa using Finset.card_le_card hsub
  have hc := Finset.card_le_card_sdiff_add_card (s := n.primesLE) (t := K.primesLE)
  rw [Nat.primesLE_card_eq_primeCounting n] at hc
  obtain ⟨t, ht, hlen⟩ := Finset.exists_subset_card_eq
    (show m ≤ (n.primesLE \ K.primesLE).card by omega)
  refine ⟨t.toList, by simpa using hlen, t.nodup_toList, ?_⟩
  intro p hp
  obtain ⟨hpn,hpk⟩ := Finset.mem_sdiff.mp (ht (Finset.mem_toList.mp hp))
  obtain ⟨hple,hprime⟩ := Nat.mem_primesLE.mp hpn
  have hl : K < p := lt_of_not_ge (fun hb => hpk (Nat.mem_primesLE.mpr ⟨hb,hprime⟩))
  exact ⟨hl,hple,hprime⟩

#print axioms dyadic_prime_list
#print axioms quadratic_prime_list

end M3PrimeMenus
