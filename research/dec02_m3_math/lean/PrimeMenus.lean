import MenuDigits
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int

/-! Existence of actual prime radices and integer separation in the reduced CRT numerator. -/
namespace M3PrimeMenus

open M3MenuDigits

theorem exists_prime_list (m K : ℕ) : ∃ ps : List ℕ, ps.length = m ∧ ps.Nodup ∧
    ∀ p ∈ ps, K ≤ p ∧ p.Prime := by
  induction m generalizing K with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ m ih =>
    obtain ⟨p, hK, hp⟩ := Nat.exists_infinite_primes K
    obtain ⟨ps, hlen, hnd, hall⟩ := ih (p+1)
    have hfresh : p ∉ ps := fun h => Nat.not_succ_le_self p (hall p h).1
    refine ⟨p :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hfresh, hnd⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hK, hp⟩
    · obtain ⟨hle, hpri⟩ := hall q hq
      exact ⟨by omega, hpri⟩

theorem prime_splits_int (p : ℕ) (hp : p.Prime) : primeSplits (p : ℤ) :=
  (Nat.prime_iff_prime_int.mp hp).2.2

theorem distinct_coprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))

def term (slope digit : ℕ → ℤ) (p : ℕ) : Term := ⟨p, slope p, digit p⟩

/-- The list may consist of just the visible coordinates after removing the hidden digit.
There are no primality or coprimality hypotheses on any integer coefficients. -/
theorem prime_list_gap (ps : List ℕ) (hnd : ps.Nodup) (hprime : ∀ p ∈ ps, p.Prime)
    (slope digit : ℕ → ℤ) (p : ℕ) (hmem : p ∈ ps)
    (hsl : -(p : ℤ) < slope p) (hsu : slope p < p) (hs : slope p ≠ 0)
    (hdl : -(p : ℤ) < digit p) (hdu : digit p < p) (hd : digit p ≠ 0) :
    projection (ps.map (term slope digit)) ≤ -1 ∨ 1 ≤ projection (ps.map (term slope digit)) := by
  have hp := hprime p hmem
  have hpos : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  have hinj : Function.Injective (term slope digit) := by
    intro i j hij
    exact Int.ofNat_inj.mp (congrArg Term.modulus hij)
  apply unit_gap _ (term slope digit p) (List.mem_map.mpr ⟨p, hmem, rfl⟩)
    (List.Nodup.map hinj hnd) hpos (prime_splits_int p hp) _ hsl hsu hs hdl hdu hd
  intro b hb hne hdiv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  have heq := (Nat.prime_dvd_prime_iff_eq hp (hprime q hq)).mp (Int.natCast_dvd_natCast.mp hdiv)
  exact hne (congrArg (term slope digit) heq.symm)

/-- One choice of as many primes as requested works for all signed digit and slope functions. -/
theorem exists_separating_radices (m K : ℕ) : ∃ ps : List ℕ,
    ps.length = m ∧ ps.Nodup ∧ (∀ p ∈ ps, K ≤ p ∧ p.Prime) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → p.Coprime q) ∧
    ∀ (visible : List ℕ), visible.Nodup → (∀ p ∈ visible, p ∈ ps) →
    ∀ (slope digit : ℕ → ℤ) (p : ℕ), p ∈ visible →
      -(p : ℤ) < slope p → slope p < p → slope p ≠ 0 →
      -(p : ℤ) < digit p → digit p < p → digit p ≠ 0 →
      projection (visible.map (term slope digit)) ≤ -1 ∨
      1 ≤ projection (visible.map (term slope digit)) := by
  obtain ⟨ps, hlen, hnd, hall⟩ := exists_prime_list m K
  refine ⟨ps, hlen, hnd, hall, ?_, ?_⟩
  · exact fun p hp q hq => distinct_coprime _ _ (hall p hp).2 (hall q hq).2
  · intro visible hv hsub
    exact prime_list_gap visible hv (fun p hp => (hall p (hsub p hp)).2)

#print axioms exists_prime_list
#print axioms prime_splits_int
#print axioms distinct_coprime
#print axioms prime_list_gap
#print axioms exists_separating_radices

end M3PrimeMenus
