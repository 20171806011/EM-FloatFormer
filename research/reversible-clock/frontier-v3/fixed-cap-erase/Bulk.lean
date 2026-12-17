import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

namespace FixedCapBulk

abbrev Trace := ℕ → ℕ → Prop
def Rise (s : Trace) : Prop := ∀ t i, 1 < i → ¬s t i → s (t+1) i → s t (i-1)
def Protect (s : Trace) (p : ℕ) : Prop :=
  ∀ t, 1 < p → s t p → ¬s (t+1) p → s t (p-1)

-- Initially no positive site below p is present. A fresh rise below it needs
-- at least as many time steps as the index of the rising site.
theorem rebuild (s : Trace) (hr : Rise s) (b p : ℕ)
    (hz : ∀ (i : ℕ), (0 < i) → (i < p) → ¬s b i) (n i : ℕ) (hi : 0 < i) (hip : i < p)
    (hit : s (b+n) i) : i≤n := by
  induction n generalizing i with
  | zero => exact False.elim (hz i hi hip (by simpa using hit))
  | succ n ih =>
    by_cases old : s (b+n) i
    · exact Nat.le_succ_of_le (ih i hi hip old)
    · by_cases small : i≤1
      · omega
      · have pred : s (b+n) (i-1) := hr (b+n) i (by omega) old (by simpa [Nat.add_assoc] using hit)
        have := ih (i-1) (by omega) (by omega) pred
        omega

theorem removeProtected (s : Trace) (hr : Rise s) (b p : ℕ)
    (hz : ∀ (i : ℕ), (0 < i) → (i < p) → ¬s b i) (hp : 1 < p) (h0 : s b p)
    (protectedSite : Protect s p) (n : ℕ) (gone : ¬s (b+n) p) : p≤n := by
  induction n with
  | zero => exact False.elim (gone (by simpa using h0))
  | succ n ih =>
    by_cases h : s (b+n) p
    · have h' : ¬s ((b+n)+1) p := by simpa [Nat.add_assoc] using gone
      have pred := protectedSite (b+n) hp h h'
      have := rebuild s hr b p hz n (p-1) (by omega) (by omega) pred
      omega
    · have := ih h
      omega

theorem badCellGap (s : Trace) (hr : Rise s) (b n p q k : ℕ)
    (hp : k < p) (hq : k < q) (hk : 0 < k) (hpq : p≠q) (h0 : s b p)
    (hz : ∀ (i : ℕ), (0 < i) → (i < p) → ¬s b i)
    (hz' : ∀ (i : ℕ), (0 < i) → (i < q) → ¬s (b+n) i) (endq : s (b+n) q)
    (protectedSite : Protect s p) : k≤n := by
  by_cases h : p < q
  · have t := removeProtected s hr b p hz (by omega) h0 protectedSite n (hz' p (by omega) h)
    omega
  · have t := rebuild s hr b p hz n q (by omega) (by omega) endq
    omega

-- If a previously empty suffix becomes occupied, the introduced site is
-- exactly its left endpoint (all additions require the immediate predecessor).
theorem suffixOnset (s : Trace) (hr : Rise s) (t b j : ℕ) (hb : 0 < b)
    (hi : b≤j) (empty : ∀ k, b≤k → ¬s t k) (hj : s (t+1) j) : j=b := by
  by_contra h
  have pred := hr t j (by omega) (empty j hi) hj
  exact empty (j-1) (by omega) pred

theorem badMass (k b l cells cap : ℕ) (hl : k*b ≤ l)
    (hc : cells ≤ k+1+b) : k*(cells*cap) ≤ (k*(k+1)+l)*cap := by
  have h := Nat.mul_le_mul_left k hc
  rw [Nat.mul_add] at h
  have h' : k*cells≤k*(k+1)+l := by omega
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_right cap h'

-- Two active tiles both have the same priced energy density rho.  Mixture
-- by distance, not by number of instances, cancels the common price exactly.
theorem twoTile (a c e f u rho θ d : ℝ)
    (h1 : e+u*a=rho) (h2 : f+u*c=rho)
    (ht : θ*a+(1-θ)*c=d) : θ*e+(1-θ)*f=rho-u*d := by
  rw [← ht]
  have he : e = rho-u*a := by linarith
  have hf : f = rho-u*c := by linarith
  rw [he,hf]
  ring

theorem witnessPrices :
  (2:ℚ)*(4/3) + 2*(4/3) + 4/3 = 20/3 ∧
  ((2:ℚ)*(8/3)+2*(10/3)+4/3)/2 = 20/3 ∧
  (2:ℚ)*(3/4)=3/2 ∧ ((2:ℚ)*(3/4)+2*(3/5))/2=27/20 := by norm_num

theorem witnessStraddle : (27:ℝ)/20 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  have he := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

#print axioms rebuild
#print axioms removeProtected
#print axioms badCellGap
#print axioms suffixOnset
#print axioms badMass
#print axioms twoTile
#print axioms witnessPrices
#print axioms witnessStraddle
end FixedCapBulk
