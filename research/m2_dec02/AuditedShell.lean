import CertifiedShell
import InnerNode
import Variation

open MeasureTheory

namespace M2Closure

def low (hs : List Nat) (j : ℕ) : ℚ := (hs.getD j 0 : ℚ) / 10^12
def correctionUnits : Nat := M2Variation.ceilDiv (171^2 * 10^12) (4 * 50^2 * 1024^2)
def corr : ℚ := (correctionUnits : ℚ) / 10^12
def upper (hs : List Nat) (j : ℕ) : ℚ :=
  ((M2Variation.ceilDiv (10^24) (hs.getD j 0 - correctionUnits) : Nat) : ℚ) / 10^12
def shellStep : ℚ := 171/(50*1024)
def ceilingCost : ℚ := 224242185950591247/12800000000000000

theorem audited_shell (hs base : List Nat) (hb : M2Inner.gaussianBase 1 3072 = base)
    (hn : hs.length = 1025)
    (inner : M2Inner.audit base 0 (1/10000000) shellStep 1000000 hs = true)
    (inv : ∀ i : Fin 1025, 0 < low hs i - corr ∧ 1/(low hs i-corr) ≤ upper hs i)
    (total : (∑ j ∈ Finset.range 1024, shellStep*(upper hs j+upper hs (j+1))/2) ≤ ceilingCost) :
    (∫ z in (0:ℝ)..(171/50), 1/M2Gaussian.overlap (z+1/10000000)) ≤
      224242185950591247/12800000000000000 := by
  have nodes (i : ℕ) (hi : i ≤ 1024) : (low hs i : ℝ) ≤
      M2Gaussian.overlap (((1/10000000 : ℚ) + i*shellStep : ℚ) : ℝ) := by
    have hli : i < hs.length := by omega
    have hq : (i : ℚ) ≤ 1024 := by exact_mod_cast hi
    have h := M2Inner.audit_implies_overlap base hb 0 (1/10000000) shellStep 1000000 hs inner i hli
      (by simp [shellStep]; positivity) (by simp [shellStep]; linarith)
    have hget : hs.getD i 0 = hs[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
    have hlhs : (low hs i : ℝ) = M2Inner.value (hs[i] * 1000000) := by
      unfold low M2Inner.value M2Inner.scale
      rw [hget]
      push_cast
      ring
    rw [hlhs]
    simpa only [Nat.zero_add] using h
  have bound := shell_bound 1024 (1/10000000) shellStep corr (low hs) (upper hs)
    (by norm_num) (by norm_num [shellStep])
    (by decide +kernel) (by norm_num [shellStep]) nodes inv
  have cost : ((∑ j ∈ Finset.range 1024, shellStep*(upper hs j+upper hs (j+1))/2 : ℚ) : ℝ) ≤
      (ceilingCost : ℝ) := Rat.cast_le.mpr total
  have out := bound.trans cost
  have h1 : ((((1024 : ℕ) : ℚ) * shellStep : ℚ) : ℝ) = 171/50 := by
    unfold shellStep; push_cast; norm_num
  have h2 : ((1/10000000 : ℚ) : ℝ) = 1/10000000 := by
    push_cast; rfl
  have h3 : (ceilingCost : ℝ) = 224242185950591247/12800000000000000 := by
    unfold ceilingCost; push_cast; rfl
  simp_rw [h1, h2, h3] at out
  exact out

#print axioms audited_shell

end M2Closure
