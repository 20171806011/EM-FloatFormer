import CertifiedShell
import Quadrature
import InnerNode

open MeasureTheory

namespace M2Closure.Historical

def height (hs : List Nat) (i : ℕ) : ℚ := (hs.getD i 0 : ℚ)/10^18
def shellUp (hs : List Nat) (i : ℕ) : ℚ := (M2Quadrature.inverseCeil (hs.getD i 0) : ℚ)/10^18
def shellD : ℚ := 171/12800
def tentD : ℚ := 11/2048
def oldEta : ℚ := 1/100000

private theorem height_sound (hs base : List Nat) (n : ℕ) (d : ℚ)
    (hb : M2Inner.gaussianBase 1 3072 = base) (hn : hs.length = n+1)
    (audit : M2Inner.audit base 0 oldEta d 1 hs = true)
    (hd : 0 ≤ d) (hend : oldEta+n*d ≤ 6) (i : ℕ) (hi : i ≤ n) :
    (height hs i : ℝ) ≤ M2Gaussian.overlap ((oldEta+i*d : ℚ) : ℝ) := by
  have hli : i < hs.length := by omega
  have hq : (i:ℚ) ≤ n := by exact_mod_cast hi
  have h := M2Inner.audit_implies_overlap base hb 0 oldEta d 1 hs audit i hli
    (by simp only [Nat.zero_add]; unfold oldEta; positivity)
    (by simp only [Nat.zero_add]; exact (add_le_add_right (mul_le_mul_of_nonneg_right hq hd) _).trans hend)
  have hlhs : (height hs i : ℝ) = M2Inner.value (hs[i] * 1) := by
    unfold height M2Inner.value M2Inner.scale
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli]
    simp only [Option.getD_some, mul_one]
    push_cast
    ring
  rw [hlhs]
  simpa only [Nat.zero_add] using h

theorem shell (hs base : List Nat) (hb : M2Inner.gaussianBase 1 3072 = base)
    (hn : hs.length = 257) (audit : M2Inner.audit base 0 oldEta shellD 1 hs = true)
    (inv : ∀ i : Fin 257, 0 < height hs i - shellD^2/4 ∧
      1/(height hs i - shellD^2/4) ≤ shellUp hs i)
    (cost : (∑ j ∈ Finset.range 256, shellD*(shellUp hs j + shellUp hs (j+1))/2) ≤
      224317133072661453965919/12800000000000000000000) :
    (∫ z in (0:ℝ)..(171/50), 1/M2Gaussian.overlap (z+1/100000)) ≤
      224317133072661453965919/12800000000000000000000 := by
  have h := shell_bound 256 oldEta shellD (shellD^2/4) (height hs) (shellUp hs)
    (by norm_num [oldEta]) (by norm_num [shellD]) le_rfl (by norm_num [oldEta,shellD])
    (height_sound hs base 256 shellD hb hn audit (by norm_num [shellD]) (by norm_num [oldEta,shellD])) inv
  have hc : ((∑ j ∈ Finset.range 256, shellD*(shellUp hs j + shellUp hs (j+1))/2 : ℚ) : ℝ) ≤
      224317133072661453965919/12800000000000000000000 := by
    refine ((Rat.cast_le (K := ℝ)).mpr cost).trans_eq ?_
    push_cast
    rfl
  have h1 : ((((256 : ℕ) : ℚ) * shellD : ℚ) : ℝ) = 171/50 := by
    unfold shellD; push_cast; norm_num
  have h2 : (oldEta : ℝ) = 1/100000 := by
    unfold oldEta; push_cast; rfl
  have out := h.trans hc
  simp_rw [h1, h2] at out
  exact out

def hats (n j l u : ℚ) : ℚ :=
  ((n-1-j)*(30*j^2+20*j+5)+20*j^2+10*j+2)*l +
  ((n-1-j)*(30*j^2+40*j+15)+10*j^2+10*j+3)*u

def th (hs : List Nat) (i : ℕ) := height hs i - tentD^2/4

theorem tent (hs base : List Nat) (hb : M2Inner.gaussianBase 1 3072 = base)
    (hn : hs.length = 1025) (audit : M2Inner.audit base 0 oldEta tentD 1 hs = true)
    (moment : (4273805665871673898407547006718653/527765581332480000000000000000000 : ℚ) ≤
      ∑ j ∈ Finset.range 1024, tentD^4*hats 1024 j (th hs j) (th hs (j+1))/60) :
    4273805665871673898407547006718653/527765581332480000000000000000000 ≤
      ∫ z in (0:ℝ)..(11/2), (11/2-z)*z^2*M2Gaussian.overlap (z+1/100000) := by
  have h := M2Quadrature.tent_mesh 1024 (tentD : ℝ) (oldEta : ℝ) (fun i => (th hs i : ℝ))
    (by unfold tentD; push_cast; norm_num)
    (by unfold oldEta; push_cast; norm_num)
    (by unfold oldEta tentD; push_cast; norm_num) (fun i hi => by
      have hn' := height_sound hs base 1024 tentD hb hn audit (by norm_num [tentD])
        (by norm_num [oldEta,tentD]) i hi
      simpa [th, add_comm (oldEta : ℝ)] using hn')
  have hc : (4273805665871673898407547006718653/527765581332480000000000000000000 : ℝ) ≤
      ∑ j ∈ Finset.range 1024, (tentD:ℝ)^4*
        M2Quadrature.tentHat ((1024 : ℕ) : ℝ) j (th hs j) (th hs (j+1))/60 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr moment
    push_cast at hq
    refine hq.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hats M2Quadrature.tentHat
    push_cast
    rfl
  have h1 : ((1024 : ℕ) : ℝ) * (tentD : ℝ) = 11/2 := by
    unfold tentD; push_cast; norm_num
  have h2 : (oldEta : ℝ) = 1/100000 := by
    unfold oldEta; push_cast; rfl
  have out := hc.trans h
  simp_rw [h1, h2] at out
  exact out

#print axioms shell
#print axioms tent

end M2Closure.Historical
