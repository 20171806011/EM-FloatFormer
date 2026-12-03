import InnerBounds
import GaussianTrapezoid

open Finset

namespace M2Inner

noncomputable def knot (k : Nat) : ℝ := (k : ℝ) / 384

private theorem knot_nonneg (k : Nat) : 0 ≤ knot k := by unfold knot; positivity

theorem base_sound {k : Nat} (hk : k ≤ 3072) :
    value (baseAt k) ≤ M2Gaussian.envelope (knot k) := by
  have hkq : (k : ℚ) ≤ 3072 := by exact_mod_cast hk
  have hsq := mul_self_le_mul_self (Nat.cast_nonneg (α := ℚ) k) hkq
  have bound : (k : ℚ)^2 / (2 * (mesh : ℚ)^2) ≤ 256 := by
    norm_num [mesh]
    nlinarith only [hsq]
  have hx := lowerExp_sound (by positivity : 0 ≤ (k:ℚ)^2/(2*(mesh:ℚ)^2)) bound
  have he : -(((k:ℚ)^2/(2*(mesh:ℚ)^2) : ℚ) : ℝ) = -(knot k ^ 2 / 2) := by
    unfold mesh knot
    push_cast
    ring
  rw [he] at hx
  exact hx

theorem gaussianBase_succ (k n : Nat) :
    gaussianBase k (n+1) = baseAt k :: gaussianBase (k+1) n := by
  simp [gaussianBase, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.add_left_comm, Nat.add_comm]

noncomputable def trueTail (f : Nat → ℝ) (k : Nat) : Nat → ℝ
  | 0 => 0
  | n+1 => (if n = 0 then f (k+1) else 2*f (k+1)) + trueTail f (k+1) n

theorem tail_eq (f : Nat → ℝ) (k n : Nat) :
    trueTail f k (n+1) = 2 * ∑ j ∈ range n, f (k+j+1) + f (k+n+1) := by
  induction n generalizing k with
  | zero => simp [trueTail]
  | succ n ih =>
    rw [trueTail, ih, Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_zero]
    simp only [Nat.add_left_comm, Nat.add_comm]
    ring

private theorem vadd (a b : Nat) : value (a+b) = value a + value b := by
  simp [value, add_div]

private theorem vdouble (a : Nat) : value (2*a) = 2*value a := by
  unfold value
  push_cast
  ring

theorem accumulate_sound (ratio : Nat) {y : ℝ} (hy : 0 ≤ y)
    (hr : value ratio ≤ Real.exp (-(y/768))) (k n curr acc : Nat)
    (hkn : k+n ≤ 3072) (hc : value curr ≤ Real.exp (-(knot k*(y/2)))) :
    value (accumulate ratio curr acc (gaussianBase (k+1) n)) ≤
      value acc + trueTail (fun j => M2Gaussian.inner y (knot j)) k n := by
  induction n generalizing k curr acc with
  | zero => simp [gaussianBase, accumulate, trueTail]
  | succ n ih =>
    let next := curr*ratio/scale
    let term := 2*baseAt (k+1)*next*scale/(scale^2+next^2)
    let delta := if n=0 then term else 2*term
    have ha : knot k*(y/2)+y/768=knot (k+1)*(y/2) := by
      unfold knot; push_cast; ring
    have hn : value next ≤ Real.exp (-(knot (k+1)*(y/2))) := by
      simpa only [ha] using advance hc hr
    have ht : value term ≤ M2Gaussian.inner y (knot (k+1)) :=
      sample_lower (mul_nonneg (knot_nonneg _) (by linarith)) (base_sound (by omega)) hn
    have he : (gaussianBase (k+1+1) n).isEmpty = decide (n=0) := by
      cases n <;> simp [gaussianBase]
    have hdelt : (if (gaussianBase (k+1+1) n).isEmpty then term else 2*term) = delta := by
      rw [he]
      by_cases h0 : n=0 <;> simp [delta, h0]
    have hd : value delta ≤ if n=0 then M2Gaussian.inner y (knot (k+1)) else
        2*M2Gaussian.inner y (knot (k+1)) := by
      by_cases hn0 : n=0
      · simpa [delta, hn0] using ht
      · simpa [delta, hn0, vdouble] using mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)
    have his := ih (k+1) next (acc+delta) (by omega) hn
    rw [gaussianBase_succ, accumulate]
    change value (accumulate ratio next (acc+(if (gaussianBase (k+1+1) n).isEmpty
      then term else 2*term)) (gaussianBase (k+1+1) n)) ≤ _
    rw [hdelt]
    change value (accumulate ratio next (acc+delta) (gaussianBase (k+1+1) n)) ≤ _
    rw [vadd] at his
    rw [trueTail]
    linarith only [his,hd]

private theorem trapezoid_algebra (T : Nat) (S E : ℝ) (h : value T ≤ 1+(2*S+E)) :
    (T:ℝ)/(2*384*(scale:ℝ)) ≤ (8/3072)*((1+E)/2+S) := by
  unfold value at h
  norm_num [scale] at h ⊢
  linarith only [h]

set_option maxHeartbeats 1200000 in
theorem twiceTrapezoid_sound {r : ℚ} (hr : 0 ≤ r) (hm : r ≤ 6) :
    (twiceTrapezoid (gaussianBase 1 3072) r : ℝ) / (2*384*(scale:ℝ)) ≤
      trapezoidal_integral (M2Gaussian.inner (r:ℝ)) 3072 0 8 := by
  have hyr : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hstep := lowerExp_sound (y:=r/(2*mesh)) (by positivity) (by norm_num [mesh]; linarith)
  have hs : value (lowerExp (r/(2*mesh))) ≤ Real.exp (-((r:ℝ)/768)) := by
    have he : ((r/(2*mesh) : ℚ) : ℝ) = (r:ℝ)/768 := by
      push_cast
      norm_num [mesh]
    rw [he] at hstep
    exact hstep
  have h := accumulate_sound _ hyr hs 0 3072 scale scale (by decide) (by
    norm_num [knot, value, scale])
  rw [tail_eq (fun j => M2Gaussian.inner (r:ℝ) (knot j)) 0 3071] at h
  have h₀ : M2Gaussian.inner (r:ℝ) 0 = 1 := by
    simp [M2Gaussian.inner, M2Gaussian.envelope, M2Gaussian.sech]
  have he : knot (0+3071+1) = 8 := by norm_num [knot]
  rw [he] at h
  have hs1 : value scale = 1 := by norm_num [value,scale]
  rw [hs1, show (0 : Nat) + 1 = 1 from rfl] at h
  have htrap_eq :
      trapezoidal_integral (M2Gaussian.inner (r:ℝ)) 3072 0 8 =
      (8 / 3072) * ((1 + M2Gaussian.inner (r:ℝ) 8) / 2 +
        ∑ j ∈ range 3071, M2Gaussian.inner (r:ℝ) (knot (0 + j + 1))) := by
    unfold trapezoidal_integral
    rw [h₀, sub_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    refine congrArg (fun S => (8 / 3072) * ((1 + M2Gaussian.inner (r:ℝ) 8) / 2 + S)) ?_
    refine Finset.sum_congr rfl fun i _ => congrArg (M2Gaussian.inner (r:ℝ)) ?_
    unfold knot
    push_cast
    ring
  rw [htrap_eq]
  have h' : value (twiceTrapezoid (gaussianBase 1 3072) r) ≤
      1 + (2 * ∑ j ∈ range 3071, M2Gaussian.inner (r:ℝ) (knot (0 + j + 1)) +
        M2Gaussian.inner (r:ℝ) 8) := h
  exact trapezoid_algebra (twiceTrapezoid (gaussianBase 1 3072) r)
    (∑ j ∈ range 3071, M2Gaussian.inner (r:ℝ) (knot (0 + j + 1)))
    (M2Gaussian.inner (r:ℝ) 8) h'

#print axioms base_sound
#print axioms gaussianBase_succ
#print axioms tail_eq
#print axioms accumulate_sound
#print axioms twiceTrapezoid_sound

end M2Inner
