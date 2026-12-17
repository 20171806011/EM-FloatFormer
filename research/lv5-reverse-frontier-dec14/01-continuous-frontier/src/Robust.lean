import Hellinger
import Geometry
import Resonance

noncomputable section
namespace QueryFrontier
open Finset Real

theorem safe_cancel_mass {p a : ℝ}
    (hp : p ≤ 1/3) (ha1 : a ≤ 1/256) :
    p+12*a < 1/2-6*a := by
  linarith

theorem near_two_mass {l q z a : ℝ}
    (h2 : 2 ≤ l) (h4 : l ≤ 4) (ha : 0 ≤ a) (ha1 : a ≤ 1/256)
    (h : (1-q)*l+q*l^2 = z*((1+l)/2)^3) (hz : 1-3*a ≤ z) :
    1/2 < q := by
  have hl : 1 < l := by linarith
  have hS0 : 0 ≤ ((1+l)/2)^3 := by positivity
  have hS1 : ((1+l)/2)^3 ≤ 125/8 := by
    have hv : (1+l)/2 ≤ (5/2:ℝ) := by linarith
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ (1+l)/2 by positivity) hv (n:=3)]
  have hM : 11/16 ≤ countTwoMass l := by
    unfold countTwoMass
    rw [le_div_iff₀ (by linarith : 0 < 8*l)]
    have hn : 0 ≤ (l-2)*(l+1/2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hF := (countTwo_moment hl).mpr (rfl : countTwoMass l = countTwoMass l)
  have hprod : 2 ≤ l^2-l := by
    have hnon := mul_nonneg (by linarith : 0 ≤ l-2) (by linarith : 0 ≤ l+1)
    nlinarith
  have hdelta : (countTwoMass l-q)*(l^2-l) ≤ 3*a*((1+l)/2)^3 := by
    have hBound := mul_le_mul_of_nonneg_right hz hS0
    calc
      _ = ((1-countTwoMass l)*l+countTwoMass l*l^2) - ((1-q)*l+q*l^2) := by ring
      _ ≤ _ := by rw [hF,h]; linarith only [hBound]
  by_contra hn
  have hlow : 3/16 ≤ countTwoMass l-q := by linarith only [hM,not_lt.mp hn]
  have hA := mul_le_mul hlow hprod (by norm_num : 0 ≤ (2:ℝ)) (by linarith : 0 ≤ countTwoMass l-q)
  have hB := mul_le_mul_of_nonneg_left hS1 (by linarith : 0 ≤ 3*a)
  nlinarith only [hA,hB,hdelta,ha1]

theorem uniform_weights {A : Type} [Fintype A] {p u : A → ℝ} {μ N d : ℝ}
    (hp : Dist p) (hu : Dist u) (hc : Cover p u) (hμ : 0 < μ) (hN : 0 < N)
    (hd : KL p u ≤ d) (hr : d < μ^2/(1024*N^2)) :
    ∀ a, |p a-u a| < (μ/16)/N := by
  intro a
  have h₁ : (TV1 p u)^2 ≤ 4*KL p u := weak_pinsker hp hu hc
  have h₂ : |p a-u a| ≤ TV1 p u := by
    unfold TV1
    exact single_le_sum (fun a _ => abs_nonneg (p a-u a)) (mem_univ _)
  have h₃ : (|p a-u a|)^2 ≤ (TV1 p u)^2 := (sq_le_sq₀ (abs_nonneg _) (by linarith only [h₂,abs_nonneg (p a-u a)])).mpr h₂
  have he : 4 * (μ^2/(1024*N^2)) = ((μ/16)/N)^2 := by ring
  have hf : (|p a-u a|)^2 < ((μ/16)/N)^2 := by linarith only [h₁,h₃,hd,hr,he]
  exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hf

end QueryFrontier

