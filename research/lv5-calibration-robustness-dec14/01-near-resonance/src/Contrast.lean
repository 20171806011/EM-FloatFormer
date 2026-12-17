import Binary

noncomputable section
namespace Near
open Real QueryFrontier Finset

theorem dual_contrast {I : Type} [Fintype I] {p q : I → ℝ}
    (hp : Dist p) (hq : Dist q) (hs : Cover p q) {f : I → ℝ} {l b : ℝ}
    (h : ∀ i, |f i-b| ≤ l) :
    (∑ i, q i*f i) - l^2 ≤ KL p q + ∑ i, p i*f i := by
  have hi : ∀ i, (q i-p i)*(f i-b) ≤ |p i-q i| * l := by
    intro i
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_sub_comm (q i)]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hp.2, hq.2] at hh
  have hk := weak_pinsker hp hq hs
  unfold TV1 at hk
  nlinarith only [hk,hh,sq_nonneg ((∑ i, |p i-q i|) - 2*l)]

theorem cut_second {D c a b : ℝ}
    (h : 1/20/36 - (1/72:ℝ)^2 ≤ D + (a-2/5*b)/36)
    (hc : (a-2/5*b)/36 ≤ c) : 1/1000 < D+c := by
  linarith

theorem cut_last {D c a : ℝ}
    (h : 1/4/36 - (1/72:ℝ)^2 ≤ D + a/36)
    (hc : a/36 ≤ c) : 1/1000 < D+c := by
  linarith

theorem cut_six {D c a : ℝ}
    (h : 1/2/36 - (1/72:ℝ)^2 ≤ D+a/36)
    (hc : (a-33/80)/36 ≤ c) : 1/1000 < D+c := by
  linarith

theorem cut_middle {D c a b : ℝ}
    (h : 1/1024 - (1/128:ℝ)^2 ≤ D + (a-3/8*b)/64)
    (hc : (a-3/8*b)/64 ≤ c) : 15/16384 ≤ D+c := by
  linarith

theorem cut_balanced {D c : ℝ} (h : 0 ≤ D)
    (hc : (1/2-3/8)/160 ≤ c) : 39/50000 < D+c := by
  linarith

theorem cut_blind_first_eq {D c a : ℝ}
    (h : 1/4/128 - (1/256:ℝ)^2 ≤ D + a/128)
    (hc : a/128 ≤ c) : 1/1000 < D+c := by
  linarith

theorem cut_blind_first_ne {D c b : ℝ}
    (h : 1/2/120 - (1/240:ℝ)^2 ≤ D + b/120)
    (hc : (b-3/8)/120 ≤ c) : 1/1000 < D+c := by
  linarith

def linkage (a b z : ℝ) :=
  (b-3/8)/160 + ((8/3)*a-(16/15)*(b-3/8)-z)/1000

theorem cut_blind_second {D c a b z : ℝ}
    (h : linkage (1/4) (1/2) (1/2) - (1/250:ℝ)^2 ≤ D+linkage a b z)
    (hc : linkage a b z ≤ c) : 39/50000 < D+c := by
  unfold linkage at *
  linarith

theorem linkage_range :
    let c : ℝ := (1/160 + 3/5000 - 1/1000)/2
    |1/160 + 3/5000 - c| ≤ 1/250 ∧
    |1/160 - 16/15000 - c| ≤ 1/250 ∧
    |-1/1000 - c| ≤ 1/250 ∧ |0 - c| ≤ 1/250 := by
  norm_num

end Near

