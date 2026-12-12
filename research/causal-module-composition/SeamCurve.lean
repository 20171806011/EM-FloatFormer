import SeamCapacity

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {V M : Type} [Fintype M]

theorem binary_strict {r q : ℝ} (half : 1/2 ≤ r) (lt : r < q) (top : q < 1) :
    binaryCost q < binaryCost r := by
  have hp : 0 < r := by linarith
  have hq := hp.trans lt
  have hn : 0 < 1-r := by linarith
  have hl := Real.log_le_log hn (show 1-r ≤ r by linarith)
  have rise := mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr hl)
  have g := Real.log_lt_sub_one_of_pos (div_pos hp hq) (div_ne_one_of_ne lt.ne)
  rw [Real.log_div hp.ne' hq.ne'] at g
  have h := mul_lt_mul_of_pos_left g hq
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hq.ne',mul_one] at h
  have b := tangent_log (sub_pos.mpr top) hn
  unfold binaryCost
  linarith

theorem large_atom {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1)
    (F : Channel V M) (v : V) (h : entropy (F.p v) ≤ binaryCost q) :
    ∃ m, q ≤ F.p v m := by
  obtain ⟨z,_⟩ := channel_some F v
  obtain ⟨m,_,high⟩ := exists_max_image univ (F.p v) ⟨z,mem_univ z⟩
  have hm := low_entropy_atom half lt F v m (fun a => high a (mem_univ a)) h
  refine ⟨m,?_⟩
  by_contra! small
  exact not_lt.mpr ((split_entropy F v m).trans h) (binary_strict hm small lt)

/-- Once the number of records exceeds the label count, the collision level q
cannot be beaten at the binary-entropy budget. -/
theorem unavoidable_collision [Fintype V] {q r : ℝ} (half : 1/2 ≤ q) (lt : q < 1)
    (F : Channel V M) (h : ∀ v, entropy (F.p v) ≤ binaryCost q)
    (size : Fintype.card M < Fintype.card V) (win : Separating F r) : q ≤ r := by
  by_contra! lower
  have m : max r 0 < q := max_lt lower (by linarith)
  have hs : Short F (max r 0) 1 := by
    intro v
    obtain ⟨a,ha⟩ := large_atom half lt F v (h v)
    refine ⟨{a},singleton_subset_iff.mpr ((names_mem _ _ _).mpr (by linarith)),by simp,?_⟩
    rw [sum_singleton]
    exact m.trans_le ha
  exact (not_le.mpr size) (one_card (le_max_right _ _) (fun a b n =>
    (win a b n).trans (le_max_left _ _)) hs)

/-- Exact risk as the row-entropy budget varies. The fresh sampler is priced
by Shannon entropy of its output, not by the number of raw fair flips. -/
theorem entropy_curve (M : Type) [Fintype M] (n : ℕ) {η g q : ℝ}
    (hg : 0 < g) (hu : η+g ≤ 1/2) (half : 1/2 ≤ q) (lt : q < 1)
    (lo : Fintype.card M < n) (hi : n ≤ (Fintype.card M).choose 2) (r : ℝ) :
    realizableSize M n η g r (binaryCost q) ↔ q ≤ r := by
  constructor
  · rintro ⟨F,hf,hp⟩
    exact unavoidable_collision half lt F hf (by rw [Fintype.card_fin];exact lo)
      ((ordered_value hg hu F r).mp hp)
  · intro le
    obtain ⟨F,hf,hp⟩ := (at_threshold M n hg hu half lt).mpr
      (hi.trans (le_max_right _ _))
    refine ⟨F,hf,(ordered_value hg hu F r).mpr ?_⟩
    exact fun a b ne => ((ordered_value hg hu F q).mp hp a b ne).trans le

theorem binary_positive {q : ℝ} (half : 1/2 ≤ q) (lt : q < 1) :
    0 < binaryCost q := by
  have a : 0 < q := by linarith
  have b : 0 < 1-q := by linarith
  have l := Real.log_neg a lt
  have r := Real.log_neg b (show 1-q < 1 by linarith)
  unfold binaryCost
  linarith [mul_neg_of_pos_of_neg a l,mul_neg_of_pos_of_neg b r]

theorem zero_entropy_curve (M : Type) [Fintype M] [Nonempty M] (n : ℕ) {η g : ℝ}
    (hg : 0 < g) (hu : η+g ≤ 1/2) (lo : Fintype.card M < n) (r : ℝ) :
    realizableSize M n η g r 0 ↔ 1 ≤ r := by
  constructor
  · rintro ⟨F,hf,hp⟩
    by_contra! small
    let q := max r (1/2)
    have half : 1/2 ≤ q := le_max_right _ _
    have lt : q < 1 := max_lt small (by norm_num)
    have solve : realizableSize M n η g q 0 := by
      refine ⟨F,hf,(ordered_value hg hu F q).mpr ?_⟩
      exact fun a b ne => ((ordered_value hg hu F r).mp hp a b ne).trans (le_max_left _ _)
    exact not_le.mpr lo ((below_threshold M n hg hu half lt le_rfl
      (binary_positive half lt)).mp solve)
  · intro h
    let m : M := Classical.arbitrary M
    let F := deterministic (fun _ : Fin n => m)
    refine ⟨F,?_,(ordered_value hg hu F r).mpr (fun a b _ => (exposure_one F a b).trans h)⟩
    intro v
    exact (deterministic_cost m).le

end Seam

#print axioms Seam.binary_strict
#print axioms Seam.large_atom
#print axioms Seam.unavoidable_collision
#print axioms Seam.entropy_curve
#print axioms Seam.binary_positive
#print axioms Seam.zero_entropy_curve
