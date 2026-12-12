import CarryJointWidth

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k : ℕ} [NeZero n] {x d : ℝ}

theorem next_cheap (n : ℕ) [NeZero n] (h : x < 1/3) (k : ℕ) (v : 2 ≤ k) :
    omitPrice n x k ≤ frontPrice n x k := by
  have a : (4:ℝ) ≤ 2^k := by
    convert (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) v) using 1
    norm_num
  exact mul_le_mul_of_nonneg_right (by linarith) (mass_pos n).le

theorem end_gap (n : ℕ) [NeZero n] (l : 0 ≤ x) (h : x < 1/3) (d : ℝ)
    (a : 2 ≤ blockEnd n x d) (b : blockEnd n x d+1 < n) :
    blockEnd n x d < singleEnd n x d := by
  let k := blockEnd n x d
  have w : frontPrice n x k ≤ d :=
    (last_iff (front_mono n l) (show 0 < k by unfold k;omega)
      (show k < n by unfold k;omega)).mpr le_rfl
  have y : Monotone (fun i => omitPrice n x (i-1)) :=
    fun _ _ p => omit_mono n l (Nat.sub_le_sub_right p _)
  exact (last_iff y (Nat.succ_pos k) b).mp ((next_cheap n h k a).trans w)

theorem two_count_ratio (a b c g k n : ℕ)
    (u : a ≤ b) (v : b < n) (p : 0 < b → 0 < a)
    (e : a ≤ c) (f : c ≤ b) (w : g < n)
    (z : 2 ≤ c → c+1 < n → c < b)
    (l : n - (a+g)/2 ≤ k) (r : n - (c+b)/2 ≤ k) :
    2*(n - (a+b)/2) < 3*k := by omega

variable (A : WindowList)

theorem common_ratio (k : ℕ) (all : ∀ C, A.accepts C → offerWidth A n C ≤ k) :
    2*listWidth A n < 3*k := by
  obtain ⟨U,r,z⟩ := early_witness A n
  obtain ⟨V,t,y⟩ := late_witness A n
  obtain ⟨l,_,_⟩ := tilt_spec A U r
  obtain ⟨q,h,_⟩ := tilt_spec A V t
  obtain ⟨u,v,p⟩ := list_ends A n
  have g : firstEnd A n V ≤ late A n := (ends n q (A.fee V)).1.trans_eq y
  apply two_count_ratio _ _ _ (lastEnd A n U) k n u v p (both_cuts A n V t).1 g
    (ends n l (A.fee U)).2.1
  · exact fun a b => (end_gap n q h (A.fee V) a b).trans_eq y
  · rw [← z]
    exact all U r
  rw [← y]
  exact all V t

/-- Only the common/individual quantifier changes. -/
theorem strict_three_halves {M : Type} [Fintype M]
    (all : ∀ C, A.accepts C → ReportBudget (geometricRow n) fare 0
      (fun D => D = C) (target A) M) :
    2*listWidth A n < 3*Fintype.card M :=
  common_ratio A _ (fun C h => (single_width A h).mp (all C h))

end Carry

#print axioms Carry.next_cheap
#print axioms Carry.end_gap
#print axioms Carry.two_count_ratio
#print axioms Carry.common_ratio
#print axioms Carry.strict_three_halves
