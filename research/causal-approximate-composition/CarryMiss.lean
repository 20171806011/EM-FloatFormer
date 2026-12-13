import CarryBlindSpot

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {D J : Type} [Fintype D] [Fintype J] {r : ℝ}

theorem common_step (v : 0 < r) (g : D → ℝ) (p : ∀ i, 0 < g i) :
    ∃ (t : ℝ) (_ : TinyShift t), 0 < t ∧ t < r ∧ ∀ i, t ≤ g i := by
  let S := insert r (insert ((1:ℝ)/8) (univ.image g))
  have h : S.Nonempty := insert_nonempty _ _
  have m : ∀ x ∈ S, 0 < x := by
    intro x u
    simp only [S,mem_insert,mem_image,mem_univ,true_and] at u
    rcases u with rfl|rfl|⟨i,rfl⟩
    · exact v
    · norm_num
    exact p i
  let a := S.min' h
  have z : 0 < a := m _ (min'_mem S h)
  have u : a ≤ 1/8 := min'_le S _ (by simp [S])
  have w : a ≤ r := min'_le S _ (by simp [S])
  exact ⟨a/2,⟨by linarith,by linarith⟩,by linarith,by linarith,
    fun i => le_trans (by linarith : a/2 ≤ a) (min'_le S _ (by simp [S]))⟩

/-- The comparison family may use different supported prefixes and
different finite adaptive plans. The same table passes all of them. -/
theorem finite_miss (v : 0 < r) {I K : D → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (K i)]
    (C : ∀ i, Pair (I i)) (h : ∀ i, Shared (C i))
    (f : ∀ i, I i → Plan (K i)) (a : ∀ i j, Ready (f i j)) :
    ∃ (t : ℝ) (w : TinyShift t), 0 < t ∧ t < r ∧
      (∀ i, continuationValue (C i) (f i) (trialPair w) ≤
        continuationValue (C i) (f i) halfMirror + 1/8) ∧
      ¬ Feasible (trialSource w) fare 0 (trialGoal w (1/8)) Bool := by
  choose g p u using fun i => cool_context (C i) (h i) (f i) (a i)
  obtain ⟨t,w,k,z,y⟩ := common_step v g p
  refine ⟨t,w,k,z,fun i => ?_,?_⟩
  · linarith only [u i w,y i]
  · rw [width_two_value w _ (by norm_num)]
    linarith only [k]

/-- Even an arbitrary finite menu of supported vouchers, with every
legal monotone scoring rule, misses some three-rank source. -/
theorem source_needed (v : 0 < r) (H : D → Pair J) (h : ∀ i, Shared (H i)) :
    ∃ (t : ℝ) (w : TinyShift t), 0 < t ∧ t < r ∧
      ReportBudget (trialSource w) fare 0 (fun C => ∃ i, H i = C)
        (fun C => fixed halfMirror C+1/8) Bool ∧
      ¬ ReportBudget (trialSource w) fare 0 (fun _ : Pair Bool => True)
        (fun C => fixed halfMirror C+1/8) Bool := by
  choose g p u using fun i => cool_fixed (H i) (h i)
  obtain ⟨t,w,k,z,y⟩ := common_step v g p
  refine ⟨t,w,k,z,?_,?_⟩
  · rw [report_equivalent (trial_positive w) fare_strict]
    refine ⟨trialWrite,trialRead,trial_safe,?_⟩
    rw [trial_output]
    rintro C ⟨i,rfl⟩ _
    exact show fixed (trialPair w) (H i) ≤ fixed halfMirror (H i)+1/8 from
      by linarith only [u i w,y i]
  rw [report_universal (trial_positive w) fare_strict (by norm_num) one_shared]
  change ¬ Feasible (trialSource w) fare 0 (trialGoal w (1/8)) Bool
  rw [width_two_value w _ (by norm_num)]
  linarith only [k]

end Carry

#print axioms Carry.common_step
#print axioms Carry.finite_miss
#print axioms Carry.source_needed
