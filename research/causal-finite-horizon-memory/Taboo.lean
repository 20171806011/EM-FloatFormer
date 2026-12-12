import Passage
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] [DecidableEq M]
variable {K : Kernel M} {A : Finset M} {h : M → ℝ} {f : Pay} {U : ℕ} {i : M}

def mark (i j : M) : ℝ := if j=i then 1 else 0
def residue (K : Kernel M) (A : Finset M) (h : M → ℝ) (U : ℕ) (i j : M) :=
  h j-h i*exitMass K (A.erase i) (mark i) U j

omit [Fintype M] in
theorem mark_nn (i j : M) : 0 ≤ mark i j := by unfold mark; split <;> norm_num

theorem remaining (b : Barrier K A h) (U : ℕ) (i j : M) :
    h i*exitMass K (A.erase i) (mark i) U j ≤ h j := by
  induction U generalizing j with
  | zero =>
    simp only [exitMass,mass,Nat.zero_add,Finset.sum_range_one,first]
    by_cases e : j=i
    · subst j; simp [mark]
    simp [mark,e,b.nn]
  | succ U ih =>
    by_cases q : j ∈ A.erase i
    · rw [exit_in _ _ U q,← avg_mul]
      exact (avg_mono _ ih).trans (b.above j (Finset.mem_of_mem_erase q))
    rw [exit_out _ _ _ q]
    by_cases e : j=i
    · subst j; simp [mark]
    simp [mark,e,b.nn]

theorem lower_residue (b : Barrier K A h) (U : ℕ) (i : M) :
    Barrier K (A.erase i) (residue K A h U i) := by
  refine ⟨fun j => sub_nonneg.mpr (remaining b U i j),?_⟩
  intro j q
  have inc : exitMass K (A.erase i) (mark i) U j ≤
      exitMass K (A.erase i) (mark i) (U+1) j := by
    unfold exitMass mass
    rw [Finset.sum_range_succ _ (U+1)]
    exact le_add_of_nonneg_right (first_nn _ _ (mark_nn i) _ _)
  rw [exit_in _ _ U q] at inc
  unfold residue
  rw [avg_sub,avg_mul]
  exact sub_le_sub (b.above _ (Finset.mem_of_mem_erase q))
    (mul_le_mul_of_nonneg_left inc (b.nn i))

theorem residue_self (K : Kernel M) (A : Finset M) (h : M → ℝ) (U : ℕ) (i : M) :
    residue K A h U i i = 0 := by
  rw [residue,exit_out _ _ _ (Finset.notMem_erase _ _)]
  simp [mark]

omit [DecidableEq M] in
theorem one_barrier (K : Kernel M) (A : Finset M) :
    Barrier K A (fun _ => 1) :=
  ⟨fun _ => zero_le_one,fun _ _ => (avg_const _ _).le⟩

def row (K : Kernel M) (A : Finset M) (U : ℕ) (i : M) : Return U where
  b n := avg (K i) (first K (A.erase i) (mark i) n)
  nn n := avg_lower _ (first_nn _ _ (mark_nn i) n)
  cap := by
    rw [mass_avg]
    apply avg_upper
    intro j
    have e := remaining (one_barrier K A) U i j
    simpa only [one_mul,exitMass] using e

theorem row_mass (K : Kernel M) (A : Finset M) (U : ℕ) (i : M) :
    mass U (row K A U i).b = avg (K i) (exitMass K (A.erase i) (mark i) U) :=
  mass_avg U _ _

theorem residue_avg (b : Barrier K A h) (U : ℕ) (a : i ∈ A) :
    avg (K i) (residue K A h U i) ≤ endWt (row K A U i)*h i := by
  unfold residue endWt
  rw [avg_sub,avg_mul,row_mass]
  linarith [b.above i a]

theorem split_score (K : Kernel M) (h : M → ℝ) (u : Cut U f) (_a : i ∈ A) :
    ∀ t j, score K A h U f t j =
      score K (A.erase i) (residue K A h U i) U f t j +
      score K (A.erase i) (mark i) U (fun n => score K A h U f n i) t j := by
  have w := score_cut K A h u i
  refine back (U:=U) ?_ ?_
  · intro t e j
    change (fun n => score K A h U f n j) t = _
    simp only [show score K A h U f t j = 0 from score_cut K A h u j t e,
      show score K (A.erase i) (residue K A h U i) U f t j = 0 from
        score_cut _ _ _ u j t e,
      show score K (A.erase i) (mark i) U (fun n => score K A h U f n i) t j = 0 from
        score_cut _ _ _ w j t e,add_zero]
  intro t _ ih j
  by_cases q : j ∈ A.erase i
  · rw [score_in _ _ u _ (Finset.mem_of_mem_erase q),score_in _ _ u _ q,score_in _ _ w _ q]
    rw [← avg_add]
    exact congrArg (avg (K j)) (funext (ih (t+1) (by omega)))
  rw [score_out _ _ _ _ _ q,score_out _ _ _ _ _ q]
  by_cases e : j=i
  · subst j
    rw [residue_self]
    simp [mark]
  have jn : j ∉ A := fun hj => q (Finset.mem_erase.mpr ⟨e,hj⟩)
  rw [score_out _ _ _ _ _ jn,residue,exit_out _ _ _ q]
  simp [mark,e]

theorem return_score (K : Kernel M) (h : M → ℝ) (u : Cut U f) (a : i ∈ A) (t : ℕ) :
    score K A h U f t i =
      avg (K i) (score K (A.erase i) (residue K A h U i) U f (t+1)) +
      mean U (row K A U i).b (fun k => score K A h U f (t+1+k) i) := by
  have e := funext (split_score K h u a (t+1))
  rw [score_in K h u _ a,e,avg_add]
  congr 1
  exact (mean_avg U (K i) (first K (A.erase i) (mark i))
    (fun k => score K A h U f (t+1+k) i)).symm

end Marginal.Horizon
#print axioms Marginal.Horizon.mark_nn
#print axioms Marginal.Horizon.remaining
#print axioms Marginal.Horizon.lower_residue
#print axioms Marginal.Horizon.residue_self
#print axioms Marginal.Horizon.one_barrier
#print axioms Marginal.Horizon.row_mass
#print axioms Marginal.Horizon.residue_avg
#print axioms Marginal.Horizon.split_score
#print axioms Marginal.Horizon.return_score
