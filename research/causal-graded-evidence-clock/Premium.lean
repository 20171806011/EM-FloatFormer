import Dual

noncomputable section
namespace Grade
open Finset
variable {n : ℕ}

def excess (f g : Fin n → ℝ) := ∑ i, max 0 (f i-g i)
def premium (k : Kernel n) (p : ℝ) (t : Tick) :=
  min (excess (row k p t .s) (row k p t .l)) (excess (row k p t .l) (row k p t .s))

theorem excess_eq (f g : Fin n → ℝ) :
    excess f g = (∑ i, f i) - ∑ i, min (f i) (g i) := by
  rw [excess,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (f i) (g i) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

theorem excess_nonneg (f g : Fin n → ℝ) : 0 ≤ excess f g :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem excess_pos (f g : Fin n → ℝ) : 0 < excess f g ↔ ∃ i, g i < f i := by
  constructor
  · intro h
    by_contra hn
    have hh : ∀ i, f i ≤ g i := fun i => le_of_not_gt fun hi => hn ⟨i,hi⟩
    have hz : excess f g = 0 :=
      sum_eq_zero fun i _ => max_eq_left (sub_nonpos.mpr (hh i))
    linarith
  · rintro ⟨i,hi⟩
    exact (lt_max_of_lt_right (sub_pos.mpr hi)).trans_le
      (single_le_sum (f:=fun j => max 0 (f j-g j)) (fun j _ => le_max_left _ _) (mem_univ i))

theorem branch_premium (k : Kernel n) (p : ℝ) (t : Tick) :
    preStart k p t = flexStart k p t + premium k p t := by
  unfold preStart flexStart premium
  rw [excess_eq,excess_eq]
  let f := row k p t .s
  let g := row k p t .l
  have he : (∑ i, min (g i) (f i)) = ∑ i, min (f i) (g i) :=
    sum_congr rfl fun i _ => min_comm _ _
  rw [he]
  rcases le_total (∑ i, f i) (∑ i, g i) with h|h
  · rw [min_eq_left h,min_eq_left (sub_le_sub h le_rfl)]
    ring
  rw [min_eq_right h,min_eq_right (sub_le_sub h le_rfl)]
  ring

theorem premium_pos (k : Kernel n) (p : ℝ) (t : Tick) :
    0 < premium k p t ↔ (∃ i, row k p t .l i < row k p t .s i) ∧
      ∃ j, row k p t .s j < row k p t .l j := by
  rw [premium,lt_min_iff,excess_pos,excess_pos]

theorem long_fallback (k : Kernel n) (p : ℝ) :
    preStart k p .l = flexStart k p .l := by
  have h : ∀ i, row k p .l .s i ≤ row k p .l .l i := by
    intro i
    have e : row k p .l .l i = charge k p .l i none := by simp [row,fits,dur]
    rw [e]
    exact row_stop _ _ _ _ _
  unfold preStart flexStart
  rw [min_eq_left (sum_le_sum fun i _ => h i)]
  exact congrArg (fun x => p*bill .l+x) (sum_congr rfl fun i _ => (min_eq_left (h i)).symm)

theorem clip_gap (a b e : ℝ) (he : 0 ≤ e) :
    min (a+e) b - min a b = min e (max 0 (b-a)) := by
  rcases le_total b a with h|h
  · rw [min_eq_right (show b ≤ a+e by linarith),min_eq_right h,
      max_eq_left (sub_nonpos.mpr h),min_eq_right he,sub_self]
  rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
  rcases le_total (a+e) b with h1|h1
  · rw [min_eq_left h1,min_eq_left (show e ≤ b-a by linarith)]
    ring
  rw [min_eq_right h1,min_eq_right (show b-a ≤ e by linarith)]

theorem root_premium (k : Kernel n) (p : ℝ) :
    pre k p - flex k p =
      min (premium k p .s) (max 0 (min (1/3) (flexStart k p .l)-flexStart k p .s)) := by
  have h : ∀ a b c : ℝ, min a (min b c) = min b (min a c) := by
    intro a b c
    rw [← min_assoc,min_comm a b,min_assoc]
  rw [pre,flex,h,h (1/3) (flexStart k p .s),long_fallback,branch_premium k p .s]
  exact clip_gap _ _ _ (le_min (excess_nonneg _ _) (excess_nonneg _ _))

theorem root_iff (k : Kernel n) (p : ℝ) :
    flex k p < pre k p ↔
      ((∃ i, row k p .s .l i < row k p .s .s i) ∧
        ∃ j, row k p .s .s j < row k p .s .l j) ∧
      flexStart k p .s < min (1/3) (flexStart k p .l) := by
  rw [← sub_pos,root_premium,lt_min_iff,premium_pos,lt_max_iff]
  simp

theorem pre_ge_flex (k : Kernel n) (p : ℝ) : flex k p ≤ pre k p := by
  apply sub_nonneg.mp
  rw [root_premium]
  exact le_min (le_min (excess_nonneg _ _) (excess_nonneg _ _)) (le_max_left _ _)

def bsc (e : Tick → ℝ) : Kernel 2 := fun t =>
  ![(1-e t,e t),(e t,1-e t)]

theorem bayes_flip (x y : ℝ) : bayes (x,y) = bayes (y,x) := by
  simp [bayes,min_comm,add_comm]

theorem bsc_symmetry (e : Tick → ℝ) (p : ℝ) (t u : Tick) :
    row (bsc e) p t u 0 = row (bsc e) p t u 1 := by
  have he : ∀ a, charge (bsc e) p t 0 a = charge (bsc e) p t 1 a := by
    intro a
    cases a with
    | none => simpa [charge,branchRisk,first,branchEnergy,bsc] using bayes_flip ((1-e t)/2) (e t/2)
    | some v =>
      simp [charge,branchRisk,first,step,branchEnergy,weight,bsc,Fin.sum_univ_two]
      rw [bayes_flip ((1-e t)/2*(1-e v)) (e t/2*e v),
        bayes_flip ((1-e t)/2*e v) (e t/2*(1-e v))]
      ring
  simp only [row,he]

theorem bsc_no_gain (e : Tick → ℝ) (p : ℝ) :
    flex (bsc e) p = pre (bsc e) p := by
  apply le_antisymm (pre_ge_flex _ _)
  by_contra hh
  obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,_⟩ := (root_iff _ _).mp (lt_of_not_ge hh)
  have hs : ∀ t, ∀ k : Fin 2, row (bsc e) p .s t k = row (bsc e) p .s t 1 := by
    intro t k
    fin_cases k
    · exact bsc_symmetry _ _ _ _
    rfl
  rw [hs .l i,hs .s i] at hi
  rw [hs .l j,hs .s j] at hj
  exact not_lt.mpr hi.le hj

end Grade
#print axioms Grade.excess_eq
#print axioms Grade.excess_nonneg
#print axioms Grade.excess_pos
#print axioms Grade.branch_premium
#print axioms Grade.premium_pos
#print axioms Grade.long_fallback
#print axioms Grade.clip_gap
#print axioms Grade.root_premium
#print axioms Grade.root_iff
#print axioms Grade.pre_ge_flex
#print axioms Grade.bayes_flip
#print axioms Grade.bsc_symmetry
#print axioms Grade.bsc_no_gain
