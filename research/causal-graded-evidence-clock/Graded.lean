import Reports

noncomputable section
namespace Grade
open Finset

def feeG : ℝ := 1/200
def P₄ : ℝ := 1111/9720
def gPre : Tree 6 := .start .s ![none,none,some .l,some .l,some .l,some .l]
def gFlex : Tree 6 := .start .s ![none,none,some .s,some .s,some .l,some .l]

theorem stop_zero {n : ℕ} (k : Kernel n) (t : Tick) (i : Fin n) :
    branchEnergy k t i none = 0 := rfl

theorem graded_legal : legal gPre ∧ fixed gPre ∧ legal gFlex ∧ ¬fixed gFlex := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i t; fin_cases i <;> cases t <;> norm_num [gPre,fits,dur]
  · exact ⟨.l,fun i => by fin_cases i <;> norm_num [gPre]⟩
  · intro i t; fin_cases i <;> cases t <;> norm_num [gFlex,fits,dur]
  · rintro ⟨t,h⟩
    have h2 := h 2
    have h4 := h 4
    cases t
    · norm_num [gFlex] at h4
    · norm_num [gFlex] at h2

theorem graded_attains :
    risk graded gPre = P₄ ∧ energy graded gPre = 85/18 ∧
    risk graded gFlex = P₄ ∧ energy graded gFlex = 40/9 := by
  norm_num [P₄,gPre,gFlex,risk,energy,graded_risk,graded_energy,stop_zero,
    unit,expected,bill,dur,Fin.sum_univ_six]

set_option maxHeartbeats 1200000 in
theorem graded_starts :
    preStart graded feeG .s = 2681/19440 ∧
    flexStart graded feeG .s = 1327/9720 ∧
    preStart graded feeG .l = 677/4860 := by
  norm_num [preStart,flexStart,row,charge,feeG,graded_risk,graded_energy,stop_zero,
    expected,unit,bill,dur,fits,Fin.sum_univ_six]

theorem graded_dual :
    pre graded feeG = P₄+feeG*(85/18) ∧ flex graded feeG = P₄+feeG*(40/9) ∧
    pre graded feeG - flex graded feeG = 1/720 ∧ (85:ℝ)/18-40/9 = 5/18 := by
  obtain ⟨h1,h2,h3⟩ := graded_starts
  have h4 := (long_fallback graded feeG).symm.trans h3
  simp only [pre,flex,h1,h2,h3,h4]
  norm_num [P₄,feeG]

theorem graded_caps {ι : Type} [Fintype ι] (q : ι → ℝ) (T : ι → Tree 6)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (ht : ∀ i, legal (T i))
    (hb : ∑ i, q i*risk graded (T i) ≤ P₄) :
    40/9 ≤ ∑ i, q i * energy graded (T i) ∧
    ((∀ i, fixed (T i)) → 85/18 ≤ ∑ i, q i * energy graded (T i)) := by
  have hp : 0 < feeG := by norm_num [feeG]
  obtain ⟨he,hf,_⟩ := graded_dual
  exact ⟨lottery_bound q T _ hq hs hp (fun i => flex_lower _ _ _ (ht i)) hf hb,
    fun h => lottery_bound q T _ hq hs hp (fun i => pre_lower _ _ _ (ht i) (h i)) he hb⟩

end Grade
#print axioms Grade.stop_zero
#print axioms Grade.graded_legal
#print axioms Grade.graded_attains
#print axioms Grade.graded_starts
#print axioms Grade.graded_dual
#print axioms Grade.graded_caps
