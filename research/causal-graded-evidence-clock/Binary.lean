import Premium

noncomputable section
namespace Grade
open Finset

def binary : Kernel 2
  | .s => ![(5/6,1/4),(1/6,3/4)]
  | .l => ![(38/45,2/9),(7/45,7/9)]
def P₂ : ℝ := 971/6480
def feeB : ℝ := 1/108
def adapt₂ : Tree 2 := .start .s ![some .s,some .l]
def full₂ : Tree 2 := .start .l ![some .s,some .s]
def quit₂ : Tree 2 := .start .l ![some .s,none]

theorem binary_proper : proper binary := by
  intro t
  cases t <;> norm_num [binary,Fin.sum_univ_two,Fin.forall_fin_succ]

theorem binary_garbling :
    (binary .s 0).1 = (47/48)*(binary .l 0).1+(1/24)*(binary .l 1).1 ∧
    (binary .s 0).2 = (47/48)*(binary .l 0).2+(1/24)*(binary .l 1).2 ∧
    (binary .s 1).1 = (1/48)*(binary .l 0).1+(23/24)*(binary .l 1).1 ∧
    (binary .s 1).2 = (1/48)*(binary .l 0).2+(23/24)*(binary .l 1).2 := by
  norm_num [binary]

theorem binary_confidences :
    posterior (first binary .s 0) = 3/13 ∧ posterior (first binary .s 1) = 9/11 ∧
    posterior (first binary .l 0) = 5/24 ∧ posterior (first binary .l 1) = 5/6 := by
  norm_num [posterior,first,weight,binary]

theorem binary_decide (t u : Tick) (i j : Fin 2) :
    decideAt (step (first binary t i) (binary u j)) =
      if i=j then (if i=0 then .zero else .one) else .defer := by
  cases t <;> cases u <;> fin_cases i <;> fin_cases j <;>
    norm_num [decideAt,first,binary,step]

theorem binary_choice :
    charge binary feeB .s 0 (some .s) < min (charge binary feeB .s 0 none) (charge binary feeB .s 0 (some .l)) ∧
    charge binary feeB .s 1 (some .l) < min (charge binary feeB .s 1 none) (charge binary feeB .s 1 (some .s)) ∧
    charge binary feeB .l 0 (some .s) < charge binary feeB .l 0 none ∧
    charge binary feeB .l 1 (some .s) = charge binary feeB .l 1 none := by
  norm_num [charge,feeB,branchRisk,branchEnergy,first,step,bayes,binary,bill,dur,weight,Fin.sum_univ_two]

theorem binary_legal :
    legal adapt₂ ∧ ¬fixed adapt₂ ∧ legal full₂ ∧ fixed full₂ ∧ legal quit₂ ∧ fixed quit₂ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i t; fin_cases i <;> cases t <;> norm_num [adapt₂,fits,dur]
  · rintro ⟨t,h⟩
    have h0 := h 0
    have h1 := h 1
    cases t
    · norm_num [adapt₂] at h1
    · norm_num [adapt₂] at h0
  · intro i t; fin_cases i <;> cases t <;> norm_num [full₂,fits,dur]
  · exact ⟨.s,fun i => by fin_cases i <;> norm_num [full₂]⟩
  · intro i t; fin_cases i <;> cases t <;> norm_num [quit₂,fits,dur]
  exact ⟨.s,fun i => by fin_cases i <;> norm_num [quit₂]⟩

theorem binary_attains :
    risk binary adapt₂ = P₂ ∧ energy binary adapt₂ = 775/144 ∧
    risk binary full₂ = 473/3240 ∧ energy binary full₂ = 35/6 ∧
    risk binary quit₂ = 127/810 ∧ energy binary quit₂ = 14/3 ∧
    (9/14)*risk binary full₂+(5/14)*risk binary quit₂ = P₂ ∧
    (9/14)*energy binary full₂+(5/14)*energy binary quit₂ = 65/12 := by
  norm_num [P₂,adapt₂,full₂,quit₂,risk,energy,branchRisk,branchEnergy,first,step,bayes,
    binary,bill,dur,weight,Fin.sum_univ_two]

set_option maxHeartbeats 1200000 in
theorem binary_dual :
    pre binary feeB = 1/5 ∧ flex binary feeB = 15527/77760 ∧
    pre binary feeB = P₂+feeB*(65/12) ∧ flex binary feeB = P₂+feeB*(775/144) := by
  norm_num [pre,flex,preStart,flexStart,row,charge,feeB,P₂,branchRisk,branchEnergy,
    first,step,bayes,binary,bill,dur,fits,weight,Fin.sum_univ_two]

theorem binary_caps {ι : Type} [Fintype ι] (q : ι → ℝ) (T : ι → Tree 2)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (ht : ∀ i, legal (T i))
    (hb : ∑ i, q i*risk binary (T i) ≤ P₂) :
    775/144 ≤ ∑ i, q i * energy binary (T i) ∧
    ((∀ i, fixed (T i)) → 65/12 ≤ ∑ i, q i * energy binary (T i)) := by
  have hp : 0 < feeB := by norm_num [feeB]
  obtain ⟨_,_,he,hf⟩ := binary_dual
  exact ⟨lottery_bound q T _ hq hs hp (fun i => flex_lower _ _ _ (ht i)) hf hb,
    fun h => lottery_bound q T _ hq hs hp (fun i => pre_lower _ _ _ (ht i) (h i)) he hb⟩

theorem binary_gap :
    pre binary feeB - flex binary feeB = 5/15552 ∧
    (65:ℝ)/12-775/144 = 5/144 := by
  rw [binary_dual.1,binary_dual.2.1]
  norm_num

end Grade
#print axioms Grade.binary_proper
#print axioms Grade.binary_garbling
#print axioms Grade.binary_confidences
#print axioms Grade.binary_decide
#print axioms Grade.binary_choice
#print axioms Grade.binary_legal
#print axioms Grade.binary_attains
#print axioms Grade.binary_dual
#print axioms Grade.binary_caps
#print axioms Grade.binary_gap
