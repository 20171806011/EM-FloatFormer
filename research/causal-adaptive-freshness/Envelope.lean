import Moves
noncomputable section
namespace Transcript

variable (r c : ℝ)

def box (u v : Bool) :=
  ((min (high r c u) (high r c v)+min (high r c u) (low r c v))+
   (min (low r c u) (high r c v)+min (low r c u) (low r c v)))/4

theorem labels (u v x y : Bool) :
    (four fun i j => min (modeled r c u x i) (modeled r c v y j))=box r c u v := by
  cases x <;> cases y <;> simp [four,av,modeled,box] <;> ring

theorem diagonal (q : r ≤ 1/2) (u : Bool) :
    box r c u u = (high r c u+3*low r c u)/4 := by
  have h := ordered_move r c q u
  rw [box,min_self,min_eq_right h,min_eq_left h,min_self]
  ring

theorem off_diag (k : 0 ≤ c) :
    box r c true false ≤ 1/4 ∧ box r c false true ≤ 1/4 := by
  have a : box r c true false=box r c false true := by
    unfold box
    rw [min_comm (high r c true) (high r c false),
      min_comm (high r c true) (low r c false),
      min_comm (low r c true) (high r c false),
      min_comm (low r c true) (low r c false)]
    ring
  suffices h : box r c true false ≤ 1/4 from ⟨h,a ▸ h⟩
  simp only [box,low,high,ite_true,Bool.false_eq_true,ite_false]
  linarith only [k,min_le_left (1-r-c) (1:ℝ),min_le_right (1-r-c) (0:ℝ),
    min_le_left (r-c) (1:ℝ),min_le_right (r-c) (0:ℝ)]

theorem bound_box (q : r ≤ 1/2) (k : 0 ≤ c) (u v : Bool) :
    box r c u v ≤ 1/4+bonus r c := by
  have x : 0 ≤ bonus r c := le_max_left _ _
  have y : r/2-c ≤ bonus r c := le_max_right _ _
  cases u <;> cases v
  · rw [diagonal r c q]; simp [high,low,x]
  · linarith [(off_diag r c k).2]
  · linarith [(off_diag r c k).1]
  rw [diagonal r c q]; simp [high,low];linarith

theorem fixed_pair_upper (q : r ≤ 1/2) (k : 0 ≤ c) (m n : Move) :
    (four fun i j => min (cash r c m i) (cash r c n j)) ≤ 1/4+bonus r c := by
  have y := four_mono fun i j => min_le_min (prune r c k m i) (prune r c k n j)
  rw [labels] at y
  exact y.trans (bound_box r c q k _ _)

def switchOn := decide (c < r/2)

theorem best_diagonal (q : r ≤ 1/2) :
    box r c (switchOn r c) (switchOn r c)=1/4+bonus r c := by
  rw [diagonal r c q]
  by_cases h : c < r/2
  · have x : 0 ≤ r/2-c := by linarith
    simp [switchOn,h,high,low,bonus,max_eq_right x]; ring
  have x : r/2-c ≤ 0 := by linarith
  simp [switchOn,h,high,low,bonus,max_eq_left x]

theorem reversed_labels (u i j : Bool) :
    (four fun b z => min (cash r c (standard u b) i) (cash r c (standard u z) j)) =
      box r c u u := by
  have sym (a b : Bool) : cash r c (standard u a) b=modeled r c u b a := by
    rw [exact_move];cases a <;> cases b <;> simp [modeled]
  simp only [sym]
  exact labels r c u u i j

end Transcript
end

#print axioms Transcript.labels
#print axioms Transcript.diagonal
#print axioms Transcript.off_diag
#print axioms Transcript.bound_box
#print axioms Transcript.fixed_pair_upper
#print axioms Transcript.best_diagonal
#print axioms Transcript.reversed_labels
