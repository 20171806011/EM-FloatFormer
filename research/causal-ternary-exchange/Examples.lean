import Witness
import PostTwo
noncomputable section
namespace Tri

variable {u : ℝ} {n : ℕ}

def advance (u x y z : ℝ) := trial u (x+y+z) (3*max x (max y z))
def inspect (u X Y Z x y z : ℝ) :=
  max X (trial u x (max x (max y z))) +
  max Y (trial u y (max x (max y z))) +
  max Z (trial u z (max x (max y z)))

theorem free_branch (u : ℝ) (A B C : Event n) :
    free u (branch A B C)=advance u (free u A) (free u B) (free u C) := by rfl

theorem eval20 (p : 0 ≤ u) (A B C : Event 2) :
    value u 2 0 (branch A B C)=max (free u A+free u B+free u C)
      (advance u (value u 1 0 A) (value u 1 0 B) (value u 1 0 C)) := by
  have f : ∀ H : Event 2, value u 2 0 H=free u H := fun H => full p H 2 0 (by omega)
  change value u 2 0 (.fork _) = _
  rw [value,act,ite_eq_left (by omega : 0<(2:ℕ)),seen_zero,total]
  rw [f,f,f]
  rfl

theorem eval11 (p : 0 ≤ u) (A B C : Event 2) :
    value u 1 1 (branch A B C)=max
      (inspect u (free u A) (free u B) (free u C) (value u 1 0 A) (value u 1 0 B) (value u 1 0 C))
      (advance u (value u 0 1 A) (value u 0 1 B) (value u 0 1 C)) := by
  have f : ∀ H : Event 2, value u 1 1 H=free u H := fun H => full p H 1 1 (by omega)
  simp only [branch,value,total,top,act,seen,show 0<(1:ℕ) by omega,ite_true,three,
    Nat.sub_self,f,advance,direct,inspect]

theorem eval02 (p : 0 ≤ u) (A B C : Event 2) :
    value u 0 2 (branch A B C)=
      inspect u (free u A) (free u B) (free u C) (value u 0 1 A) (value u 0 1 B) (value u 0 1 C) := by
  have f : ∀ H : Event 2, value u 0 2 H=free u H := fun H => full p H 0 2 (by omega)
  simp only [branch,value,total,top,act,seen,show 0<(2:ℕ) by omega,ite_true,three,
    lt_self_iff_false,ite_false,show 2-1=(1:ℕ) by omega,f,inspect]

theorem face_values (p : 0 ≤ u) :
    free u (fan 0)=0 ∧ free u (fan 1)=1+2*u ∧ free u (fan 2)=2+u ∧ free u (fan 3)=3 := by
  have t : size (fan 0)=0 ∧ size (fan 1)=1 ∧ size (fan 2)=2 ∧ size (fan 3)=3 := by decide +kernel
  simp only [exact_face p,t.1,t.2.1,t.2.2.1,t.2.2.2]
  norm_num [oneEnd,trial]
  repeat' first | constructor | ring

theorem free_rows (p : 0 ≤ u) (q : u ≤ 1) :
    free u e0=0 ∧ free u e1=1+4*u+4*u^2 ∧ free u e4=4+4*u+u^2 ∧ free u e5=5+5*u-u^2 := by
  obtain ⟨l,r,s,t⟩ := face_values p
  simp only [e0,e1,e4,e5,row,free_branch,l,r,s,t,advance,max_self,
    max_eq_right (show 0 ≤ 1+2*u by linarith),max_eq_right (show 0 ≤ 2+u by linarith),
    max_eq_right (show 2+u ≤ 3 by linarith),max_eq_right (show (0:ℝ) ≤ 3 by norm_num),trial]
  repeat' first | constructor | ring

theorem counts_small : size e0=0 ∧ size e1=1 ∧ size e4=4 ∧ size e5=5 ∧
    pre e0=0 ∧ pre e1=3 ∧ pre e4=6 ∧ pre e5=9 ∧ post e0=0 ∧ post e1=5 ∧ post e4=8 ∧ post e5=9 := by
  decide +kernel

theorem pre_rows (p : 0 ≤ u) :
    value u 1 0 e0=0 ∧ value u 1 0 e1=1+2*u ∧ value u 1 0 e4=4+2*u ∧ value u 1 0 e5=5+4*u := by
  obtain ⟨i,j,k,l,r,s,t,v,_⟩ := counts_small
  simp only [single_pre p,i,j,k,l,r,s,t,v]
  norm_num [trial]
  repeat' first | constructor | ring

theorem post_rows (p : 0 ≤ u) :
    value u 0 1 e0=0 ∧ value u 0 1 e1=1+4*u ∧ value u 0 1 e4=4+4*u ∧ value u 0 1 e5=5+4*u := by
  obtain ⟨i,j,k,l,_,_,_,_,r,s,t,v⟩ := counts_small
  simp only [single_post p,i,j,k,l,r,s,t,v]
  norm_num [trial]
  repeat' first | constructor | ring

end Tri
end

#print axioms Tri.free_branch
#print axioms Tri.eval20
#print axioms Tri.eval11
#print axioms Tri.eval02
#print axioms Tri.face_values
#print axioms Tri.free_rows
#print axioms Tri.counts_small
#print axioms Tri.pre_rows
#print axioms Tri.post_rows
