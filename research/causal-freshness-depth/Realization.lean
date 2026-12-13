import Homogeneous
noncomputable section
namespace Revision

variable {n r : ℕ} (g : 0 < r ∧ r < n)

def kernel (g : 0 < r ∧ r < n) (i : Ix n) (o : Observation n r) (j : Ix n) :=
  instrument g o (atom i) j

theorem kernel_positive (i : Ix n) (o : Observation n r) (j : Ix n) :
    0 < kernel g i o j := by
  change 0 < represented g (moment (atom i)) o j
  rw [installed g (valid_atom i)]
  exact mul_pos (chance_positive g (valid_atom i) o) ((positive_posterior g (valid_atom i) o).1 j)

theorem kernel_mass (i : Ix n) (o : Observation n r) :
    (∑ j, kernel g i o j) = chance g (moment (atom i)) o := by
  change mass (represented g (moment (atom i)) o) = _
  rw [installed g (valid_atom i),mass_mul,(positive_posterior g (valid_atom i) o).2,mul_one]

theorem kernel_stochastic (i : Ix n) :
    (∑ j, kernel g i none j)+(∑ k, ∑ j, kernel g i (some k) j)=1 := by
  simp only [kernel_mass]
  exact chance_sum g (valid_atom i)

theorem bayes_step {z : Vec n} (u : Belief z) (o : Observation n r) (j : Ix n) :
    (∑ i, z i*kernel g i o j)=chance g (moment z) o*construct g (moment z) o j := by
  have v : instrument g o z=chance g (moment z) o • construct g (moment z) o :=
    installed g (valid_moment u) o
  rw [from_atoms] at v
  simpa only [kernel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun v j

def action (g : 0 < r ∧ r < n) (o : Observation n r) : Square n :=
  fun i j => momentMap g o (atom j) i

theorem normalized_map {x : Vec n} (v : Valid x) (o : Observation n r) :
    mul (action g o) x = chance g x o • update g x o := by
  have f : momentMap g o x = chance g x o • update g x o := by
    change moment (represented g x o) = _
    rw [installed g v,moments_mul,actual_moment]
  rw [from_atoms] at f
  rw [← f]
  funext i
  simp only [mul,action,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem matrix_mul (K : Square n) (x : Vec n) (t : ℝ) :
    mul K (t • x)=t • mul K x := by
  funext i
  simp only [mul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def weight (g : 0 < r ∧ r < n) (x : Vec n) : List (Observation n r) → ℝ
  | [] => 1
  | o::a => weight g x a * chance g (evolve g x a) o

theorem weight_positive {x : Vec n} (v : Valid x) (w : List (Observation n r)) :
    0 < weight g x w := by
  induction w with
  | nil => exact zero_lt_one
  | cons o w ih => exact mul_pos ih (chance_positive g (valid_evolve g v w) o)

theorem true_path {x : Vec n} (v : Valid x) (w : List (Observation n r)) :
    path (action g) x w = weight g x w • evolve g x w := by
  induction w with
  | nil => simp [path,weight,evolve]
  | cons o w ih =>
    rw [path,ih,matrix_mul,normalized_map g (valid_evolve g v w),evolve,weight,mul_smul]

theorem true_support {x : Vec n} (v : Valid x) : Supported (action g) x := by
  intro w
  rw [true_path g v,Pi.smul_apply,smul_eq_mul,(valid_evolve g v w).1,mul_one]
  exact weight_positive g v w

theorem true_reports {t : ℝ} (v : Valid (line g 0 t)) (w : List (Observation n r)) (i : Ix n) :
    1/2+(path (action g) (line g 0 t) w i/path (action g) (line g 0 t) w 0)/4 =
    outcome g t w i := by
  rw [true_path g v,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    (valid_evolve g v w).1,mul_one,outcome]
  rw [mul_comm,mul_div_cancel_right₀ _ (weight_positive g v w).ne']

end Revision

#print axioms Revision.kernel_positive
#print axioms Revision.kernel_mass
#print axioms Revision.kernel_stochastic
#print axioms Revision.bayes_step
#print axioms Revision.normalized_map
#print axioms Revision.matrix_mul
#print axioms Revision.weight_positive
#print axioms Revision.true_path
#print axioms Revision.true_support
#print axioms Revision.true_reports
