import Register
noncomputable section
namespace Revision

variable {n r : ℕ} (g : 0 < r ∧ r < n) (x y : Vec n) (t : ℝ) (k : ℕ)

def represented (g : 0 < r ∧ r < n) (x : Vec n) : Observation n r → Vec n
  | none => chance g x none • physical g (depth n r) 0
  | some s =>
    (front g s.val x/(4*depth n r)) • physical g (s.val+1) 0 +
    (back g s.val x/(4*depth n r)) • physical g (s.val+1) (1/8)

theorem installed {x : Vec n} (v : Valid x) (o : Observation n r) :
    represented g x o = chance g x o • construct g x o := by
  cases o with
  | none => rfl
  | some k =>
    obtain ⟨a,b,_⟩ := calibrated g v k.val
    have f : 0 < depth n r := depth_positive g.2
    funext i
    simp only [represented,chance,construct,tagProb,physical,payload,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    field_simp
    ring

theorem front_add : front g k (x+y)=front g k x+front g k y := by
  unfold front; split <;> simp only [Pi.add_apply] <;> ring

theorem back_add : back g k (x+y)=back g k x+back g k y := by
  unfold back
  rw [front_add]
  split <;> simp only [Pi.add_apply] <;> ring

theorem chance_add : chance g (x+y) none=chance g x none+chance g y none := by
  have a (j : Tag n r) : tagProb g j (x+y)=tagProb g j x+tagProb g j y := by
    unfold tagProb
    rw [front_add,back_add]; ring
  simp only [chance,Pi.add_apply,a,Finset.sum_add_distrib]
  ring

theorem represented_add (o : Observation n r) :
    represented g (x+y) o=represented g x o+represented g y o := by
  cases o
  · rw [represented,chance_add,add_smul]; rfl
  funext i
  simp only [represented,front_add,back_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem front_mul : front g k (t • x)=t*front g k x := by
  unfold front; split <;> simp only [Pi.smul_apply,smul_eq_mul] <;> ring

theorem back_mul : back g k (t • x)=t*back g k x := by
  unfold back
  rw [front_mul]
  split <;> simp only [Pi.smul_apply,smul_eq_mul] <;> ring

theorem chance_mul : chance g (t • x) none=t*chance g x none := by
  have a (j : Tag n r) : tagProb g j (t • x)=t*tagProb g j x := by
    unfold tagProb
    rw [front_mul,back_mul]; ring
  simp only [chance,Pi.smul_apply,smul_eq_mul,a,← Finset.mul_sum]
  ring

theorem represented_mul (o : Observation n r) :
    represented g (t • x) o=t • represented g x o := by
  cases o
  · rw [represented,chance_mul,mul_smul]; rfl
  funext i
  simp only [represented,front_mul,back_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def instrument (g : 0 < r ∧ r < n) (o : Observation n r) : Vec n →ₗ[ℝ] Vec n where
  toFun z := represented g (moment z) o
  map_add' a b := by rw [moments_add,represented_add]
  map_smul' c a := by rw [moments_mul,represented_mul]; rfl

def momentMap (g : 0 < r ∧ r < n) (o : Observation n r) : Vec n →ₗ[ℝ] Vec n where
  toFun z := moment (represented g z o)
  map_add' a b := by rw [represented_add,moments_add]
  map_smul' c a := by rw [represented_mul,moments_mul]; rfl

theorem atom_decomp : (∑ i, x i • atom i)=x := by
  funext j
  simp [Finset.sum_apply,atom]

theorem from_atoms (L : Vec n →ₗ[ℝ] Vec n) :
    L x=∑ i, x i • L (atom i) := by
  calc
    _ = L (∑ i, x i • atom i) := by rw [atom_decomp]
    _ = _ := by simp [map_sum]

end Revision

#print axioms Revision.installed
#print axioms Revision.front_add
#print axioms Revision.back_add
#print axioms Revision.chance_add
#print axioms Revision.represented_add
#print axioms Revision.front_mul
#print axioms Revision.back_mul
#print axioms Revision.chance_mul
#print axioms Revision.represented_mul
#print axioms Revision.atom_decomp
#print axioms Revision.from_atoms
