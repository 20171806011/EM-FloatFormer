import Schedule
noncomputable section
namespace Revision

variable {n : ℕ} {i j : Ix n} {x y z : Vec n} {t : ℝ}

def atom (i : Ix n) : Vec n := fun j => if i=j then 1 else 0
def high (n : ℕ) : Ix n := Fin.last n
def common (n : ℕ) : Vec n := fun j => (1-atom (high n) j)/n
def mass (x : Vec n) := ∑ i, x i
def Belief (x : Vec n) := (∀ i, 0 < x i) ∧ mass x=1

/-- Moment zero is total mass. The last moment is special-state
    mass minus half the total. Ordinary moments are probability contrasts. -/
def moment (x : Vec n) : Vec n := fun i =>
  if i=0 then mass x else if i=high n then x i-mass x/2 else x i-x 0

theorem indicator (i : Ix n) : mass (atom i)=1 := by simp [mass,atom]

theorem lifted (p : 0 < n) : high n ≠ 0 := by
  intro e
  have v := congrArg Fin.val e
  change n=0 at v
  omega

theorem common_mass (p : 0 < n) : mass (common n)=1 := by
  have k : (0:ℝ) < n := by positivity
  unfold mass common
  simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const]
  have e := indicator (high n)
  unfold mass at e
  rw [e]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast; field_simp; ring

theorem atom_nonneg (i j : Ix n) : 0 ≤ atom i j := by
  unfold atom; split <;> norm_num

theorem common_nonneg (j : Ix n) : 0 ≤ common n j := by
  simp only [common,atom]; split <;> simp

theorem common_positive (h : j ≠ high n) (p : 0 < n) : 0 < common n j := by
  simp [common,atom,Ne.symm h]; positivity

theorem common_high (n : ℕ) : common n (high n)=0 := by simp [common,atom]

def base (n : ℕ) := (1/2:ℝ) • atom (high n)+(1/2:ℝ) • common n
def axis (i : Ix n) := atom i-common n

theorem mass_add (x y : Vec n) : mass (x+y)=mass x+mass y := by
  simp [mass,Finset.sum_add_distrib]

theorem mass_sub (x y : Vec n) : mass (x-y)=mass x-mass y := by
  simp [mass,Finset.sum_sub_distrib]

theorem mass_mul (t : ℝ) (x : Vec n) : mass (t • x)=t*mass x := by
  simp [mass,Finset.mul_sum]

theorem moments_add (x y : Vec n) : moment (x+y)=moment x+moment y := by
  funext i
  simp only [moment,mass_add,Pi.add_apply]
  split_ifs <;> ring

theorem moments_mul (t : ℝ) (x : Vec n) : moment (t • x)=t • moment x := by
  funext i
  simp only [moment,mass_mul,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

theorem base_mass (p : 0 < n) : mass (base n)=1 := by
  rw [base,mass_add,mass_mul,mass_mul,indicator,common_mass p]
  norm_num

theorem axis_mass (p : 0 < n) (i : Ix n) : mass (axis i)=0 := by
  rw [axis,mass_sub,indicator,common_mass p,sub_self]

theorem moments_base (p : 0 < n) : moment (base n)=atom 0 := by
  funext i
  have k := lifted p
  rw [moment,base_mass p]
  by_cases a : i=0
  · simp [a,atom]
  by_cases b : i=high n
  · subst i
    simp [k,Ne.symm k,base,atom,common]
  simp [a,b,Ne.symm a,Ne.symm b,k,base,atom,common]

theorem moments_axis (p : 0 < n) (a : i ≠ 0) : moment (axis i) = atom i := by
  funext j
  have k := lifted p
  rw [moment,axis_mass p]
  by_cases u : j=0
  · simp [u,a,atom]
  by_cases v : j=high n
  · subst j
    simp [k,axis,common_high,atom]
  simp [u,v,Ne.symm v,k,axis,atom,common,a]

theorem moment_bound (b : Belief x) (i : Ix n) : -1 ≤ moment x i ∧ moment x i ≤ 1 := by
  have g (j : Ix n) : x j ≤ 1 := by
    rw [← b.2]
    exact Finset.single_le_sum (fun k _ => (b.1 k).le) (Finset.mem_univ _)
  rw [moment,b.2]
  split_ifs <;> constructor <;> linarith [g i,g 0,b.1 i,b.1 0]

end Revision

#print axioms Revision.indicator
#print axioms Revision.lifted
#print axioms Revision.common_mass
#print axioms Revision.atom_nonneg
#print axioms Revision.common_nonneg
#print axioms Revision.common_positive
#print axioms Revision.common_high
#print axioms Revision.mass_add
#print axioms Revision.mass_sub
#print axioms Revision.mass_mul
#print axioms Revision.moments_add
#print axioms Revision.moments_mul
#print axioms Revision.base_mass
#print axioms Revision.axis_mass
#print axioms Revision.moments_base
#print axioms Revision.moments_axis
#print axioms Revision.moment_bound
