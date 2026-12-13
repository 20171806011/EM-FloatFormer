import Sharp
noncomputable section
namespace Revision

variable {n r m s : ℕ} {u : ℝ}

def bias (u : ℝ) := u/(1+u)-1/2
def prior (n : ℕ) (u : ℝ) :=
  (u/(1+u)) • atom (high n)+(1/(1+u)) • common n

theorem prior_ok (a : 0 < n) (p : 0 < u) : Belief (prior n u) := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases b : i=high n
    · rw [b]
      simp [prior,common_high,atom]; positivity
    simp only [prior,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (atom_nonneg _ _))
      (mul_pos (by positivity) (common_positive b a))
  rw [prior,mass_add,mass_mul,mass_mul,indicator,common_mass a]
  field_simp; ring

theorem prior_eq (g : 0 < r ∧ r < n) (p : 0 < u) : prior n u=physical g 0 (bias u) := by
  funext i
  simp only [physical,stage_first,shift,ite_true,zero_smul,Pi.zero_apply,axis,base,
    prior,bias,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  field_simp; ring

theorem prior_moment (g : 0 < r ∧ r < n) (p : 0 < u) :
    moment (prior n u)=line g 0 (bias u) := by rw [prior_eq g p,line_moments]

theorem valid_start (g : 0 < r ∧ r < n) (p : 0 < u) : Valid (line g 0 (bias u)) := by
  rw [← prior_moment g p]
  exact valid_moment (prior_ok (by omega) p)

theorem bias_inj {v : ℝ} (p : 0 < u) (q : 0 < v) (e : bias u = bias v) : u=v := by
  unfold bias at e
  have z := (div_eq_div_iff (by positivity : 1+u ≠ 0) (by positivity : 1+v ≠ 0)).mp
    (sub_left_inj.mp e)
  linarith

def multiplier (y : Fin s) : ℝ := 2*(y.val+1)/(s+1)
def channel (i : Ix n) (y : Fin s) : ℝ :=
  (if i=high n then multiplier y else 1)/s
def marg (u : ℝ) (y : Fin s) : ℝ := (1+u*multiplier y)/((1+u)*s)

theorem multiplier_pos (y : Fin s) : 0 < multiplier y := by unfold multiplier; positivity

theorem channel_pos (i : Ix n) (y : Fin s) : 0 < channel i y := by
  have p : 0 < s := by have := y.isLt; omega
  have h := multiplier_pos y
  unfold channel; split <;> positivity

theorem marginal_pos (p : 0 < u) (y : Fin s) : 0 < marg u y := by
  have q : 0 < s := by have := y.isLt; omega
  have z := multiplier_pos y
  unfold marg; positivity

theorem multiplier_sum (s : ℕ) : ∑ y : Fin s, multiplier y = (s:ℝ) := by
  have e : (∑ y : Fin s, (y.val+1))*2=s*(s+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i+1),Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,smul_eq_mul,add_mul,Finset.sum_range_id_mul_two]
    cases s <;> simp; ring
  have t : (∑ y : Fin s, ((y.val:ℝ)+1))*2=s*(s+1:ℝ) := by exact_mod_cast e
  simp only [multiplier,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
  field_simp; linarith

theorem channel_sum (i : Ix n) (p : 0 < s) : ∑ y : Fin s, channel i y=1 := by
  by_cases q : i=high n
  · simp only [channel,ite_eq_left q,div_eq_mul_inv,← Finset.sum_mul,multiplier_sum]
    field_simp
  simp only [channel,ite_eq_right q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem sensor_bayes (p : 0 < u) (i : Ix n) (y : Fin s) :
    prior n u i*channel i y = marg u y * prior n (u*multiplier y) i := by
  have q : 0 < s := by have := y.isLt; omega
  have h := multiplier_pos y
  by_cases z : i=high n
  · rw [z]
    simp [prior,channel,marg,common_high,atom]
    field_simp
  simp only [prior,Pi.add_apply,Pi.smul_apply,smul_eq_mul,channel,marg,ite_eq_right z,
    atom,ite_eq_right (Ne.symm z)]
  field_simp; ring

end Revision

#print axioms Revision.prior_ok
#print axioms Revision.prior_eq
#print axioms Revision.prior_moment
#print axioms Revision.valid_start
#print axioms Revision.bias_inj
#print axioms Revision.multiplier_pos
#print axioms Revision.channel_pos
#print axioms Revision.marginal_pos
#print axioms Revision.multiplier_sum
#print axioms Revision.channel_sum
#print axioms Revision.sensor_bayes
