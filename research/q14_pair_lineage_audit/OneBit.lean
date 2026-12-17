import Mixing

namespace Q14PairAudit
noncomputable section

def Table.total (q : Table) : ℝ := q.pp+q.pn+q.np+q.nn
def Table.dU (q : Table) : ℝ := q.pp+q.pn-q.np-q.nn
def Table.dV (q : Table) : ℝ := q.pp-q.pn+q.np-q.nn
def Table.dP (q : Table) : ℝ := q.pp-q.pn-q.np+q.nn
def Table.varSum (q : Table) : ℝ :=
    q.pp*(1-q.pp)+q.pn*(1-q.pn)+q.np*(1-q.np)+q.nn*(1-q.nn)
def Table.denom (q : Table) : ℝ := q.total*(4-q.total)

def axisU (q : Table) : Prop := q=⟨1,1,0,0⟩ ∨ q=⟨0,0,1,1⟩
def axisV (q : Table) : Prop := q=⟨1,0,1,0⟩ ∨ q=⟨0,1,0,1⟩
noncomputable def explained (q : Table) (A B : ℝ) : ℝ := (A*q.dU^2 + B*q.dV^2)/q.denom

theorem conditional_mean_explained (P d : ℝ) (h : 0<P) (h4 : P<4) :
    (P/4)*(d/P)^2+((4-P)/4)*(-d/(4-P))^2=d^2/(P*(4-P)) := by
  field_simp [h.ne',show 4-P≠0 by linarith]
  ring

theorem public_sign_cancels_cross_term (p a b u v : ℝ) :
    (((a*u+b*v)^2)/p+((a*u-b*v)^2)/p)/2=(a^2*u^2+b^2*v^2)/p := by ring

theorem hadamard_budget (q : Table) :
    q.denom-q.dU^2-q.dV^2=4*q.varSum+q.dP^2 := by
  unfold Table.denom Table.total Table.dU Table.dV Table.varSum Table.dP
  ring

theorem code_variance_nonnegative (q : Table) (h : q.inUnit) : 0≤q.varSum := by
  rcases h with ⟨a,A,b,B,c,C,d,D⟩
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg a (by linarith)) (mul_nonneg b (by linarith)))
    (mul_nonneg c (by linarith))) (mul_nonneg d (by linarith))

theorem denominator_nonnegative (q : Table) (h : q.inUnit) : 0≤q.denom := by
  rcases h with ⟨a,A,b,B,c,C,d,D⟩
  exact mul_nonneg (by unfold Table.total; linarith) (by unfold Table.total; linarith)

theorem hadamard_le (q : Table) (h : q.inUnit) : q.dU^2+q.dV^2≤q.denom := by
  linarith [hadamard_budget q,code_variance_nonnegative q h,sq_nonneg q.dP]

theorem dominant_U_bound (q : Table) (h : q.inUnit) (A B : ℝ) (hA : 0≤A) (hB : B≤A) :
    explained q A B ≤ A := by
  have hn := denominator_nonnegative q h
  by_cases e : q.denom=0
  · simp [explained,e,hA]
  · have hp : 0<q.denom := lt_of_le_of_ne hn (Ne.symm e)
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ A*q.dU^2+A*q.dV^2 := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
      _ = A*(q.dU^2+q.dV^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hadamard_le q h) hA

theorem zeros_of_dominant_U (q : Table) (h : q.inUnit) (A B : ℝ) (hA : 0<A) (hB : B<A)
    (he : explained q A B=A) :
    q.denom>0 ∧ q.dV=0 ∧ q.dP=0 ∧ q.varSum=0 := by
  have hn := denominator_nonnegative q h
  have dn : q.denom≠0 := by
    intro e
    simp [explained,e] at he
    exact hA.ne' he.symm
  have dp : 0<q.denom := lt_of_le_of_ne hn (Ne.symm dn)
  have e : A*q.dU^2+B*q.dV^2=A*q.denom := (div_eq_iff dn).mp he
  have decomposition : A*q.denom-(A*q.dU^2+B*q.dV^2) =
      A*(4*q.varSum+q.dP^2)+(A-B)*q.dV^2 := by
    rw [← hadamard_budget]
    ring
  have C : 0≤A*(4*q.varSum+q.dP^2) :=
    mul_nonneg hA.le (add_nonneg (by linarith [code_variance_nonnegative q h]) (sq_nonneg _))
  have D : 0≤(A-B)*q.dV^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have ea : A*(4*q.varSum+q.dP^2)=0 := by linarith
  have eb : (A-B)*q.dV^2=0 := by linarith
  have v : q.dV^2=0 := (mul_eq_zero.mp eb).resolve_left (by linarith)
  have mix : 4*q.varSum+q.dP^2=0 := (mul_eq_zero.mp ea).resolve_left hA.ne'
  exact ⟨dp,by nlinarith [sq_eq_zero_iff.mp v],by
    have w : q.dP^2=0 := by linarith [code_variance_nonnegative q h,sq_nonneg q.dP]
    exact sq_eq_zero_iff.mp w,by linarith [sq_nonneg q.dP,code_variance_nonnegative q h]⟩

theorem binary_endpoints_at_zero_variance (q : Table) (h : q.inUnit) (v : q.varSum=0) :
    (q.pp=0 ∨ q.pp=1) ∧ (q.pn=0 ∨ q.pn=1) ∧
    (q.np=0 ∨ q.np=1) ∧ (q.nn=0 ∨ q.nn=1) := by
  rcases h with ⟨a,A,b,B,c,C,d,D⟩
  have P : 0≤q.pp*(1-q.pp) := mul_nonneg a (by linarith)
  have Q : 0≤q.pn*(1-q.pn) := mul_nonneg b (by linarith)
  have R : 0≤q.np*(1-q.np) := mul_nonneg c (by linarith)
  have S : 0≤q.nn*(1-q.nn) := mul_nonneg d (by linarith)
  unfold Table.varSum at v
  have f (x : ℝ) (e : x*(1-x)=0) : x=0 ∨ x=1 := by
    rcases mul_eq_zero.mp e with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  exact ⟨f _ (by linarith),f _ (by linarith),f _ (by linarith),f _ (by linarith)⟩

theorem every_U_optimum_stores_U (q : Table) (h : q.inUnit)
    (A B : ℝ) (hA : 0<A) (hB : B<A) (he : explained q A B=A) :
    axisU q := by
  have ⟨d, V, P, W⟩ := zeros_of_dominant_U q h A B hA hB he
  have Q := binary_endpoints_at_zero_variance q h W
  rcases q with ⟨p,m,n,t⟩
  unfold Table.dV at V
  unfold Table.dP at P
  dsimp at V P Q
  have e : p=m := by linarith
  have f : n=t := by linarith
  subst m t
  rcases Q.1 with a | a <;> rcases Q.2.2.1 with b | b <;> subst p n
  · norm_num [Table.denom,Table.total] at d
  · exact Or.inr rfl
  · exact Or.inl rfl
  · norm_num [Table.denom,Table.total] at d

theorem dominant_U_attained (A B : ℝ) : explained ⟨1,1,0,0⟩ A B=A := by
  norm_num [explained,Table.dU,Table.dV,Table.denom,Table.total]

def swapAxes (q : Table) : Table := ⟨q.pp,q.np,q.pn,q.nn⟩

theorem swap_in_unit (q : Table) (h : q.inUnit) : (swapAxes q).inUnit := by
  obtain ⟨a,A,b,B,c,C,d,D⟩ := h
  exact ⟨a,A,c,C,b,B,d,D⟩

theorem swap_explained (q : Table) (A B : ℝ) :
    explained (swapAxes q) A B=explained q B A := by
  unfold explained swapAxes Table.dU Table.dV Table.denom Table.total
  dsimp
  ring

theorem every_V_optimum_stores_V (q : Table) (h : q.inUnit)
    (A B : ℝ) (hB : 0<B) (hA : A<B) (he : explained q A B=B) :
    axisV q := by
  have e : explained (swapAxes q) B A=B := (swap_explained q B A).trans he
  have H := every_U_optimum_stores_U (swapAxes q) (swap_in_unit q h) B A hB hA e
  change axisU (swapAxes q) at H
  rcases q with ⟨p,m,n,t⟩
  unfold axisU swapAxes at H
  unfold axisV
  rcases H with L | R
  · cases L
    exact Or.inl rfl
  · cases R
    exact Or.inr rfl

theorem dominant_V_attained (A B : ℝ) : explained ⟨1,0,1,0⟩ A B=B := by
  norm_num [explained,Table.dU,Table.dV,Table.denom,Table.total]

theorem axes_incompatible (q : Table) : ¬ (axisU q ∧ axisV q) := by
  rintro ⟨U,V⟩
  rcases U with U|U <;> rw [U] at V <;> rcases V with h|h <;> injection h <;> norm_num at *

theorem polluted_row_favors_V (s k : ℝ) (hs : 0<s) (hk : 0<k) :
    ((s-k)/2)^2 < ((s+k)/2)^2 := by
  nlinarith [mul_pos hs hk]

theorem true_V_code_regret (a b : ℝ) :
    ((1-explained ⟨1,0,1,0⟩ (a^2) (b^2))/2) -
      ((1-explained ⟨1,1,0,0⟩ (a^2) (b^2))/2)=(a^2-b^2)/2 := by
  rw [dominant_U_attained,dominant_V_attained]
  ring

#print axioms conditional_mean_explained
#print axioms public_sign_cancels_cross_term
#print axioms hadamard_budget
#print axioms code_variance_nonnegative
#print axioms denominator_nonnegative
#print axioms hadamard_le
#print axioms dominant_U_bound
#print axioms zeros_of_dominant_U
#print axioms binary_endpoints_at_zero_variance
#print axioms every_U_optimum_stores_U
#print axioms dominant_U_attained
#print axioms swap_in_unit
#print axioms swap_explained
#print axioms every_V_optimum_stores_V
#print axioms dominant_V_attained
#print axioms axes_incompatible
#print axioms polluted_row_favors_V
#print axioms true_V_code_regret
end
end Q14PairAudit
