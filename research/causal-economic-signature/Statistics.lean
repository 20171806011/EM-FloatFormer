import SharpCounts
noncomputable section
namespace Recovery

variable {G B : Type} [Fintype G] [Fintype B]


theorem same_individual_marginals (econ : G → ℝ) (rules : G × B → ℝ) :
    (∑ h : Dense G B, econ h.1)=(Fintype.card G:ℝ)*(∑ h : Sparse G B, econ h.1) ∧
    (∑ h : Dense G B, rules h.2)=(Fintype.card G:ℝ)*(∑ h : Sparse G B, rules h) := by
  constructor
  · simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.mul_sum,Fintype.card_prod,Nat.cast_mul,mul_assoc]
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem normalized_marginals [Nonempty G] [Nonempty B]
    (econ : G → ℝ) (rules : G × B → ℝ) :
    (∑ h : Dense G B, econ h.1)/Fintype.card (Dense G B)=
      (∑ h : Sparse G B, econ h.1)/Fintype.card (Sparse G B) ∧
    (∑ h : Dense G B, rules h.2)/Fintype.card (Dense G B)=
      (∑ h : Sparse G B, rules h)/Fintype.card (Sparse G B) := by
  obtain ⟨e,r⟩ := same_individual_marginals econ rules
  have z : (Fintype.card (Dense G B):ℝ)=
      (Fintype.card G:ℝ)*Fintype.card (Sparse G B) := by
    rw [Fintype.card_prod,Nat.cast_mul]
  rw [e,r,z]
  constructor <;> field_simp

end Recovery

#print axioms Recovery.same_individual_marginals
#print axioms Recovery.normalized_marginals
