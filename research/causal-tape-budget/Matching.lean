import Catalog
noncomputable section
namespace Gate

def reserve (p b : ℝ) := (p-b)^2*(p+2*b)
def edgeBank (p b : ℝ) := (p-b)^2*(p+b)
def penalty (p q : ℝ) :=
  let m := (p+q)/2
  p^3+q^3-(2*m*(p^2+q^2)-m*((shrink p m)^2+(shrink q m)^2))

theorem reserve_total {I : Type} [Fintype I] (p : I → ℝ) {b : ℝ}
    (d : (Fintype.card I:ℝ)*b=1) (h : ∑ i,p i=1) :
    ∑ i,reserve (p i) b = (∑ i,(p i)^3)-b^2 := by
  have e (i : I) : reserve (p i) b=(p i)^3 - 3*b^2*p i+2*b^3 := by
    unfold reserve; ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith only [congrArg (fun t => t*b^2) d]

theorem penalty_id {p q : ℝ} (h : 0 < p+q) :
    (p+q)*(2*(p+q)*(p-q)^2-penalty p q)=p*q*(p-q)^2 := by
  unfold penalty shrink
  dsimp
  field_simp
  ring

theorem penalty_upper {p q : ℝ} (x : 0 < p) (y : 0 < q) :
    penalty p q ≤ 2*(p+q)*(p-q)^2 := by
  have h := add_pos x y
  have g : 0 ≤ (p+q)*(2*(p+q)*(p-q)^2-penalty p q) := by rw [penalty_id h];positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right g h)

theorem same_side {p q b : ℝ} (x : 0 < p) (y : 0 < q) (z : 0 ≤ b)
    (d : (b ≤ q ∧ q ≤ p) ∨ (p ≤ q ∧ q ≤ b)) :
    penalty p q ≤ 2*(edgeBank p b-edgeBank q b) := by
  have e : 0 ≤ (p-q)*(q-b) := by
    rcases d with h|h
    · exact mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2)
  apply le_trans (penalty_upper x y)
  unfold edgeBank
  linarith only [mul_nonneg e (show 0 ≤ p+2*q+b by linarith)]

theorem crossing {p q b : ℝ} (x : 0 < p) (y : 0 < q) (z : 0 ≤ b) :
    penalty p q ≤ 4*(reserve p b+reserve q b) := by
  apply le_trans (penalty_upper x y)
  unfold reserve
  linarith only [mul_nonneg z (sq_nonneg (p+q-2*b)),mul_nonneg (add_pos x y).le
    (add_nonneg (sq_nonneg (p-b)) (sq_nonneg (q-b)))]

theorem bank_cost {p b : ℝ} (z : 0 ≤ b) (x : 0 ≤ p) :
    0 ≤ edgeBank p b ∧ edgeBank p b ≤ reserve p b := by
  unfold edgeBank reserve
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩

theorem singleton_side {b a t : ℝ} (p : 0 ≤ a) (q : a ≤ t) (u : t ≤ b) :
    2*edgeBank (b+a) b ≤ reserve (b+a) b+reserve (b-t) b := by
  unfold edgeBank reserve
  have e : 0 ≤ t^2-a^2 := by nlinarith
  linarith only [mul_nonneg e (show 0 ≤ 2*b by linarith),
    mul_nonneg (sub_nonneg.mpr u) (sq_nonneg t),
    mul_nonneg (show 0 ≤ b-a by linarith) (sq_nonneg a)]

theorem other_singleton {b a t : ℝ} (p : 0 ≤ a) (q : a ≤ t) (u : a ≤ b) :
    2*edgeBank (b-a) b ≤ reserve (b-a) b+reserve (b+t) b := by
  unfold edgeBank reserve
  have e : 0 ≤ t^2-a^2 := by nlinarith
  linarith only [mul_nonneg e (show 0 ≤ 3*b by linarith),mul_nonneg p (sq_nonneg a),
    mul_nonneg (p.trans q) (sq_nonneg t),mul_nonneg (p.trans u) (sq_nonneg a)]

theorem root_sharing {c p q b : ℝ} (x : 0 < p) (y : p ≤ q)
    (h : p ≤ b) (d : b ≤ 1/2) (z : c ≤ b^2) :
    -c ≥ 2*shrink p ((p+q)/2)-1-(shrink p ((p+q)/2))^2 := by
  have l : p ≤ (p+q)/2 := by linarith
  have w : shrink p ((p+q)/2) ≤ p := by
    unfold shrink
    rw [div_le_iff₀ (x.trans_le l)]
    nlinarith
  nlinarith

end Gate
end

#print axioms Gate.reserve_total
#print axioms Gate.penalty_id
#print axioms Gate.penalty_upper
#print axioms Gate.same_side
#print axioms Gate.crossing
#print axioms Gate.bank_cost
#print axioms Gate.singleton_side
#print axioms Gate.other_singleton
#print axioms Gate.root_sharing
