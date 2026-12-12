import Switch
noncomputable section
namespace Gate

-- The test quote depends on b=1/s and z=1/(2K), never on the seed assignments.
-- The analysis prior below is a certificate against one given policy.
def skew (z x y : ℝ) := if x ≤ y then z/20 else -(z/20)
def term (v d q : ℝ) := v*d + q*(v^2-d)

theorem pair_bill {b z x y : ℝ} (u : 0 ≤ b) (p : 0 ≤ z) (q : y < x → y+z ≤ x) :
    term (b+skew z x y) 0 x + term (b-skew z x y) (b*z/6) y ≤
      (b^2-b*z/12+z^2/400)*(x+y) + b^2*z/6-b*z^2/120 := by
  unfold term skew
  split
  next h => linarith only [mul_nonneg (mul_nonneg u p) (sub_nonneg.mpr h)]
  next h => linarith only [mul_nonneg (mul_nonneg u p) (sub_nonneg.mpr (q (lt_of_not_ge h)))]

theorem single_bill {b z x : ℝ} (p : 0 ≤ x) :
    term b (b*z/12) x ≤ (b^2-b*z/12+z^2/400)*x + b^2*z/12 := by
  unfold term; linarith only [mul_nonneg (sq_nonneg z) p]

theorem even_odd_gap {b z j a : ℝ} (n : (2*j+a)*b=1) (k : 1 ≤ j) (h : a ≤ 1)
    (p : 0 ≤ b) :
    b^2-b*z/12+z^2/400 + j*(b^2*z/6-b*z^2/120) + a*(b^2*z/12) ≤ b^2-z^2/3600 := by
  have d : 1 ≤ 3*j*b := by linarith only [n,mul_nonneg (sub_nonneg.mpr (h.trans k)) p]
  linarith only [congrArg (fun x => x*(b*z)) n,
    mul_nonneg (sub_nonneg.mpr d) (sq_nonneg z)]

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
variable (e : I ≃ (J × Bool) ⊕ T)

def toll (b z : ℝ) (i : I) : ℝ :=
  match e i with
  | .inl (_,false) => 0
  | .inl (_,true) => b*z/6
  | .inr _ => b*z/12

def profile (b z : ℝ) (q : I → ℝ) (i : I) : ℝ :=
  match e i with
  | .inl (j,c) =>
    let x := skew z (q (e.symm (.inl (j,false)))) (q (e.symm (.inl (j,true))))
    if c then b-x else b+x
  | .inr _ => b

def boundedPrior (d w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i)=1 ∧ (∀ i, d i ≤ (w i)^2)

variable {b z : ℝ}

omit [Fintype I] [Fintype J] [Fintype T] in
theorem toll_bounds (p : 0 ≤ z) (h : z ≤ b) (i : I) :
    0 ≤ toll e b z i ∧ toll e b z i ≤ b*z/6 := by
  have hz := mul_nonneg (p.trans h) p
  unfold toll
  rcases e i with ⟨_,_|_⟩|_ <;> constructor <;> linarith

omit [Fintype I] [Fintype J] [Fintype T] in
theorem profile_nonneg (p : 0 ≤ z) (h : z ≤ b) (q : I → ℝ) (i : I) :
    19*b/20 ≤ profile e b z q i := by
  unfold profile skew
  rcases e i with ⟨_,_|_⟩|_
  · simp only [Bool.false_eq_true,ite_false];split <;> linarith
  · simp only [ite_true];split <;> linarith
  · linarith

theorem index_sum (f : I → ℝ) :
    ∑ i, f i =
    (∑ j, (f (e.symm (.inl (j,false))) + f (e.symm (.inl (j,true))))) +
    ∑ a, f (e.symm (.inr a)) := by
  rw [← e.symm.sum_comp f,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,add_comm]

include e in
theorem index_card :
    (2:ℝ)*Fintype.card J+Fintype.card T = Fintype.card I := by
  rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  push_cast
  ring

theorem profile_prior (p : 0 ≤ z) (h : z ≤ b) (n : (Fintype.card I:ℝ)*b=1)
    (q : I → ℝ) : boundedPrior (toll e b z) (profile e b z q) := by
  refine ⟨fun i => (show 0 ≤ 19*b/20 by linarith).trans (profile_nonneg e p h q i),?_,?_⟩
  · rw [index_sum e]
    simp only [profile, Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,ite_true,
      add_add_sub_cancel, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith only [n,congrArg (fun x => x*b) (index_card e)]
  intro i
  apply le_trans (toll_bounds e p h i).2
  have g := profile_nonneg e p h q i
  nlinarith [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr h)]

theorem grid_profile (p : 0 ≤ z) (h : z ≤ b) (n : (Fintype.card I:ℝ)*b=1)
    (j : 1 ≤ (Fintype.card J:ℝ)) (a : (Fintype.card T:ℝ) ≤ 1)
    (q : I → ℝ) (qp : ∀ i, 0 ≤ q i) (q1 : ∑ i,q i=1)
    (grid : ∀ i k, q i < q k → q i+z ≤ q k) :
    ∑ i, term (profile e b z q i) (toll e b z i) (q i) ≤ b^2-z^2/3600 := by
  let g := b^2-b*z/12+z^2/400
  let f := fun i => term (profile e b z q i) (toll e b z i) (q i) - g*q i
  have pairs (k : J) :
      f (e.symm (.inl (k,false)))+f (e.symm (.inl (k,true))) ≤ b^2*z/6-b*z^2/120 := by
    let r := e.symm (.inl (k,false))
    let s := e.symm (.inl (k,true))
    have t := pair_bill (x:=q r) (y:=q s) (p.trans h) p (grid s r)
    simp only [f,profile,toll,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,ite_true]
    dsimp [g,r,s] at *
    linarith only [t]
  have singles (k : T) : f (e.symm (.inr k)) ≤ b^2*z/12 := by
    simp only [f,profile,toll,Equiv.apply_symm_apply]
    exact sub_le_iff_le_add'.mpr (single_bill (qp _))
  have bound : ∑ i, f i ≤
      Fintype.card J*(b^2*z/6-b*z^2/120) + Fintype.card T*(b^2*z/12) := by
    rw [index_sum e]
    have u := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => pairs k)
    have v := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => singles k)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using add_le_add u v
  have win := even_odd_gap (z:=z) (show (2*(Fintype.card J:ℝ)+Fintype.card T)*b=1 by
    rw [index_card e,n]) j a (p.trans h)
  unfold f at bound
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,q1,mul_one] at bound
  unfold g at bound
  linarith only [bound,win]

end Gate
end

#print axioms Gate.pair_bill
#print axioms Gate.single_bill
#print axioms Gate.even_odd_gap
#print axioms Gate.toll_bounds
#print axioms Gate.profile_nonneg
#print axioms Gate.index_sum
#print axioms Gate.index_card
#print axioms Gate.profile_prior
#print axioms Gate.grid_profile
