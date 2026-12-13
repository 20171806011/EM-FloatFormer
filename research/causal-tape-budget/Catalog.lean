import Capacity
noncomputable section
namespace Gate

variable {I A Ω J : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [Fintype J]

def weight (w : Ω → ℝ) (f : Ω × Bool → I) (i : I) :=
  ∑ x, if f x=i then w x.1/2 else 0

theorem weight_sum (w : Ω → ℝ) (f : Ω × Bool → I) (g : I → ℝ) :
    ∑ i,weight w f i*g i = ∑ x,w x/2 * ∑ r,g (f (x,r)) := by
  unfold weight
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]

theorem weight_law (w : Ω → ℝ) (p : ∀ x, 0 ≤ w x) (s : ∑ x,w x=1) (f : Ω × Bool → I) :
    (∀ i,0 ≤ weight w f i) ∧ (∑ i,weight w f i)=1 := by
  refine ⟨fun i => Finset.sum_nonneg fun x _ => ?_,?_⟩
  · split
    · exact div_nonneg (p _) (by norm_num)
    exact le_rfl
  have a : ∀ x,(w x/2)*(1+1)=w x := fun _ => by ring
  simpa only [Fintype.sum_bool,a,s,mul_one] using weight_sum w f (fun _ => 1)

omit [DecidableEq I] in
theorem separation {B : Type} [Fintype B] {b : ℝ} (bp : 0 < b) (f : B → I → ℝ) :
    ∃ z : ℝ, 0 < z ∧ z ≤ b ∧ ∀ t i k, f t i < f t k → f t i+z ≤ f t k := by
  classical
  let values : B × I × I → ℝ :=
    fun x => if f x.1 x.2.1 < f x.1 x.2.2 then f x.1 x.2.2 - f x.1 x.2.1 else b
  have v (x) : 0 < values x := by
    unfold values;split
    · exact sub_pos.mpr (by assumption)
    exact bp
  by_cases h : (Finset.univ : Finset (B × I × I)).Nonempty
  · obtain ⟨k,_,u⟩ := Finset.univ.exists_min_image values h
    refine ⟨min b (values k),lt_min bp (v k),min_le_left _ _,?_⟩
    intro t i j e
    have d := (min_le_right b _).trans (u (t,i,j) (Finset.mem_univ _))
    change min b (values k) ≤ (if f t i < f t j then f t j-f t i else b) at d
    rw [ite_eq_left e] at d
    linarith
  exact ⟨b,bp,le_rfl,fun t i j _ => (h ⟨(t,i,j),Finset.mem_univ _⟩).elim⟩

variable [Fintype A] [Nonempty I] [DecidableEq A] (G : Game I A)

def catalog (w : J → Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ c, ∃ t, ∃ p : Ω → Plan A, ∀ i, W G c i-ε ≤ ∑ k,w t k*net G c i (p k)

theorem source_test {ε : ℝ} (w : Ω → ℝ) (u : ∀ k,0 ≤ w k)
    (d : I → ℝ) (z : ∀ i,0 ≤ d i) (p : Ω → Plan A) (v : I → ℝ) (h : boundedPrior d v)
    (ok : ∀ i,W G (posted G d z) i-ε ≤ ∑ k,w k*net G (posted G d z) i (p k)) :
    U G*(1-∑ i,term (v i) (d i) (weight w (fun x => label G (p x.1) x.2) i)) ≤ ε := by
  let R := fun k i => net G (posted G d z) i (p k)
  let f := fun x : Ω × Bool => label G (p x.1) x.2
  have lo : ∑ i,v i*(U G*(1-d i)-ε) ≤
      ∑ k,w k*∑ i,v i*R k i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun k i => w k*(v i*R k i))]
    apply Finset.sum_le_sum
    intro i _
    have b := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (informed_floor G d z i) ε).trans (ok i)) (h.1 i)
    rw [Finset.mul_sum] at b
    simpa only [R,mul_left_comm] using b
  have hi : (∑ k,w k*∑ i,v i*R k i) ≤
      U G*∑ i,weight w f i*((v i)^2-d i) := by
    rw [weight_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have b := mul_le_mul_of_nonneg_left (plan_profit G d z v h (p k)) (u k)
    unfold R f
    linarith only [b]
  simp only [mul_sub,mul_one,← mul_assoc, Finset.sum_sub_distrib,← Finset.sum_mul,
    h.2.1,one_mul] at lo
  have iden : ∑ i,v i*U G*d i=(∑ i,v i*d i)*U G := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [iden] at lo
  unfold term
  rw [Finset.sum_add_distrib]
  unfold f at hi
  linarith only [lo,hi]

theorem catalog_gap [DecidableEq Ω] (s : 2 ≤ Fintype.card I)
    (w : J → Ω → ℝ) (u : ∀ j k,0 ≤ w j k) (v : ∀ j,∑ k,w j k=1) :
    ∃ z : ℝ, 0 < z ∧ ∀ ε, catalog G w ε →
      U G*(1-(1/(Fintype.card I:ℝ))^2+z^2/3600) ≤ ε := by
  let B := J × (Ω × Bool → I)
  let Q := fun t : B => weight (w t.1) t.2
  let b := 1/(Fintype.card I:ℝ)
  have bn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (show 0 < Fintype.card I by omega)
  have n : (Fintype.card I:ℝ)*b=1 := by unfold b;field_simp
  obtain ⟨z,zp,ub,r⟩ := separation (show 0 < b by unfold b; positivity) Q
  refine ⟨z,zp,?_⟩
  intro ε ok
  let H := Fin (Fintype.card I/2)
  let T := Fin (Fintype.card I%2)
  have he : Fintype.card I=Fintype.card ((H × Bool) ⊕ T) := by
    simp only [H,T,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  let e := Fintype.equivOfCardEq he
  let d := toll e b z
  have dz : ∀ i,0 ≤ d i := fun i => (toll_bounds e zp.le ub i).1
  obtain ⟨j,p,h⟩ := ok (posted G d dz)
  let f : Ω × Bool → I := fun x => label G (p x.1) x.2
  let q := weight (w j) f
  obtain ⟨qp,q1⟩ := weight_law _ (u j) (v j) f
  have a : 1 ≤ (Fintype.card H:ℝ) := by
    rw [show Fintype.card H=Fintype.card I/2 by simp [H]]
    exact_mod_cast (show 1 ≤ Fintype.card I/2 by omega)
  have y : (Fintype.card T:ℝ) ≤ 1 := by
    rw [show Fintype.card T=Fintype.card I%2 by simp [T]]
    exact_mod_cast (show Fintype.card I%2 ≤ 1 by omega)
  apply le_trans _ (source_test G _ (u j) d dz p _ (profile_prior e zp.le ub n q) h)
  apply mul_le_mul_of_nonneg_left _ (positive G).le
  have t := grid_profile e zp.le ub n a y q qp q1 (r (j,f))
  change 1-b^2+z^2/3600 ≤ 1-∑ i,term (profile e b z q i) (toll e b z i) (q i)
  linarith only [t]

end Gate
end

#print axioms Gate.weight_sum
#print axioms Gate.weight_law
#print axioms Gate.separation
#print axioms Gate.source_test
#print axioms Gate.catalog_gap
