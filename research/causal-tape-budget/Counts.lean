import Slots
noncomputable section
namespace Gate
variable {I A Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I]
def share (f : Ω → I) (z : ℝ) (i : I) :=
  z*((Finset.univ.filter fun a => f a=i).card : ℝ)

theorem shares_sum (f : Ω → I) (z : ℝ) (g : I → ℝ) :
    ∑ i,share f z i*g i = z*∑ a,g (f a) := by
  unfold share
  simp only [← Finset.sum_boole, mul_assoc, Finset.sum_mul, ite_mul,
    one_mul,zero_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem all_shares (f : Ω → I) {z : ℝ} (p : 0 ≤ z)
    (n : z*(Fintype.card Ω:ℝ)=1) :
    (∀ i, 0 ≤ share f z i) ∧ (∑ i,share f z i)=1 ∧
    (∀ i k, share f z i < share f z k → share f z i + z ≤ share f z k) := by
  refine ⟨fun i => mul_nonneg p (Nat.cast_nonneg _),?_,?_⟩
  · simpa only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n] using
      shares_sum f z (fun _ => 1)
  intro i k d
  let a := (Finset.univ.filter fun j => f j=i).card
  let b := (Finset.univ.filter fun j => f j=k).card
  have v : (a:ℝ)<b := lt_of_mul_lt_mul_left d p
  have t : a+1 ≤ b := Nat.succ_le_iff.mpr (by exact_mod_cast v)
  change z*(a:ℝ) + z ≤ z*(b:ℝ)
  simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one] using
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t : (↑(a+1):ℝ) ≤ b) p

def chunk (K : ℕ) := 1/(2*(K:ℝ))

variable (G : Game I A) [Fintype A]
def uniformOK (K : ℕ) (ε : ℝ) : Prop :=
  ∀ c, ∃ p : Fin K → Plan A, ∀ i, W G c i-ε ≤ 2*chunk K*∑ k, net G c i (p k)

variable [Nonempty I] [DecidableEq A] {K : ℕ} {ε : ℝ}
def cells (p : Fin K → Plan A) (v : Fin K × Bool) := label G (p v.1) v.2

omit [DecidableEq I] in
theorem chunk_mass (h : 0 < K) : chunk K*(Fintype.card (Fin K × Bool):ℝ)=1 := by
  rw [chunk,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  have k : 0 < (K:ℝ) := by exact_mod_cast h
  field_simp

theorem tape_test (d : I → ℝ) (z : ∀ i, 0 ≤ d i)
    (p : Fin K → Plan A) (w : I → ℝ) (a : boundedPrior d w)
    (h : ∀ i, W G (posted G d z) i-ε ≤ 2*chunk K*∑ k, net G (posted G d z) i (p k)) :
    U G*(1-∑ i,term (w i) (d i) (share (cells G p) (chunk K) i)) ≤ ε := by
  let R := fun k i => net G (posted G d z) i (p k)
  have lo : ∑ i,w i*(U G*(1-d i)-ε) ≤
      2*chunk K * ∑ k,∑ i,w i*R k i := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_right (informed_floor G d z i) ε).trans (h i)) (a.1 i)
  have hi : 2*∑ k,∑ i,w i*R k i ≤
      U G*∑ i : Fin K × Bool, ((w (cells G p i))^2-d (cells G p i)) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => plan_profit G d z w a (p k)
  have v := mul_le_mul_of_nonneg_left hi (show 0 ≤ chunk K by unfold chunk;positivity)
  simp only [mul_sub,mul_one,← mul_assoc, Finset.sum_sub_distrib,← Finset.sum_mul,
    a.2.1,one_mul] at lo
  unfold term
  rw [Finset.sum_add_distrib,shares_sum]
  have iden : ∑ i,w i*U G*d i=(∑ i,w i*d i)*U G := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [iden] at lo
  linarith only [lo,v]

theorem tape_gap (s : 2 ≤ Fintype.card I) (m : Fintype.card I ≤ 2*K)
    (ok : uniformOK G K ε) :
    U G*(1-(1/(Fintype.card I:ℝ))^2 + (chunk K)^2/3600) ≤ ε := by
  let J := Fin (Fintype.card I/2)
  let T := Fin (Fintype.card I%2)
  have he : Fintype.card I=Fintype.card ((J × Bool) ⊕ T) := by
    simp only [J,T,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  let e := Fintype.equivOfCardEq he
  let b := 1/(Fintype.card I:ℝ)
  have bn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (show 0 < Fintype.card I by omega)
  have n : (Fintype.card I:ℝ)*b=1 := by unfold b;field_simp
  have kp : 0 < K := by omega
  have zp : 0 ≤ chunk K := by unfold chunk; positivity
  have ub : chunk K ≤ b :=
    div_le_div_of_nonneg_left zero_le_one bn (by exact_mod_cast m)
  let d := toll e b (chunk K)
  have dz : ∀ i, 0 ≤ d i := fun i => (toll_bounds e zp ub i).1
  obtain ⟨p,h⟩ := ok (posted G d dz)
  let q := share (cells G p) (chunk K)
  obtain ⟨qp,q1,gr⟩ := all_shares (cells G p) zp (chunk_mass kp)
  have j : 1 ≤ (Fintype.card J:ℝ) := by
    rw [show Fintype.card J=Fintype.card I/2 by simp [J]]
    exact_mod_cast (show 1 ≤ Fintype.card I/2 by omega)
  have a : (Fintype.card T:ℝ) ≤ 1 := by
    rw [show Fintype.card T=Fintype.card I%2 by simp [T]]
    exact_mod_cast (show Fintype.card I%2 ≤ 1 by omega)
  apply le_trans _ (tape_test G d dz p _ (profile_prior e zp ub n q) h)
  apply mul_le_mul_of_nonneg_left _ (positive G).le
  have t := grid_profile e zp ub n j a q qp q1 gr
  change 1-b^2+(chunk K)^2/3600 ≤ 1-∑ i,term (profile e b (chunk K) q i) (toll e b (chunk K) i) (q i)
  linarith only [t]

end Gate
end

#print axioms Gate.shares_sum
#print axioms Gate.all_shares
#print axioms Gate.chunk_mass
#print axioms Gate.tape_test
#print axioms Gate.tape_gap
