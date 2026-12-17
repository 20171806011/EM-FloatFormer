import Machine

namespace MechanismProbe
open Finset

/-- A k-node/sign key gives at most 2k+1 distinct transcripts.
The specialized tree reconstruction property is an explicit hypothesis. -/
theorem transcript_capacity {S T : Type*} [Fintype S] [DecidableEq T] {k : ℕ}
    (key : S→Option (Fin k×Bool)) (decode : Option (Fin k×Bool)→T) (sig : S→T)
    (factor : ∀s,sig s=decode (key s)) : (univ.image sig).card≤2*k+1 := by
  have hs : univ.image sig⊆univ.image decode := by
    intro t ht
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨key s,mem_univ _,(factor s).symm⟩
  have hh := (card_le_card hs).trans (card_image_le (f:=decode) (s:=univ))
  simpa [Fintype.card_prod,Nat.mul_comm,Nat.add_comm] using hh

def hot {N : ℕ} (j : Fin N) (i : Fin N) : ℝ := if i=j then 1 else 0

/-- Genuine finite Euclidean squared patch loss. -/
theorem onehot_loss {N : ℕ} (w : Fin N→ℝ) (j : Fin N) :
    (∑i,(w i-hot j i)^2)=(∑i,(w i)^2)-2*w j+1 := by
  have he (i : Fin N) : (w i-hot j i)^2=
      (w i)^2-2*(if i=j then w i else 0)+(if i=j then (1:ℝ) else 0) := by
    by_cases h : i=j <;> simp [hot,h] <;> ring
  simp_rw [he]
  simp [sum_add_distrib,sum_sub_distrib,mul_sum]

/-- Posterior mean risk identity, without restricting the reader's stored weights. -/
theorem posterior_identity {N : ℕ} (w p : Fin N→ℝ) (hp : ∑i,p i=1) :
    (∑j,p j*(∑i,(w i-hot j i)^2))=
      (∑i,(w i-p i)^2)+1-∑i,(p i)^2 := by
  have hc : (∑j,p j*(2*w j))=2*∑j,w j*p j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hl : (∑j,p j*(∑i,(w i-hot j i)^2))=
      (∑i,(w i)^2)-2*(∑j,w j*p j)+1 := by
    simp_rw [onehot_loss,mul_add,mul_sub,mul_one]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,hp,one_mul,hc]
  rw [hl]
  have hc' : (∑i,2*w i*p i)=2*∑i,w i*p i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,hc']
  ring

/-- Nonnegative implementation error leaves the posterior variance floor. -/
theorem posterior_floor {N : ℕ} (w p : Fin N→ℝ) (hp : ∑i,p i=1) :
    1-∑i,(p i)^2≤∑j,p j*(∑i,(w i-hot j i)^2) := by
  rw [posterior_identity w p hp]
  have h : 0≤∑i,(w i-p i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  linarith

/-- The uniform posterior in a nonempty transcript class has the required two moments. -/
theorem uniform_cell_moments {N : ℕ} (A : Finset (Fin N)) (hA : A.Nonempty) :
    let p : Fin N→ℝ := fun i => if i∈A then 1/(A.card:ℝ) else 0
    (∑i,p i)=1 ∧ (∑i,(p i)^2)=1/(A.card:ℝ) := by
  dsimp
  have hn : (A.card:ℝ)≠0 := by exact_mod_cast (ne_of_gt (card_pos.mpr hA))
  constructor
  · simp [sum_ite,hn]
  · have he (i : Fin N) : (if i∈A then 1/(A.card:ℝ) else 0)^2=
        if i∈A then (1/(A.card:ℝ))^2 else 0 := by split_ifs <;> simp
    simp_rw [he]
    simp [sum_ite]
    field_simp

/-- Average the actual class losses with their original uniform-prior masses. -/
theorem weighted_cell_floor {C : ℕ} (n loss : Fin C→ℝ) {N : ℝ}
    (hN : 0<N) (hn : ∀i,0<n i) (hs : ∑i,n i=N)
    (hl : ∀i,1-1/n i≤loss i) :
    1-(C:ℝ)/N≤∑i,(n i/N)*loss i := by
  have he (i : Fin C) : (n i/N)*(1-1/n i)=(n i-1)/N := by
    field_simp [ne_of_gt (hn i),ne_of_gt hN]
  calc
    _ = ∑i,(n i-1)/N := by
      rw [← sum_div,sum_sub_distrib,hs]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      field_simp
    _ = ∑i,(n i/N)*(1-1/n i) := by simp_rw [he]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hl i) (div_nonneg (hn i).le hN.le)

/-- Class count implies the preselected lower, including random designs after conditioning. -/
theorem transcript_risk_lower {C k N R : ℝ} (hN : 0<N)
    (hc : C≤2*k+1) (hr : 1-C/N≤R) : 1-(2*k+1)/N≤R := by
  have hh := (div_le_div_iff_of_pos_right hN).mpr hc
  linarith

/-- A wrong one-hot patch costs exactly two in the continuous isotropic task law. -/
theorem onehot_distance {N : ℕ} (i j : Fin N) :
    (∑k,(hot i k-hot j k)^2)=if i=j then 0 else 2 := by
  rw [onehot_loss]
  have he (k : Fin N) : (hot i k)^2=hot i k := by by_cases h : k=i <;> simp [hot,h]
  simp_rw [he]
  by_cases hij : i=j <;> norm_num [hot,hij,eq_comm]

/-- Union-bound probability budget -> actual one-hot squared risk budget. -/
theorem adaptive_risk_budget {m q delta error risk : ℝ} (hm : 0≤m)
    (hstep : m*q≤delta) (herr : error≤m*q) (hr : risk≤2*error) : risk≤2*delta := by
  linarith

theorem concrete_separation :
    (1-(2*100+1)/1024:ℝ)=823/1024 ∧ (1/5:ℝ)<823/1024 := by norm_num

/-- If no zero-target direction may be harmed, all off-target coordinates must vanish. -/
theorem no_harm_support {N : ℕ} (w : Fin N→ℝ) (theta : Fin N)
    (h : ∀x : Fin N→ℝ,(∀i,|x i|≤1) → x theta=0 → (∑i,w i*x i)^2≤0) :
    ∀j,j≠theta → w j=0 := by
  intro j hj
  have hb : ∀i,|hot j i|≤1 := by intro i; simp [hot]; split_ifs <;> norm_num
  have hz : hot j theta=0 := by simp [hot,Ne.symm hj]
  have he := h (hot j) hb hz
  have hsum : (∑i,w i*hot j i)=w j := by simp [hot,mul_ite]
  rw [hsum] at he
  nlinarith [sq_nonneg (w j)]

/-- Strict improvement in the target coordinate fixes the allowable scalar gain. -/
theorem strict_gain {c : ℝ} (h : (c-1)^2<1) : 0<c ∧ c<2 := by
  constructor <;> nlinarith [sq_nonneg c,sq_nonneg (c-2)]

/-- Conversely a correctly supported gain improves EVERY nonzero target direction. -/
theorem supported_gain_improves {c x : ℝ} (hc0 : 0<c) (hc2 : c<2) (hx : x≠0) :
    (c*x-x)^2<x^2 := by
  have hx2 : 0<x^2 := sq_pos_of_ne_zero hx
  have hg : 0<c*(2-c) := mul_pos hc0 (by linarith)
  have hh := mul_pos hg hx2
  nlinarith

/-- Actual normalized continuous-coordinate mean. -/
theorem uniform_coordinate_mean {a : ℝ} :
    (1/(2*a))*(∫ x in -a..a,x)=0 := by
  rw [integral_id]
  ring

/-- Actual normalized continuous-coordinate second moment. -/
theorem uniform_coordinate_square {a : ℝ} (ha : 0<a) :
    (1/(2*a))*(∫ x in -a..a,x^2)=a^2/3 := by
  rw [integral_pow]
  norm_num
  field_simp [ne_of_gt ha]
  <;> ring

/-- Actual finite-integral identity for any isotropic continuous task law.
The cube product-measure covariance specialization remains written. -/
theorem continuous_isotropic_risk {A : Type*} [MeasurableSpace A]
    {mu : MeasureTheory.Measure A} {N : ℕ} (X : Fin N→A→ℝ) (a : Fin N→ℝ)
    (hi : ∀i j,MeasureTheory.Integrable (fun z => X i z*X j z) mu)
    (hc : ∀i j,(∫z,X i z*X j z ∂mu)=if i=j then 1 else 0) :
    (∫z,(∑i,a i*X i z)^2 ∂mu)=∑i,(a i)^2 := by
  have ht (i j : Fin N) : MeasureTheory.Integrable (fun z => a i*a j*(X i z*X j z)) mu :=
    (hi i j).const_mul _
  have hs (i : Fin N) : MeasureTheory.Integrable (fun z => ∑j,a i*a j*(X i z*X j z)) mu :=
    MeasureTheory.integrable_finset_sum univ (fun j _ => ht i j)
  have he (z : A) : (∑i,a i*X i z)^2=∑i,∑j,a i*a j*(X i z*X j z) := by
    rw [pow_two,sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [MeasureTheory.integral_finset_sum univ (fun i _ => hs i)]
  apply sum_congr rfl
  intro i _
  rw [MeasureTheory.integral_finset_sum univ (fun j _ => ht i j)]
  simp_rw [MeasureTheory.integral_const_mul,hc]
  simp [mul_ite,pow_two]

/-- Actual zero-loss transfer between absolutely continuous feedback laws.
Finite adaptive Gaussian equivalence is the separate written model step. -/
theorem zero_loss_transfer {A : Type*} [MeasurableSpace A]
    {mu nu : MeasureTheory.Measure A} (w : A→ℝ)
    (hi : MeasureTheory.Integrable (fun y => (w y)^2) mu)
    (hz : (∫y,(w y)^2 ∂mu)≤0) (hac : MeasureTheory.Measure.AbsolutelyContinuous nu mu) : w=ᵐ[nu]0 := by
  have hn : 0≤(∫y,(w y)^2 ∂mu) := MeasureTheory.integral_nonneg (fun y => sq_nonneg _)
  have he : (∫y,(w y)^2 ∂mu)=0 := le_antisymm hz hn
  have hs := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun y => sq_nonneg (w y))) hi).mp he
  have hw : w=ᵐ[mu]0 := by
    filter_upwards [hs] with y hy
    change (w y)^2=0 at hy
    change w y=0
    nlinarith
  exact hac.ae_eq hw

end MechanismProbe
#print axioms MechanismProbe.transcript_capacity
#print axioms MechanismProbe.onehot_loss
#print axioms MechanismProbe.posterior_identity
#print axioms MechanismProbe.posterior_floor
#print axioms MechanismProbe.uniform_cell_moments
#print axioms MechanismProbe.weighted_cell_floor
#print axioms MechanismProbe.transcript_risk_lower
#print axioms MechanismProbe.onehot_distance
#print axioms MechanismProbe.adaptive_risk_budget
#print axioms MechanismProbe.concrete_separation
#print axioms MechanismProbe.no_harm_support
#print axioms MechanismProbe.strict_gain
#print axioms MechanismProbe.supported_gain_improves

#print axioms MechanismProbe.uniform_coordinate_mean
#print axioms MechanismProbe.uniform_coordinate_square
#print axioms MechanismProbe.continuous_isotropic_risk

#print axioms MechanismProbe.zero_loss_transfer
