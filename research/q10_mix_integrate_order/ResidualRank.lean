import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring
open Polynomial
open scoped BigOperators

namespace Q10Mix
variable {K : Type*} [Field K]

/-- Equal first native sample and total imply the residual polynomial has two roots. -/
theorem residual_two_factors (p : K[X]) (h0 : p.eval 0=0) (h1 : p.eval 1=0) :
    ∃ q : K[X], p = X*(X-C 1)*q := by
  have hX : X ∣ p := by
    have w : (X-C 0) ∣ p := dvd_iff_isRoot.mpr h0
    simpa using w
  obtain ⟨u,hu⟩ := hX
  have hU : u.eval 1=0 := by simpa [hu,eval_mul] using h1
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hU
  exact ⟨q, by rw [hu,hq,mul_assoc]⟩

/-- Evaluation excludes z=0 (not a rotation) and z=1 (old sum), with no conditioning claim. -/
theorem residual_from_same_atoms (p r : K[X]) (h0 : p.eval 0=r.eval 0) (h1 : p.eval 1=r.eval 1) :
    ∃ q : K[X], ∀ z : K, p.eval z-r.eval z = z*(z-1)*q.eval z := by
  have w0 : (p-r).eval 0=0 := by simp [h0]
  have w1 : (p-r).eval 1=0 := by simp [h1]
  obtain ⟨q,hq⟩ := residual_two_factors (p-r) w0 w1
  refine ⟨q, fun z => ?_⟩
  have h := congrArg (eval z) hq
  simpa [eval_mul] using h

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def isolator (z : J→K) (j : J) : K[X] :=
    X*(X-C 1) * ∏ i ∈ Finset.univ.erase j,(X-C (z i))

omit [DecidableEq J] in
theorem eval_double_factor (q : K[X]) (v : K) :
    (X*(X-C 1)*q).eval v = v*(v-1)*q.eval v := by simp [eval_mul]

theorem isolator_eval (z : J→K) (j : J) (v : K) :
    (isolator z j).eval v = v*(v-1)*(∏ i ∈ Finset.univ.erase j,(v-z i)) := by
  unfold isolator
  rw [eval_double_factor,eval_prod]
  simp

theorem isolator_offdiag (z : J→K) (i j : J) (hn : i≠j) :
    (isolator z j).eval (z i)=0 := by
  rw [isolator_eval]
  have e : (∏ k ∈ Finset.univ.erase j,(z i-z k))=0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ i⟩) (sub_self _)
  rw [e,mul_zero]

theorem isolator_diag (z : J→K) (hz : Function.Injective z) (j : J)
    (h0 : z j≠0) (h1 : z j≠1) :
    (isolator z j).eval (z j)≠0 := by
  rw [isolator_eval]
  refine mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (Finset.prod_ne_zero_iff.mpr ?_)
  intro i hi
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hi).1 (hz h).symm)

theorem isolator_degree (z : J→K) (j : J) :
    (isolator z j).natDegree ≤ Fintype.card J+1 := by
  have h1 : (X*(X-C 1):K[X]).natDegree ≤ 2 := by
    exact le_trans natDegree_mul_le (by rw [natDegree_X,natDegree_X_sub_C])
  have h2 := natDegree_prod_le (Finset.univ.erase j) (fun i : J => (X-C (z i):K[X]))
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one] at h2
  have hs : (Finset.univ.erase j).card = Fintype.card J - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  rw [hs] at h2
  have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  unfold isolator
  apply le_trans natDegree_mul_le
  omega

noncomputable def blend (z : J→K) : (J→K) →ₗ[K] K[X] :=
  Fintype.linearCombination K (isolator z)

theorem blend_eval (z : J→K) (weights : J→K) (v : K) :
    ((blend z) weights).eval v = ∑ j,weights j*(isolator z j).eval v := by
  unfold blend
  rw [Fintype.linearCombination_apply]
  change evalRingHom v (∑ i,weights i • isolator z i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (weights i • isolator z i).eval v=_
  simp [Polynomial.smul_eq_C_mul,eval_mul]

theorem blend_eval_diag (z : J→K) (c : J→K) (j : J) :
    ((blend z) c).eval (z j)=c j*(isolator z j).eval (z j) := by
  rw [blend_eval]
  apply Finset.sum_eq_single j
  · intro i _ hi
    rw [isolator_offdiag z j i hi.symm, mul_zero]
  · simp

theorem blend_atoms_zero (z : J→K) (c : J→K) :
    ((blend z) c).eval 0=0 ∧ ((blend z) c).eval 1=0 := by
  simp [blend_eval,isolator_eval]

theorem blend_degree (z : J→K) (c : J→K) : ((blend z) c).natDegree ≤ Fintype.card J+1 := by
  unfold blend
  rw [Fintype.linearCombination_apply]
  exact natDegree_sum_le_of_forall_le Finset.univ (fun j => c j • isolator z j) (fun j _ =>
    (natDegree_smul_le _ _).trans (isolator_degree z j))

/-- For k distinct nontrivial frequencies and a block of at least k+2 taps,
k complex-linear channels are necessary, even if the decoder is nonlinear. -/
theorem min_linear_record_channels {E : Type*} [AddCommGroup E] [Module K E] [Module.Finite K E]
    (z : J→K) (hz : Function.Injective z) (h0 : ∀ j, z j≠0) (h1 : ∀ j,z j≠1)
    (D : ℕ) (hD : Fintype.card J+1≤D)
    (enc : K[X]→ₗ[K] E) (predict : E→J→K)
    (correct : ∀ p : K[X],p.natDegree≤D→p.eval 0=0→p.eval 1=0→∀ j,predict (enc p) j=p.eval (z j)) :
    Fintype.card J≤Module.finrank K E := by
  rw [←Module.finrank_pi K (ι:=J)]
  apply LinearMap.finrank_le_finrank_of_injective (f:=enc.comp (blend z))
  intro x y h
  funext j
  have xA := blend_atoms_zero z x
  have yA := blend_atoms_zero z y
  have X := correct ((blend z) x) ((blend_degree z x).trans hD) xA.1 xA.2 j
  have Y := correct ((blend z) y) ((blend_degree z y).trans hD) yA.1 yA.2 j
  change enc ((blend z) x) = enc ((blend z) y) at h
  rw [h,Y,blend_eval_diag,blend_eval_diag] at X
  exact (mul_right_cancel₀ (isolator_diag z hz j (h0 j) (h1 j)) X).symm

omit [DecidableEq J] in
/-- After at least n-2 nontrivial frequency evaluations, exact signed terminals
fix all residual polynomial coefficients of an n-tap block. -/
theorem enough_frequencies_force_zero (z : J→K) (hz : Function.Injective z)
    (h0 : ∀ j, z j≠0) (h1 : ∀ j,z j≠1) (p : K[X])
    (ha : p.eval 0=0) (hb : p.eval 1=0)
    (hD : p.natDegree<Fintype.card J+2)
    (hc : ∀ j,p.eval (z j)=0) : p=0 := by
  obtain ⟨q,hq⟩ := residual_two_factors p ha hb
  by_cases hq0 : q=0
  · simp [hq,hq0]
  · have w : (X*(X-C 1):K[X])≠0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)
    have d : (X*(X-C 1):K[X]).natDegree=2 := by
      rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]
    have hQ : q.natDegree<Fintype.card J := by
      rw [hq,natDegree_mul w hq0,d] at hD
      omega
    have hEval (j : J) : q.eval (z j)=0 := by
      have e := hc j
      rw [hq,eval_double_factor] at e
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (h0 j) (sub_ne_zero.mpr (h1 j)))
    exact False.elim (hq0 (q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hz hEval hQ))

omit [DecidableEq J] in
/-- For a finite support in one old atomic fibre, enough signed terminal requests
force any exact decoder to keep a different message for every polynomial. -/
theorem finite_support_cardinal_lower {H A : Type*} [Fintype H] [Fintype A]
    (z : J→K) (hz : Function.Injective z) (h0 : ∀ j,z j≠0) (h1 : ∀ j,z j≠1)
    (poly : H→K[X]) (hp : Function.Injective poly)
    (a b : K) (ha : ∀ x,(poly x).eval 0=a) (hb : ∀ x,(poly x).eval 1=b)
    (hD : ∀ x,(poly x).natDegree<Fintype.card J+2)
    (enc : H→A) (dec : A→J→K)
    (correct : ∀ x j,dec (enc x) j=(poly x).eval (z j)) :
    Fintype.card H≤Fintype.card A := by
  apply Fintype.card_le_of_injective enc
  intro x y hx
  apply hp
  apply sub_eq_zero.mp
  apply enough_frequencies_force_zero z hz h0 h1
  · simp [ha]
  · simp [hb]
  · exact (natDegree_sub_le (poly x) (poly y)).trans_lt ((max_lt_iff).mpr ⟨hD x,hD y⟩)
  · intro j
    have e := correct x j
    rw [hx,correct y j] at e
    simp [e]

#print axioms residual_two_factors
#print axioms residual_from_same_atoms
#print axioms eval_double_factor
#print axioms isolator_eval
#print axioms isolator_offdiag
#print axioms isolator_diag
#print axioms isolator_degree
#print axioms blend_eval
#print axioms blend_eval_diag
#print axioms blend_atoms_zero
#print axioms blend_degree
#print axioms min_linear_record_channels
#print axioms enough_frequencies_force_zero
#print axioms finite_support_cardinal_lower
end Q10Mix
