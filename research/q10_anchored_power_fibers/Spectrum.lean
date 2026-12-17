import Anchor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff

open Polynomial Complex
open scoped BigOperators

namespace Q10Power

theorem mix_conj_power (z : ℂ) (hz : normSq z=1) {i N : ℕ} (hi : i≤N) :
    z^N*(bar z)^i = z^(N-i) := by
  conv_lhs => rw [←Nat.sub_add_cancel hi]
  rw [pow_add,mul_assoc,←mul_pow,unit_mul_bar z hz,one_pow,mul_one]

noncomputable def wavePolynomial {N : ℕ} (x : Fin (N+1)→ℂ) : ℂ[X] :=
    ∑ i, C (x i) * X ^ (i:ℕ)

noncomputable def waveReflected {N : ℕ} (x : Fin (N+1)→ℂ) : ℂ[X] :=
    ∑ i, C (bar (x i)) * X ^ (N-(i:ℕ))

noncomputable def powerPolynomial {N : ℕ} (x : Fin (N+1)→ℂ) : ℂ[X] :=
    wavePolynomial x * waveReflected x

theorem wave_poly_eval {N : ℕ} (x : Fin (N+1)→ℂ) (z : ℂ) :
    (wavePolynomial x).eval z=∑ i,x i*z^(i:ℕ) := by
  unfold wavePolynomial
  change evalRingHom z (∑ i,C (x i)*X^(i:ℕ)) = _
  simp

theorem reflected_poly_eval {N : ℕ} (x : Fin (N+1)→ℂ) (z : ℂ) (hz : normSq z=1) :
    (waveReflected x).eval z=z^N*bar ((wavePolynomial x).eval z) := by
  unfold waveReflected
  rw [wave_poly_eval]
  simp only [bar,map_sum,Finset.mul_sum,map_mul,map_pow]
  change evalRingHom z (∑ i, C ((starRingEnd ℂ) (x i))*X^(N-(i:ℕ))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (C (bar (x i))*X^(N-(i:ℕ))).eval z=_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  rw [mul_left_comm,mix_conj_power z hz (Nat.le_of_lt_succ i.isLt)]

theorem spectrum_times_monomial {N : ℕ} (x : Fin (N+1)→ℂ) (z : ℂ) (hz : normSq z=1) :
    (powerPolynomial x).eval z=z^N*((normSq ((wavePolynomial x).eval z):ℝ):ℂ) := by
  unfold powerPolynomial
  rw [eval_mul,reflected_poly_eval x z hz,mul_left_comm,Complex.mul_conj]

theorem polynomial_degree_bound {N : ℕ} (x : Fin (N+1)→ℂ) :
    (powerPolynomial x).natDegree≤2*N := by
  have q : (wavePolynomial x).natDegree≤N := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)).trans (Nat.le_of_lt_succ i.isLt)
  have p : (waveReflected x).natDegree≤N := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)).trans (Nat.sub_le _ _)
  unfold powerPolynomial
  exact natDegree_mul_le.trans (by omega)

theorem no_finite_angle_alias_for_power {N : ℕ} (x y : Fin (N+1)→ℂ)
    {J : Type*} [Fintype J] (z : J→ℂ) (hz : Function.Injective z)
    (unit : ∀ j,normSq (z j)=1) (hN : 2*N<Fintype.card J)
    (h : ∀ j, normSq ((wavePolynomial x).eval (z j))=normSq ((wavePolynomial y).eval (z j))) :
    powerPolynomial x=powerPolynomial y := by
  apply equal_product_if_enough_bins z hz _ _
  · exact (polynomial_degree_bound x).trans_lt hN
  · exact (polynomial_degree_bound y).trans_lt hN
  · intro j
    rw [spectrum_times_monomial x (z j) (unit j),spectrum_times_monomial y (z j) (unit j),h j]

theorem equal_product_has_all_same_powers {N : ℕ} (x y : Fin (N+1)→ℂ)
    (h : powerPolynomial x=powerPolynomial y) (z : ℂ) (hz : normSq z=1) :
    normSq ((wavePolynomial x).eval z)=normSq ((wavePolynomial y).eval z) := by
  have u : z≠0 := Complex.normSq_pos.mp (by rw [hz]; exact zero_lt_one)
  apply Complex.ofReal_inj.mp
  apply mul_left_cancel₀ (pow_ne_zero _ u)
  rw [←spectrum_times_monomial x z hz,←spectrum_times_monomial y z hz,h]

theorem coefficient_is_autocorrelation {N : ℕ} (x : Fin (N+1)→ℂ) (k : ℕ) :
    (powerPolynomial x).coeff (N+k) =
      ∑ i : Fin (N+1), ∑ j : Fin (N+1), if (i:ℕ)=(j:ℕ)+k then x i*bar (x j) else 0 := by
  unfold powerPolynomial wavePolynomial waveReflected
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,C_mul_X_pow_eq_monomial,monomial_mul_monomial]
  change lcoeff ℂ (N+k) (∑ i : Fin (N+1),∑ j : Fin (N+1),(monomial ((i:ℕ)+(N-(j:ℕ)))) (x i*bar (x j))) = _
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ((monomial ((i:ℕ)+(N-(j:ℕ)))) (x i*bar (x j))).coeff (N+k)=_
  have hj := Nat.le_of_lt_succ j.isLt
  have h : (i:ℕ)+(N-(j:ℕ))=N+k ↔ (i:ℕ)=(j:ℕ)+k := by omega
  simp [coeff_monomial,Finsupp.single_apply,h]

#print axioms mix_conj_power
#print axioms wave_poly_eval
#print axioms reflected_poly_eval
#print axioms spectrum_times_monomial
#print axioms polynomial_degree_bound
#print axioms no_finite_angle_alias_for_power
#print axioms equal_product_has_all_same_powers
#print axioms coefficient_is_autocorrelation
end Q10Power
