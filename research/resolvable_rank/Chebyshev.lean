import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open Real
open scoped BigOperators
namespace ResolvableChebyshev

def angle (d j : ℕ) : ℝ := ((j:ℝ)+1/2)*Real.pi/d

def action (d j : ℕ) : ℝ := (1+cos (angle d j))/2

theorem action_legal (d j : ℕ) : action d j∈Set.Icc (0:ℝ) 1 := by
  dsimp [action]
  constructor <;> linarith [neg_one_le_cos (angle d j),cos_le_one (angle d j)]

/-- Finite telescoping, so the DCT grid identity below is not an assumed frame. -/
theorem cosine_progression (d : ℕ) (x : ℝ) :
    2*sin (x/2)*(∑j∈Finset.range d,cos (((j:ℝ)+1/2)*x))=sin ((d:ℝ)*x) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    have hh := sin_sub_sin (((d:ℝ)+1)*x) ((d:ℝ)*x)
    rw [show (((d:ℝ)+1)*x-(d:ℝ)*x)/2=x/2 by ring,
      show (((d:ℝ)+1)*x+(d:ℝ)*x)/2=((d:ℝ)+1/2)*x by ring] at hh
    push_cast
    linarith

theorem node_cos_sum {d m : ℕ} (hd : 0<d) (hm : 0<m) (hm2 : m<2*d) :
    (∑j∈Finset.range d,cos ((m:ℝ)*angle d j))=0 := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hm2' : (m:ℝ)<2*d := by exact_mod_cast hm2
  have hx : 0<(m:ℝ)*Real.pi/d/2 := by positivity
  have hx' : (m:ℝ)*Real.pi/d/2<Real.pi := by
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (div_lt_iff₀ hd').mpr
    nlinarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi hx hx'
  have hh := cosine_progression d ((m:ℝ)*Real.pi/d)
  have harg : (d:ℝ)*((m:ℝ)*Real.pi/d)=(m:ℝ)*Real.pi := by field_simp
  rw [harg,sin_nat_mul_pi] at hh
  have hsum : (∑j∈Finset.range d,cos (((j:ℝ)+1/2)*((m:ℝ)*Real.pi/d)))=
      ∑j∈Finset.range d,cos ((m:ℝ)*angle d j) := by
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    unfold angle
    ring
  rw [hsum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt (mul_pos (by norm_num) hs))

theorem node_cos_square {d k : ℕ} (hd : 0<d) (hk : 0<k) (hkd : k<d) :
    (∑j∈Finset.range d,(cos ((k:ℝ)*angle d j))^2)=(d:ℝ)/2 := by
  have hz := node_cos_sum hd (show 0<2*k by omega) (show 2*k<2*d by omega)
  have harg : ∀j,2*((k:ℝ)*angle d j)=((2*k:ℕ):ℝ)*angle d j := by intro j;push_cast;ring
  simp_rw [cos_sq,harg,Finset.sum_add_distrib,←Finset.sum_div]
  rw [hz]
  simp

theorem node_cos_cross_lt {d k l : ℕ} (hd : 0<d) (hk : 0<k)
    (hkl : k<l) (hld : l<d) :
    (∑j∈Finset.range d,cos ((k:ℝ)*angle d j)*cos ((l:ℝ)*angle d j))=0 := by
  have hplus := node_cos_sum hd (show 0<l+k by omega) (show l+k<2*d by omega)
  have hminus := node_cos_sum hd (show 0<l-k by omega) (show l-k<2*d by omega)
  have hpoint : ∀j,cos ((k:ℝ)*angle d j)*cos ((l:ℝ)*angle d j)=
      (cos (((l+k:ℕ):ℝ)*angle d j)+cos (((l-k:ℕ):ℝ)*angle d j))/2 := by
    intro j
    rw [Nat.cast_add,Nat.cast_sub (by omega : k≤l),add_mul,sub_mul,cos_add,cos_sub]
    ring
  simp_rw [hpoint,←Finset.sum_div,Finset.sum_add_distrib]
  rw [hplus,hminus]
  norm_num

theorem node_dct_gram {d k l : ℕ} (hd : 0<d) (hk : 0<k) (hl : 0<l)
    (hkd : k<d) (hld : l<d) :
    (∑j∈Finset.range d,cos ((k:ℝ)*angle d j)*cos ((l:ℝ)*angle d j))=
      if k=l then (d:ℝ)/2 else 0 := by
  by_cases heq : k=l
  · subst l
    simpa only [ite_true,←pow_two] using node_cos_square hd hk hkd
  · rw [if_neg heq]
    rcases lt_or_gt_of_ne heq with h | h
    · exact node_cos_cross_lt hd hk h hld
    · simpa only [mul_comm] using node_cos_cross_lt hd hl h hkd

/-- Energy of the centered finite frame, used with the *proved* DCT Gram. -/
theorem frame_energy {q d : ℕ} (a : Fin q→ℝ) (X : Fin q→Fin d→ℝ)
    (hzero : ∀k,∑j,X k j=0)
    (hgram : ∀k l,∑j,X k j*X l j=if k=l then (d:ℝ)/2 else 0) :
    (∑j,(1+2*∑k,a k*X k j)^2)=(d:ℝ)+2*(d:ℝ)*∑k,(a k)^2 := by
  have hz : (∑j,∑k,a k*X k j)=0 := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,hzero,mul_zero]
    simp
  have hsq : (∑j,(∑k,a k*X k j)^2)=((d:ℝ)/2)*∑k,(a k)^2 := by
    have hpoint : ∀j,(∑k,a k*X k j)^2=∑k,∑l,(a k*a l)*(X k j*X l j) := by
      intro j
      rw [pow_two,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      ring
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    have hswap : (∑k,∑j,∑l,(a k*a l)*(X k j*X l j))=
        ∑k,∑l,∑j,(a k*a l)*(X k j*X l j) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [←Finset.mul_sum,hgram,mul_ite,mul_zero]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hpoint : ∀j,(1+2*∑k,a k*X k j)^2=
      1+4*(∑k,a k*X k j)+4*(∑k,a k*X k j)^2 := by intro j;ring
  simp_rw [hpoint,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [hz,hsq]
  simp
  ring

def weight (q : ℕ) (theta : ℝ) (j : Fin (q+1)) : ℝ :=
  (1+2*∑k:Fin q,cos (((k:ℕ)+1:ℕ)*theta)*cos ((((k:ℕ)+1:ℕ):ℝ)*angle (q+1) j))/(q+1:ℕ)

theorem weight_energy (q : ℕ) (theta : ℝ) :
    (∑j,(weight q theta j)^2)=
      (1+2*∑k:Fin q,(cos ((((k:ℕ)+1:ℕ):ℝ)*theta))^2)/(q+1:ℕ) := by
  have hz : ∀k:Fin q,∑j:Fin (q+1),cos ((((k:ℕ)+1:ℕ):ℝ)*angle (q+1) j)=0 := by
    intro k
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => cos ((((k:ℕ)+1:ℕ):ℝ)*angle (q+1) j)) (q+1)]
    exact node_cos_sum (by omega) (by omega) (by omega)
  have hg : ∀k l:Fin q,∑j:Fin (q+1),
      cos ((((k:ℕ)+1:ℕ):ℝ)*angle (q+1) j)*cos ((((l:ℕ)+1:ℕ):ℝ)*angle (q+1) j)=
      if k=l then ((q+1:ℕ):ℝ)/2 else 0 := by
    intro k l
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => cos ((((k:ℕ)+1:ℕ):ℝ)*angle (q+1) j)*cos ((((l:ℕ)+1:ℕ):ℝ)*angle (q+1) j)) (q+1)]
    convert node_dct_gram (by omega : 0<q+1) (by omega : 0<(k:ℕ)+1)
      (by omega : 0<(l:ℕ)+1) (by omega : (k:ℕ)+1<q+1) (by omega : (l:ℕ)+1<q+1) using 1
    simp [Fin.ext_iff]
  have he := frame_energy (fun k:Fin q => cos ((((k:ℕ)+1:ℕ):ℝ)*theta))
    (fun k j => cos ((((k:ℕ)+1:ℕ):ℝ)*angle (q+1) j)) hz hg
  simp_rw [weight,div_pow,←Finset.sum_div]
  rw [he]
  have hq : ((q+1:ℕ):ℝ)≠0 := by positivity
  field_simp
  <;> simp [mul_comm]
  <;> ring

theorem weight_energy_upper (q : ℕ) (theta : ℝ) :
    (∑j,(weight q theta j)^2)≤2-1/(q+1:ℕ) := by
  rw [weight_energy]
  have hs : (∑k:Fin q,(cos ((((k:ℕ)+1:ℕ):ℝ)*theta))^2)≤(q:ℝ) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ)
      (fun (k:Fin q) (_:k∈Finset.univ) => cos_sq_le_one ((((k:ℕ)+1:ℕ):ℝ)*theta))
  have hq : (0:ℝ)<(q+1:ℕ) := by positivity
  apply (div_le_iff₀ hq).mpr
  have hc : (1/((q+1:ℕ):ℝ))*((q+1:ℕ):ℝ)=1 := by field_simp
  push_cast at hs hc hq ⊢
  nlinarith

/-- Tensor product of the actual root weights; the cost is 2^p repetitions per node. -/
theorem tensor_energy (p q : ℕ) (theta : Fin p→ℝ) :
    (∑j:Fin p→Fin (q+1),(∏i,weight q (theta i) (j i))^2)≤(2:ℝ)^p := by
  simp_rw [←Finset.prod_pow]
  rw [←Fintype.prod_sum (fun i:Fin p => fun j:Fin (q+1) => (weight q (theta i) j)^2)]
  have hh : ∏i:Fin p,(∑j:Fin (q+1),(weight q (theta i) j)^2)≤∏i:Fin p,(2:ℝ) := by
    apply Finset.prod_le_prod
    · intro i hi
      positivity
    · intro i hi
      have hp : (0:ℝ)≤1/((q+1:ℕ):ℝ) := by positivity
      exact (weight_energy_upper q (theta i)).trans (by linarith)
  simpa using hh

/-- Two independent samples at each real node leave nonnegative Gaussian variance. -/
theorem variance_room {v energy : ℝ} (hv : 0≤v) (he : energy≤2) :
    0≤v-v*energy/2 := by nlinarith

/-- A mode and its bounded alias differ by at most two. -/
theorem alias_error_bound {original aliased : ℝ} (ho : |original|≤1) (ha : |aliased|≤1) :
    |original-aliased|≤2 := by
  have hh : |original|+|aliased|≤2 := by linarith
  exact (abs_sub_le original 0 aliased).trans (by simpa using hh)

/-- Once each tail mode has a bounded alias, no Lebesgue-constant multiplier is needed. -/
theorem finite_tail_bound {ι : Type*} [Fintype ι] (a u v : ι→ℝ)
    (h : ∀i,|u i-v i|≤2) : |∑i,a i*(u i-v i)|≤2*∑i,|a i| := by
  calc
    _ ≤ ∑i,|a i*(u i-v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i,2*|a i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      nlinarith [h i,abs_nonneg (a i)]
    _ = _ := by rw [Finset.mul_sum]

end ResolvableChebyshev
#print axioms ResolvableChebyshev.action_legal
#print axioms ResolvableChebyshev.cosine_progression
#print axioms ResolvableChebyshev.node_cos_sum
#print axioms ResolvableChebyshev.node_cos_square
#print axioms ResolvableChebyshev.node_cos_cross_lt
#print axioms ResolvableChebyshev.node_dct_gram
#print axioms ResolvableChebyshev.frame_energy
#print axioms ResolvableChebyshev.weight_energy
#print axioms ResolvableChebyshev.weight_energy_upper
#print axioms ResolvableChebyshev.tensor_energy
#print axioms ResolvableChebyshev.variance_room
#print axioms ResolvableChebyshev.alias_error_bound
#print axioms ResolvableChebyshev.finite_tail_bound
