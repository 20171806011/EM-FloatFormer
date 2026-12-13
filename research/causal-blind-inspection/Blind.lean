import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Blind
open Real Set Finset


/- Identification by the joint signature versus identifying marginal lists. -/
section Rank
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {I J : Type} [Fintype I] [Fintype J]

theorem marginal_rank (L : V →ₗ[ℝ] (I → ℝ)) (h : Function.Injective L) :
    Module.finrank ℝ V ≤ Fintype.card I := by
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h

theorem joint_rank (L : V →ₗ[ℝ] (I → ℝ)) (h : Function.Injective L)
    (hz : ∀ x,∑ i,L x i=0) (i : I) :
    Module.finrank ℝ V + 1 ≤ Fintype.card I := by
  classical
  let f := (LinearMap.funLeft ℝ ℝ (fun j : {j : I // j≠i} => (j:I))).comp L
  have hf : Function.Injective f := by
    intro x y hxy
    apply h
    have ht (j : I) (hj : j ≠ i) : L x j=L y j :=
      congrFun hxy (⟨j,hj⟩ : {j : I // j≠i})
    funext j
    by_cases hj : j=i
    · subst j
      have hg : (∑ l,(L x l-L y l)) = L x i-L y i := by
        rw [Finset.sum_eq_single i]
        · intro k _ hk; rw [ht k hk,sub_self]
        · simp
      rw [Finset.sum_sub_distrib,hz,hz] at hg
      linarith
    · exact ht j hj
  have hc := Fintype.card_subtype_lt (p:=fun j : I => j≠i) (x:=i) (by simp)
  exact Nat.succ_le_of_lt ((marginal_rank f hf).trans_lt hc)

theorem omitted_row (x b : I → ℝ) (h : ∀ i,|b i|≤1) :
    (∑ i,b i*x i)^2 ≤ Fintype.card I * ∑ i,(x i)^2 := by
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ b x).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ _i : I,(1:ℝ)^2 := Finset.sum_le_sum (fun i _ =>
          sq_le_sq.mpr (by simpa only [abs_one] using h i))
    _ = _ := by simp

theorem stable_rows (x : I → ℝ) (b : J → I → ℝ) (h : ∀ j i, |b j i|≤1) :
    (∑ i,(x i)^2) + (∑ j,(∑ i,b j i*x i)^2) ≤
      (1+(Fintype.card I:ℝ)*Fintype.card J)*(∑ i,(x i)^2) := by
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => omitted_row x (b j) (h j))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  linarith only [ht]

theorem blind_rectangle {a b c d : ℝ}
    (h0 : a+b+c+d=0) (h1 : c+d=0) (h2 : b+d=0) :
    a=d ∧ b= -d ∧ c= -d := by
  constructor
  · linarith
  · constructor <;> linarith

theorem missing_corner {a b c d : ℝ}
    (h0 : a+b+c+d=0) (h1 : c+d=0) (h2 : b+d=0)
    (h3 : a=0 ∨ b=0 ∨ c=0 ∨ d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  obtain ⟨ha,hb,hc⟩ := blind_rectangle h0 h1 h2
  rcases h3 with h|h|h|h <;> constructor <;> try linarith
  all_goals constructor <;> try linarith
  all_goals constructor <;> linarith

theorem upper_spectrum (κ : I → ℝ) (h : ∀ i,0<κ i)
    (e : I → ℝ) :
    ∑ i, (κ i)^2*(e i)^2 / (κ i)^2 = ∑ i,(e i)^2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (h i).ne')]

end Rank


/- The signed pair kernel acts on arbitrary finite channels, not just mergers. -/
section Pair
variable {I Y : Type} [Fintype I] [Fintype Y]

theorem variance_cell (m x : I → ℝ) (u z : ℝ) (hu : ∑ i,m i = u)
    (hz : ∑ i,m i*x i = u*z) :
    (∑ i,m i*(x i-z)^2) = (∑ i,m i*(x i)^2) -u*z^2 := by
  have he : (∑ i,m i*(x i-z)^2) =
      (∑ i,m i*(x i)^2) - (∑ i,m i*x i)*(2*z)+(∑ i,m i)*z^2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hu,hz]
  ring

theorem residual_sum (w : I → ℝ) (T : I → Y → ℝ) (u : Y → ℝ)
    (x : I → ℝ) (z : Y → ℝ) (hu : ∀ y, ∑ i,w i*T i y = u y)
    (hz : ∀ y, ∑ i,w i*T i y*x i=u y*z y) (ht : ∀ i, ∑ y,T i y=1) :
    (∑ y,∑ i, w i*T i y*(x i-z y)^2) =
      (∑ i,w i*(x i)^2)-(∑ y,u y*(z y)^2) := by
  have he y := variance_cell (fun i => w i*T i y) x _ _ (hu y) (hz y)
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum,ht,mul_one]

theorem cross_sum (w x : I → ℝ) (T : I → Y → ℝ) (u z : Y → ℝ)
    (hu : ∀ y, u y ≠ 0) (hz : ∀ y, ∑ i,w i*T i y*x i = u y*z y) :
    (∑ i,∑ j,(w i*x i)*(w j*x j)*(∑ y,T i y*T j y/u y))
      = ∑ y,u y*(z y)^2 := by
  have hc (i j : I) : (w i*x i)*(w j*x j)*(∑ y,T i y*T j y/u y) =
       ∑ y,(w i*T i y*x i)*(w j*T j y*x j)/u y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hc]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [← Finset.sum_mul,hz]
  field_simp [hu y]

theorem pair_energy [DecidableEq I] (w : I → ℝ) (T : I → Y → ℝ)
    (u : Y → ℝ) (x : I → ℝ) (z : Y → ℝ)
    (hw : ∀ i,w i ≠ 0) (hp : ∀ y,u y ≠ 0)
    (hu : ∀ y, ∑ i,w i*T i y = u y)
    (hz : ∀ y, ∑ i,w i*T i y*x i=u y*z y) (ht : ∀ i, ∑ y,T i y=1) :
    (∑ i,∑ j,(w i*x i)*(w j*x j)*
         ((if i=j then 1/w i else 0)-(∑ y,T i y*T j y/u y))) =
    (∑ y,∑ i,w i*T i y*(x i-z y)^2) := by
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [cross_sum w x T u z hp hz,residual_sum w T u x z hu hz ht]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    field_simp [hw i]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem proj_pos (w : I → ℝ) (T : I → Y → ℝ) (u : Y → ℝ)
    (x : I → ℝ) (z : Y → ℝ) (hu : ∀ y, ∑ i,w i*T i y = u y)
    (hz : ∀ y, ∑ i,w i*T i y*x i=u y*z y) (ht : ∀ i, ∑ y,T i y=1)
    (hw : ∀ i,0≤w i) (hp : ∀ i y,0≤ T i y) :
    (∑ y,u y*(z y)^2) ≤ (∑ i,w i*(x i)^2) := by
  apply sub_nonneg.mp
  rw [← residual_sum w T u x z hu hz ht]
  exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (hw _) (hp _ _)) (sq_nonneg _)))

theorem fit_optimal (w : I → ℝ) (x : I → ℝ) (u z b : ℝ) (hu : ∑ i,w i = u)
    (hz : ∑ i,w i*x i = u*z) :
    (∑ i,w i*(x i-b)^2) = (∑ i,w i*(x i-z)^2) + u*(z-b)^2 := by
  have hd : (∑ i,w i*((x i-z)*(2*(z-b))))=0 := by
    have hb : (∑ i,w i*(x i-z)) = 0 := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hu,hz]
      simp
    rw [show (∑ i,w i*((x i-z)*(2*(z-b)))) = (∑ i,w i*(x i-z))*(2*(z-b)) from by
      rw [Finset.sum_mul]; simp only [mul_assoc],hb,zero_mul]
  have he : (∑ i,w i*(x i-b)^2) =
      (∑ i,w i*(x i-z)^2) + (∑ i,w i)*(z-b)^2 +
          (∑ i,w i*((x i-z)*(2*(z-b)))) := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hd,hu,add_zero]

end Pair


/- Covariance accounting on the independent-block index set, including both
   orientations of a pair. The stochastic input is a covariance majorant. -/
section Cov
variable {I : Type} [Fintype I] [DecidableEq I]

def eqn (i j : I) : ℝ := if i=j then 1 else 0
theorem eqn_mass (i : I) : (∑ j,eqn i j)=1 := by simp [eqn]
theorem diag_exclude (i j : I) (h : i≠j) : (∑ k,eqn i k*eqn j k)=0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : i=k
  · subst k
    simp [eqn,Ne.symm h]
  · simp [eqn,hi]

def charge (i j k l : I) (g v : ℝ) :=
  (eqn i k+eqn i l+eqn j k+eqn j l)*g+
    (eqn i k*eqn j l+eqn j k*eqn i l)*v

theorem charge_whole (i j : I) (g v : ℝ) :
    (∑ k,∑ l,charge i j k l g v) = 4*Fintype.card I*g+2*v := by
  unfold charge
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,←Finset.mul_sum,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul,eqn_mass]
  ring

theorem charge_diag (i j : I) (g v : ℝ) (h : i≠j) :
    (∑ k,charge i j k k g v)=4*g := by
  unfold charge
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,eqn_mass,
    diag_exclude _ _ h,diag_exclude _ _ (Ne.symm h)]
  ring

theorem trim (f u : I → I → ℝ) (hf : ∀ k,f k k=0)
    (hu : ∀ k l,k≠l → f k l ≤ u k l) :
    (∑ k,∑ l,f k l) ≤ (∑ k,∑ l,u k l)-(∑ k,u k k) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hd : (∑ l,eqn k l * u k k)=u k k := by rw [←Finset.sum_mul,eqn_mass,one_mul]
  conv_rhs => rhs; rw [← hd]
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun l _ => ?_)
  by_cases hk : k=l
  · subst l; simp [hf,eqn]
  · simpa [eqn,hk] using hu k l hk

theorem overlap_total (g v : ℝ) (c : I → I → I → I → ℝ)
    (hz : ∀ i j k,c i i j k=0) (hz' : ∀ i j k,c i j k k=0)
    (h : ∀ i j k l,i≠j → k≠l → c i j k l ≤ charge i j k l g v) :
    (∑ i,∑ j,∑ k,∑ l,c i j k l)
      ≤ (Fintype.card I:ℝ)*(Fintype.card I-1)*(4*(Fintype.card I-1)*g+2*v) := by
  let n := (Fintype.card I:ℝ)
  have hs (i j : I) (hij : i≠j) :
      (∑ k,∑ l,c i j k l) ≤ 4*(n-1)*g+2*v := by
    have ht := trim (c i j) (fun k l => charge i j k l g v)
      (hz' i j) (fun k l hkl => h i j k l hij hkl)
    rw [charge_whole,charge_diag i j g v hij] at ht
    unfold n
    linarith only [ht]
  have ht := trim (fun i j => ∑ k,∑ l,c i j k l)
    (fun _ _ => 4*(n-1)*g+2*v) (fun i => by simp [hz]) hs
  apply ht.trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
  ring

theorem paired_variance {n g v : ℝ} (hn : 2≤n) :
    n*(n-1)*(4*(n-1)*g+2*v)/(n*(n-1))^2 = 4*g/n+2*v/(n*(n-1)) := by
  have hn' : 0<n := by linarith
  have hs : 0<n-1 := by linarith
  field_simp

theorem from_variance {n b θ : ℝ} (hn : 2≤n) :
    4*(b*θ)/n + 2*(b^2)/(n*(n-1)) ≤ 4*(b/n)*θ + 4*(b/n)^2 := by
  have hn' : 0<n := by linarith
  have hs : 0<n-1 := by linarith
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg b)]

theorem tail_budget (θ L : ℝ) :
    16*(4*L*θ+4*L^2) ≤ (θ/2+33*L)^2 := by
  linarith only [sq_nonneg (θ-62*L),sq_nonneg L]

theorem binary_median_cost (b : ℕ) :
    (2:ℝ)^b * (1/4:ℝ)^b = (1/2:ℝ)^b := by
  rw [←mul_pow]
  norm_num

theorem certificate_interval {v θ L : ℝ} (hθ : 0≤θ)
    (h : |v-θ| ≤ θ/2+33*L) :
    (2/3)*max 0 (v-33*L) ≤ θ ∧ θ ≤ 2*max 0 (v+33*L) := by
  obtain ⟨hm,hp⟩ := abs_le.mp h
  constructor
  · rcases max_choice (0:ℝ) (v-33*L) with hx|hx <;> rw [hx] <;> linarith
  · linarith only [hm,le_max_right (0:ℝ) (v+33*L)]

theorem null_pass {v L κ ε : ℝ} 
    (h : |v| ≤ 33*L) (budget : 33*L ≤ κ^2*ε^2) :
    2*max 0 (v+33*L) ≤ (2*κ*ε)^2 := by
  rcases max_choice (0:ℝ) (v+33*L) with hx|hx
  · rw [hx, mul_zero]; exact sq_nonneg _
  · rw [hx]
    linarith only [(abs_le.mp h).2,budget]

end Cov


/- The lower bound: keep every sign alignment in the second moment. -/
section Rad
theorem cross_pow (a b : ℝ) (i j : ℕ) (h : Even (i+j)) :
    a^i * b^j + b^i * a^j ≤ a^(i+j) + b^(i+j) := by
  calc
    _ ≤ |a|^i * |b|^j + |b|^i * |a|^j := by
        simp only [← abs_pow,← abs_mul]
        exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ |a|^(i+j) + |b|^(i+j) := by
        rw [pow_add,pow_add]
        rcases le_total |a| |b| with hab|hab
        · have hi := sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hab i)
          have hj := sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hab j)
          linarith only [mul_nonneg hi hj]
        · have hi := sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hab i)
          have hj := sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hab j)
          linarith only [mul_nonneg hi hj]
    _ = _ := by rw [h.pow_abs, h.pow_abs]

theorem trapezoid (a b : ℝ) (k : ℕ) :
    2 * (∑ i ∈ Finset.range (2*k+1), a^i * b^(2*k+1-1-i))
      ≤ (2*(k:ℝ)+1)*(a^(2*k)+b^(2*k)) := by
  rw [two_mul]
  nth_rw 2 [geom_sum₂_comm]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i ∈ Finset.range (2*k+1), (a^(2*k)+b^(2*k)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have he : i + (2*k+1-1-i) = 2*k := by
        have := Finset.mem_range.mp hi
        omega
      have hh := cross_pow a b i (2*k+1-1-i) (by rw [he]; exact even_two_mul k)
      rw [he] at hh
      exact hh
    _ = _ := by simp [nsmul_eq_mul,mul_add]

theorem sign_step (a b s w : ℝ) (k : ℕ) (hd : a-b=2*s) (hs : s^2=w^2) :
    s*a^(2*k+1) + (-s)*b^(2*k+1) ≤ w^2*((2*(k:ℝ)+1)*(a^(2*k)+b^(2*k))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (trapezoid a b k) (sq_nonneg w))
  have ht := geom_sum₂_mul a b (2*k+1)
  rw [hd] at ht
  let z := ∑ i ∈ Finset.range (2*k+1), a^i * b^(2*k+1-1-i)
  change z*(2*s)=_ at ht
  change _ ≤ w^2*(2*z)
  apply le_of_eq
  linear_combination -s*ht + 2*z*hs

def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_square (b : Bool) : (sg b)^2=1 := by cases b <;> norm_num [sg]
theorem sg_neg (b : Bool) : sg (!b) = -sg b := by cases b <;> norm_num [sg]

variable {I : Type} [Fintype I] [DecidableEq I]

def oneFlip (i : I) (u : I → Bool) (j : I) : Bool := if i=j then !(u j) else u j
def S (w : I → ℝ) (u : I → Bool) := ∑ i,w i*sg (u i)
def WT (w : I → ℝ) : ℝ := ∑ i,(w i)^2

omit [DecidableEq I] in
theorem WT_nonneg (w : I → ℝ) : 0 ≤ WT w := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] in
theorem involutive_one (i : I) : Function.Involutive (oneFlip i) := by
  intro u
  funext j
  by_cases h : i=j <;> simp [oneFlip,h]

variable (w : I → ℝ)

theorem step_sum (i : I) (u : I → Bool) :
    S w u - S w (oneFlip i u) = 2 * (w i * sg (u i)) := by
  unfold S
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [oneFlip,sg_neg]; ring
  · intro j _ hn
    simp [oneFlip,Ne.symm hn]
  · simp

theorem one_renew (i : I) (k : ℕ) :
    (∑ u : I → Bool, w i * sg (u i) * (S w u)^(2*k+1))
      ≤ w i ^ 2 * (2*(k:ℝ)+1)*(∑ u : I → Bool, (S w u)^(2*k)) := by
  let f := Function.Involutive.toPerm _ (involutive_one i)
  let h (u : I → Bool) := w i * sg (u i) * (S w u)^(2*k+1)
  let g (u : I → Bool) := (S w u)^(2*k)
  have hh (u) : h u+h (f u) ≤ w i ^ 2 * (2*(k:ℝ)+1)*(g u+g (f u)) := by
    change w i*sg (u i)*_ + w i*sg (oneFlip i u i)*_ ≤ _
    rw [show oneFlip i u i = !(u i) from by simp [oneFlip], sg_neg, mul_neg, mul_assoc (w i ^ 2) (2*(k:ℝ)+1)]
    exact sign_step _ _ _ _ _ (step_sum w i u) (by rw [mul_pow,sg_square,mul_one])
  have hp := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hh u)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_add_distrib,
    Equiv.sum_comp f h,Equiv.sum_comp f g] at hp
  change (∑ u,h u) ≤ w i ^ 2 * (2*(k:ℝ)+1)*(∑ u,g u)
  linarith only [hp]

def mom (k : ℕ) : ℝ := ∑ u : I → Bool, (S w u)^k

theorem even_step (k : ℕ) :
    mom w (2*(k+1)) ≤ WT w*(2*(k:ℝ)+1)*mom w (2*k) := by
  have hx (u : I → Bool) :
      (S w u)^(2*(k+1)) = ∑ i, w i * sg (u i) * (S w u)^(2*k+1) := by
    rw [← Finset.sum_mul, show 2*(k+1)=2*k+1+1 from by omega,pow_succ,mul_comm]
    rfl
  calc
    _ = ∑ i,∑ u : I → Bool,w i * sg (u i)*(S w u)^(2*k+1) := by
      unfold mom
      simp_rw [hx]
      rw [Finset.sum_comm]
    _ ≤ ∑ i : I,w i ^ 2 * (2*(k:ℝ)+1)*mom w (2*k) :=
      Finset.sum_le_sum (fun i _ => one_renew w i k)
    _ = _ := by unfold WT; rw [Finset.sum_mul,Finset.sum_mul]

theorem odd_zero (k : ℕ) : mom w (2*k+1) = 0 := by
  let g (u : I → Bool) (j : I) := !(u j)
  let f := Function.Involutive.toPerm g (by intro u; funext i; simp [g])
  have hs (u : I → Bool) : S w (f u) = - S w u := by
    change (∑ i,w i*sg (!(u i))) = _
    simp [sg_neg,S, mul_neg]
  have h := Equiv.sum_comp f (fun u => (S w u)^(2*k+1))
  have he (u : I → Bool) : S w (f u)^(2*k+1) = -(S w u)^(2*k+1) := by
    rw [hs,pow_succ,show (-S w u)^(2*k)=(S w u)^(2*k) from (even_two_mul k).neg_pow _,pow_succ]
    ring
  simp only [he,Finset.sum_neg_distrib] at h
  unfold mom
  linarith only [h]

theorem even_nonnegative (k : ℕ) : 0 ≤ mom w (2*k) :=
  Finset.sum_nonneg fun _u _ => (even_two_mul k).pow_nonneg _

end Rad


section Bound
theorem one_binom (n k : ℕ) :
    (n.choose (k+1) : ℝ) * ((k:ℝ)+1) ≤ (n.choose k : ℝ) * n := by
  have he : n.choose (k+1) * (k+1) ≤ n.choose k * n := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast he

theorem two_binom (n k : ℕ) :
    (n.choose (2*(k+1)) : ℝ) * (2*(k:ℝ)+1)^2 ≤ (n.choose (2*k) : ℝ) * n^2 := by
  rw [show 2*(k+1)=2*k+1+1 from by omega]
  have h := one_binom n (2*k)
  have j := one_binom n (2*k+1)
  push_cast at h j
  have hs : (n.choose (2*k+1+1) : ℝ) * (2*k+1) ≤ (n.choose (2*k+1):ℝ) * n :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) j
  linarith only [mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ 2*k+1 by positivity),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable (w : I → ℝ) (z : J → ℝ)

def term (n : ℕ) (a : ℝ) (k : ℕ) :=
  (n.choose k : ℝ) * a^k * mom w k * mom z k

theorem term_odd (n k : ℕ) (a : ℝ) : term w z n a (2*k+1)=0 := by
  unfold term
  rw [odd_zero]
  ring

theorem term_nonneg (n k : ℕ) (a : ℝ) : 0 ≤ term w z n a (2*k) := by
  unfold term
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    ((even_two_mul k).pow_nonneg _)) (even_nonnegative _ _)) (even_nonnegative _ _)

theorem next_term (n k : ℕ) (a : ℝ) :
    term w z n a (2*(k+1)) ≤
      ((n:ℝ)^2*a^2*WT w*WT z)*term w z n a (2*k) := by
  unfold term
  calc
    _ ≤ (n.choose (2*(k+1)) : ℝ) * a^(2*(k+1)) *
        (WT w*(2*(k:ℝ)+1)*mom w (2*k)) *
        (WT z*(2*(k:ℝ)+1)*mom z (2*k)) := by
      have he := (even_two_mul (k+1)).pow_nonneg a
      have hx := mul_nonneg (Nat.cast_nonneg (n.choose (2*(k+1))) (α:=ℝ)) he
      have hi := even_step w k
      exact mul_le_mul (mul_le_mul_of_nonneg_left hi hx) (even_step z k)
        (even_nonnegative _ _) (mul_nonneg hx ((even_nonnegative _ _).trans hi))
    _ = ((n.choose (2*(k+1)) : ℝ)*(2*(k:ℝ)+1)^2) *
        (a^2*WT w*WT z*a^(2*k)*mom w (2*k)*mom z (2*k)) := by
      rw [show 2*(k+1)=2*k+2 from by omega,pow_add]
      ring
    _ ≤ ((n.choose (2*k) : ℝ)*n^2) *
        (a^2*WT w*WT z*a^(2*k)*mom w (2*k)*mom z (2*k)) :=
      mul_le_mul_of_nonneg_right (two_binom n k)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) (WT_nonneg w)) (WT_nonneg z))
          ((even_two_mul k).pow_nonneg _)) (even_nonnegative _ _)) (even_nonnegative _ _))
    _ = _ := by ring

theorem prefix_term (n k : ℕ) (a : ℝ)
    (h : 4*(n:ℝ)^2*a^2*WT w*WT z ≤ 1) :
    3*(∑ l ∈ Finset.range (2*k),term w z n a l) + 4*term w z n a (2*k)
      ≤ 4*term w z n a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 from by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,term_odd, show 2*k+1+1=2*(k+1) from by omega]
    linarith only [ih,mul_le_mul_of_nonneg_right h (term_nonneg w z n k a),
      next_term w z n k a]

theorem all_terms (n l : ℕ) (a : ℝ)
    (h : 4*(n:ℝ)^2*a^2*WT w*WT z ≤ 1) :
    3*(∑ j ∈ Finset.range l,term w z n a j) ≤ 4*term w z n a 0 := by
  rcases Nat.even_or_odd l with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [hk,←two_mul]
    linarith only [prefix_term w z n k a h,term_nonneg w z n k a]
  · rw [hk,Finset.sum_range_succ]
    linarith only [prefix_term w z n k a h,term_nonneg w z n k a]

theorem expansion (n : ℕ) (a : ℝ) :
    (∑ u : I → Bool,∑ v : J → Bool,(a*S w u*S z v+1)^n) =
      ∑ k ∈ Finset.range (n+1),term w z n a k := by
  simp_rw [add_pow,one_pow,mul_one]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term mom
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun v _ => by simp only [mul_pow]; ring)

theorem all_overlaps (n : ℕ) (a : ℝ)
    (h : 4*(n:ℝ)^2*a^2*WT w*WT z ≤ 1) :
    3*(∑ u : I → Bool,∑ v : J → Bool,(a*S w u*S z v+1)^n) ≤
      4*(Fintype.card (I → Bool) : ℝ)*Fintype.card (J → Bool) := by
  rw [expansion]
  apply (all_terms w z n (n+1) a h).trans_eq
  simp only [term,mom,pow_zero, Nat.choose_zero_right, Nat.cast_one,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  ring

end Bound


/- One clipped allocation supports BOTH fourth-power cost and quadratic score. -/
section Water
theorem clip_linear {p q z l x : ℝ}
    (hb : x ≤ 1/2)
    (hk : q*z^3=p*l ∨ (z=1/2 ∧ q*z^3 ≤ p*l)) :
    p*l*(x-z) ≤ q*z^3*(x-z) := by
  rcases hk with hk | ⟨hz,hk⟩
  · rw [hk]
  · exact mul_le_mul_of_nonpos_right hk (by linarith)

theorem clip_fourth {p q z l x : ℝ} (hq : 0≤q)
    (hb : x ≤ 1/2)
    (hk : q*z^3=p*l ∨ (z=1/2 ∧ q*z^3 ≤ p*l)) :
    q*z^4 + 4*l*(p*x-p*z) ≤ q*x^4 := by
  have hr : 0 ≤ q*(x-z)^2*((x+z)^2+2*z^2) := by positivity
  linarith only [hr,clip_linear hb hk]

theorem clip_second {p q z l x : ℝ} (hq : 0≤q)
    (hb : |x| ≤ 1/2)
    (hk : q*z^3=p*l ∨ (z=1/2 ∧ q*z^3 ≤ p*l)) :
    q*z^4 + 2*l*(p*|x|-p*z) ≤ q*z^2*x^2 := by
  have hr : 0 ≤ q*z^2*(|x|-z)^2 := by positivity
  linarith only [hr,clip_linear hb hk,
    congrArg (fun b : ℝ => q*z^2*b) (sq_abs x)]

variable {J M : Type} [Fintype J] [Fintype M]

def Clip (p q z : J → ℝ) (l : ℝ) : Prop :=
  ∀ j,q j*z j^3=p j*l ∨ (z j=1/2 ∧ q j*z j^3 ≤ p j*l)

def cost (q z : J → ℝ) := ∑ j,q j*z j^4

def mass (p z : J → ℝ) := ∑ j,p j*z j

omit [Fintype J] in
theorem clip_of_product {p k z : J → ℝ} {l : ℝ} (hp : ∀ j,0 ≤ p j)
    (hk : ∀ j,p j*k j^4*z j^3=l ∨ (z j=1/2 ∧ p j*k j^4*z j^3≤l)) :
    Clip p (fun j => (p j)^2*(k j)^4) z l := by
  intro j
  rcases hk j with hj | ⟨hz,hj⟩
  · left; linear_combination (p j)*hj
  · right; exact ⟨hz, by linarith only [mul_le_mul_of_nonneg_left hj (hp j)]⟩

theorem global_minimum {p q z w : J → ℝ} {l : ℝ} (hl : 0≤l) (hq : ∀ j,0≤q j)
    (hc : Clip p q z l) (hw : ∀ j,w j≤1/2) (hm : mass p z ≤ mass p w) :
    cost q z ≤ cost q w := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    clip_fourth (hq j) (hw j) (hc j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_sub_distrib] at h
  change cost q z + 4*l*(mass p w-mass p z) ≤ cost q w at h
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hm))) h

def score (q z : J → ℝ) (x : M → J → ℝ) :=
  ∑ m,∑ j,q j*z j^2*(x m j)^2

def absMass (p : J → ℝ) (x : M → J → ℝ) := ∑ m,∑ j,p j*|x m j|

theorem score_tangent {p q z : J → ℝ} {l : ℝ} {x : M → J → ℝ}
    (hq : ∀ j,0≤q j) (hc : Clip p q z l) (hw : ∀ m j,|x m j|≤1/2) :
    (Fintype.card M:ℝ)*cost q z + 2*l*(absMass p x-Fintype.card M*mass p z)
        ≤ score q z x := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun m _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => clip_second (hq j) (hw m j) (hc j)))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h
  exact h

theorem all_alternatives {p q z : J → ℝ} {l : ℝ} {x : M → J → ℝ}
    (hl : 0≤l) (hq : ∀ j,0≤q j) (hc : Clip p q z l)
    (hw : ∀ m j, |x m j|≤1/2)
    (hm : (Fintype.card M:ℝ)*mass p z ≤ absMass p x) :
    (Fintype.card M:ℝ)*cost q z ≤ score q z x :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hm)))
    (score_tangent hq hc hw)

theorem posterior_certificate {D c t l u θ : ℝ} (hl : 0<l)
    (ht : c + 2*l*(2*D-t) ≤ θ) (hu : θ≤u) :
    D ≤ t/2 + (u-c)/(4*l) := by
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

theorem signal_cost (p k z : J → ℝ) :
    WT (fun j => p j*k j^2*z j^2) = cost (fun j => p j^2*k j^4) z := by
  unfold WT cost
  exact Finset.sum_congr rfl fun j _ => by ring

theorem signal_one_le (p k z : J → ℝ) (j : J) :
    (p j*k j^2*z j^2)^2 ≤ cost (fun i => p i^2*k i^4) z := by
  rw [← signal_cost]
  exact Finset.single_le_sum (f:=fun i => (p i*k i^2*z i^2)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem row_variance {p k z : J → ℝ} (x : J → ℝ)
    (hp : ∀ j,0 ≤ p j) :
    (∑ j,p j*(p j*k j^3*z j^2*x j)^2) ≤
      √(cost (fun i => p i^2*k i^4) z) * ∑ j,p j^2*k j^4*z j^2*(x j)^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have h := signal_one_le p k z j
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by have := hp j; positivity)] at h'
  apply le_trans _ (mul_le_mul_of_nonneg_right h'
    (show (0:ℝ) ≤ p j^2*k j^4*z j^2*(x j)^2 by positivity))
  exact le_of_eq (by ring)

theorem density_product (a b : ℝ) :
    ((1+a)*(1+b)+(1-a)*(1-b))/2=1+a*b := by ring

theorem density_score (a b : ℝ) :
    ((1+a)*(1+b)-(1+a)*(1-b)-(1-a)*(1+b)+(1-a)*(1-b))/4=a*b := by ring

theorem weight_merge (k z u v u' v' : ℝ) :
    (k*z*u*v)*(k*z*u'*v') = (k^2*z^2)*(u*u')*(v*v') := by ring

theorem deterministic_cutoff_good {v c θ L : ℝ} (hc : 0<c) (hl : 32*L ≤ c)
    (h : c ≤ θ) (hv : v ≤ 4*L*θ+4*L^2) (hp : 0≤L) :
    48*v ≤ 11*(θ-c/4)^2 := by
  have hθ : 0<θ := lt_of_lt_of_le hc h
  have h1 := mul_le_mul_of_nonneg_right (hl.trans h) hθ.le
  have h2 := pow_le_pow_left₀ (by positivity) (hl.trans h) 2
  have h3 := pow_le_pow_left₀ (show 0≤3*θ/4 by positivity)
    (show 3*θ/4≤θ-c/4 by linarith) 2
  linarith only [h1,h2,h3,hv]

theorem deterministic_cutoff_null {v c L : ℝ} (hl : 32*L ≤ c)
    (hv : v ≤ 4*L^2) (hp : 0≤L) : 16*v ≤ (c/4)^2 := by
  linarith only [pow_le_pow_left₀ (by positivity) hl 2,hv]

theorem indistinguish_point {f : ℝ} (p : ℝ) (hf : 0≤f) (ht : f≤1) :
    p*f-f ≤ ((p-1)^2 + (p-1))/2 + 1/8 := by
  linarith only [sq_nonneg ((p-1)-(f-1/2)),mul_nonneg hf (sub_nonneg.mpr ht)]

theorem indistinguish {w L f : M → ℝ}
    (hw : ∀ m,0≤w m) (hm : ∑ m,w m=1)
    (hp : ∑ m,w m*L m=1) (hc : 3*(∑ m,w m*L m^2)≤4)
    (hf : ∀ m,0≤f m) (ht : ∀ m,f m≤1) :
    (∑ m,w m*(L m*f m))-(∑ m,w m*f m)≤7/24 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun m _ =>
    mul_le_mul_of_nonneg_left (indistinguish_point (L m) (hf m) (ht m)) (hw m))
  have hh : (∑ m, w m * (((L m-1)^2 + (L m-1))/2 + 1/8)) =
      (∑ m,w m*L m^2)*(1/2) - (∑ m,w m*L m)*(1/2)+(∑ m,w m)*(1/8) := by
    rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,
      ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hh,hp,hm] at h
  simp_rw [mul_sub,Finset.sum_sub_distrib] at h
  linarith only [hc,h]

end Water


section PairTail
variable {J M : Type} [Fintype J] [Fintype M]

theorem threshold_alignment {n c m : ℝ} (hn : 0<n) (hc : 0<c) (hm : 0≤m)
    (hb : 32*√(m/c)≤n) : 32*(√(m*c)/n)≤c := by
  have he : √(m*c)=√(m/c)*c := by
    conv_rhs => rhs; rw [←Real.sqrt_sq hc.le]
    rw [←Real.sqrt_mul (by positivity), show m/c*c^2=m*c from by field_simp]
  rw [he,←mul_div_assoc,div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right hb hc.le]

theorem finite_null {v c b L : ℝ} (hc : 0<c)
    (hl : 32*L≤c) (hv : v≤4*L^2) (hp : 0≤L)
    (hb : b*(c/4)^2≤v) : b≤1/16 := by
  apply le_of_mul_le_mul_right _ (show 0<(c/4)^2 by positivity)
  linarith only [hb,deterministic_cutoff_null hl hv hp]

theorem finite_damage {v c b θ L : ℝ} (hc : 0<c) (hl : 32*L≤c)
    (h : c≤θ) (hv : v≤4*L*θ+4*L^2) (hp : 0≤L)
    (hb : b*(θ-c/4)^2≤v) : b≤11/48 := by
  have hθ : 0<θ-c/4 := by linarith
  apply le_of_mul_le_mul_right _ (show 0<(θ-c/4)^2 by positivity)
  linarith only [hb,deterministic_cutoff_good hc hl h hv hp]

theorem mean_weight (M : Type) [Fintype M] [Nonempty M] :
    WT (fun _ : M => (1:ℝ)/(Fintype.card M))=1/(Fintype.card M:ℝ) := by
  have hm : (0:ℝ)<Fintype.card M := by exact_mod_cast Fintype.card_pos
  unfold WT
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem testing_overlap [DecidableEq J] [DecidableEq M] [Nonempty M]
    (n : ℕ) (p k z : J → ℝ)
    (h : 4*(n:ℝ)^2*cost (fun j => p j^2*k j^4) z ≤ (Fintype.card M:ℝ)) :
    3*(∑ u : M → Bool,∑ v : J → Bool, (S (fun _ : M => 1/(Fintype.card M:ℝ)) u *
        S (fun j => p j*k j^2*z j^2) v+1)^n) ≤
      4*(Fintype.card (M → Bool):ℝ)*Fintype.card (J → Bool) := by
  have hm : (0:ℝ)<Fintype.card M := by exact_mod_cast Fintype.card_pos
  have ht : 4*(n:ℝ)^2*(1:ℝ)^2*WT (fun _ : M => 1/(Fintype.card M:ℝ))*
      WT (fun j => p j*k j^2*z j^2) ≤ 1 := by
    rw [mean_weight,signal_cost]
    field_simp
    exact h
  simpa only [one_mul] using all_overlaps _ _ n 1 ht

theorem likelihood_denial {w L f : M → ℝ}
    (hw : ∀ m,0≤w m) (hm : ∑ m,w m=1)
    (hp : ∑ m,w m*L m=1) (hc : 3*(∑ m,w m*L m^2)≤4)
    (hf : ∀ m,0≤f m) (ht : ∀ m,f m≤1)
    (h : (∑ m,w m*f m)≤1/4) :
    (∑ m,w m*(L m*f m)) < 3/4 := by
  linarith only [indistinguish hw hm hp hc hf ht,h]

theorem old_reward (p : J → ℝ) (z : J → ℝ) (hp : ∑ j,p j=1) :
    (∑ j,p j*((1+z j)/2)) - 1/2 = mass p z / 2 := by
  simp_rw [←mul_div_assoc, mul_add, mul_one,← Finset.sum_div,Finset.sum_add_distrib]
  unfold mass
  rw [hp]
  ring

theorem signature_conditional (p k f s : ℝ) :
    p/4*(1+k*s)*(1+f) + p/4*(1-k*s)*(1-f) = p/2*(1+s*k*f) := by ring

theorem joint_positive {p k f s : ℝ} (hp : 0<p) (hk : -1<k) (h : k<1)
    (hf : |f|≤1/2) (hs : s=1 ∨ s= -1) :
    0 < p/4*(1+k*s)*(1+f) := by
  have h1 : 0<1+f := by linarith [(abs_le.mp hf).1]
  have h2 : 0<1+k*s := by rcases hs with rfl|rfl <;> linarith
  positivity

theorem single_cell [DecidableEq M] (f : M → ℝ) :
    (∑ i,∑ j, (if i=j then 0 else f i*f j)) =
      (∑ i,f i)^2-(∑ i,(f i)^2) := by
  rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have h : (∑ j,if i=j then f i*f j else 0)=(f i)^2 := by
    rw [Fintype.sum_ite_eq,sq]
  rw [← h,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : i=j <;> simp [h])

end PairTail


section Bayes
/- v+ and v- average an old action over the third truth coordinate
   conditional on the branch; the compressed action's base value is b. -/
variable {J M : Type} [Fintype J] [Fintype M]

theorem row_cell {x v w a : ℝ} (hv : v∈Icc (0:ℝ) 1)
    (hw : w∈Icc (0:ℝ) 1) (ha : |a|=1) :
    ((1+a*x)*v+(1-a*x)*w)/2 ≤ (v+w)/2 + |x|/2 := by
  have h : |v-w|≤1 := abs_le.mpr ⟨by linarith [hv.1,hw.2],by linarith [hv.2,hw.1]⟩
  have hh : a*x*(v-w)≤|x| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_mul,ha,one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  linarith only [hh]

theorem row_total {p x v w : J → ℝ} {a b : ℝ} (hp : ∀ j,0≤p j)
    (hv : ∀ j,v j∈Icc (0:ℝ) 1) (hw : ∀ j,w j∈Icc (0:ℝ) 1) (ha : |a|=1)
    (hb : ∑ j,p j*((v j+w j)/2)≤b) :
    (∑ j,p j*(((1+a*x j)*v j+(1-a*x j)*w j)/2))-b ≤
      (∑ j,p j*|x j|)/2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (row_cell (x:=x j) (hv j) (hw j) ha) (hp j)
  conv_rhs at h => arg 2; ext; rw [mul_add,← mul_div_assoc]
  rw [Finset.sum_add_distrib] at h
  simp_rw [←mul_div_assoc,←Finset.sum_div] at h
  simp_rw [←mul_div_assoc,←Finset.sum_div] at hb ⊢
  linarith

theorem joint_advantage {p : J → ℝ} {x : M → J → ℝ} {a b : M → ℝ}
    (ha : ∀ m,a m ≤ (∑ j,p j*|x m j|)/2)
    (hb : ∀ m,b m ≤ (∑ j,p j*|x m j|)/2) :
    (∑ m,(a m+b m)) ≤ absMass p x :=
  Finset.sum_le_sum (fun m _ => by linarith only [ha m,hb m])

theorem sign_policy {v z : ℝ} (hv : v^2=1) :
    ((1+v*z)*((1+v)/2)+(1-v*z)*((1-v)/2))/2=(1+z)/2 := by
  linear_combination (z/2)*hv

theorem one_pair_square {p d M : ℝ} (hm : 0<M) :
    (p/M)^2*(M*d)^2 = p^2*d^2 := by field_simp

theorem one_pair_mean {p d M e : ℝ} (hm : 0<M) :
    (p/M)^2*(M*d)*e^2 = p^2*d*e^2/M := by field_simp

theorem cap_value {p k z : J → ℝ} (hp : ∀ j,p j∈Icc (0:ℝ) 1)
    (hk : ∀ j,k j∈Icc (0:ℝ) 1) (hz : ∀ j,z j∈Icc (0:ℝ) (1/2))
    (hw : ∑ j,p j=1) : cost (fun j => p j^2*k j^4) z ≤ 1/16 := by
  unfold cost
  calc
    _ ≤ ∑ j,p j*1*(1/2:ℝ)^4 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : p j^2 ≤ p j := by nlinarith [(hp j).1,(hp j).2]
      have h2 := pow_le_pow_left₀ (hk j).1 (hk j).2 4
      rw [one_pow] at h2
      exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hp j).1)
        (pow_le_pow_left₀ (hz j).1 (hz j).2 4) (by positivity) (by simp [(hp j).1])
    _ = _ := by simp only [mul_one,←Finset.sum_mul,hw]; norm_num

theorem zero_observed {p k z : J → ℝ} (hc : cost (fun j => p j^2*k j^4) z=0)
    (j : J) (hp : 0<p j) (hk : 0<k j) : z j=0 := by
  have h := signal_one_le p k z j
  rw [hc] at h
  by_contra hn
  have ht : 0 < (p j*k j^2*z j^2)^2 := by positivity
  exact ht.not_ge h

end Bayes


section Events
variable {J : Type} [Fintype J]

theorem optimal_polarity (x : ℝ) :
    ∃ v:ℝ, v^2=1 ∧ x=v*|x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h]; ring⟩

theorem tied_half (p v : J → ℝ) (hp : ∑ j,p j=1) :
    (∑ j,p j*((1+v j)/2+(1-v j)/2)/2) = 1/2 := by
  calc
    _ = ∑ j,p j/2 := Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [←Finset.sum_div,hp]

theorem all_polarities (p v x : J → ℝ) (hp : ∑ j,p j=1)
    (hv : ∀ j,(v j)^2=1) (hx : ∀ j,x j=v j*|x j|) :
    (∑ j,p j*(((1+x j)*((1+v j)/2)+(1-x j)*((1-v j)/2))/2))-1/2 =
      (∑ j,p j*|x j|)/2 := by
  rw [← show mass p (fun j => |x j|) = (∑ j,p j*|x j|) from rfl,
    ←old_reward p _ hp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := sign_policy (z:=|x j|) (hv j)
  rw [← hx j] at h
  rw [h]

theorem hinge_pair (a b : ℝ) :
    (max (a+b) a+max (a-b) a)/2 - a = |b|/2 := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h,max_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h,max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

theorem hinge_mass {p k x : ℝ} (hp : 0≤p) (hk : 0≤k) :
    (max (p/2+p*k*x/2) (p/2)+max (p/2-p*k*x/2) (p/2))/2 - p/2 =
      p*k*|x|/4 := by
  rw [hinge_pair,abs_div,abs_mul,abs_of_nonneg (mul_nonneg hp hk),abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem recover_signal {p k x : ℝ} (hk : 0<k) :
    2*(p*k*|x|/4)/k = p*|x|/2 := by field_simp; ring

theorem witness_charge {p k z x : ℝ} (h : |x|≤1/2) :
    p^2*k^4*z^2*x^2 ≤ 2*(p*k^3*z^2)*(p*k*|x|/4) := by
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  rw [←pow_two,sq_abs] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (show 0≤p^2*k^4*z^2 by positivity)]

theorem clipped_identity {p k z l : ℝ} (h : p*k^4*z^3=l) :
    p^2*k^4*z^4=l*(p*z) := by
  linear_combination p*z*h

end Events

end Blind
end
#print axioms Blind.marginal_rank
#print axioms Blind.joint_rank
#print axioms Blind.omitted_row
#print axioms Blind.stable_rows
#print axioms Blind.blind_rectangle
#print axioms Blind.missing_corner
#print axioms Blind.upper_spectrum
#print axioms Blind.variance_cell
#print axioms Blind.residual_sum
#print axioms Blind.cross_sum
#print axioms Blind.pair_energy
#print axioms Blind.proj_pos
#print axioms Blind.fit_optimal
#print axioms Blind.eqn_mass
#print axioms Blind.diag_exclude
#print axioms Blind.charge_whole
#print axioms Blind.charge_diag
#print axioms Blind.trim
#print axioms Blind.overlap_total
#print axioms Blind.paired_variance
#print axioms Blind.from_variance
#print axioms Blind.tail_budget
#print axioms Blind.binary_median_cost
#print axioms Blind.certificate_interval
#print axioms Blind.null_pass
#print axioms Blind.cross_pow
#print axioms Blind.trapezoid
#print axioms Blind.sign_step
#print axioms Blind.sg_square
#print axioms Blind.sg_neg
#print axioms Blind.WT_nonneg
#print axioms Blind.involutive_one
#print axioms Blind.step_sum
#print axioms Blind.one_renew
#print axioms Blind.even_step
#print axioms Blind.odd_zero
#print axioms Blind.even_nonnegative
#print axioms Blind.one_binom
#print axioms Blind.two_binom
#print axioms Blind.term_odd
#print axioms Blind.term_nonneg
#print axioms Blind.next_term
#print axioms Blind.prefix_term
#print axioms Blind.all_terms
#print axioms Blind.expansion
#print axioms Blind.all_overlaps
#print axioms Blind.clip_linear
#print axioms Blind.clip_fourth
#print axioms Blind.clip_second
#print axioms Blind.clip_of_product
#print axioms Blind.global_minimum
#print axioms Blind.score_tangent
#print axioms Blind.all_alternatives
#print axioms Blind.posterior_certificate
#print axioms Blind.signal_cost
#print axioms Blind.signal_one_le
#print axioms Blind.row_variance
#print axioms Blind.density_product
#print axioms Blind.density_score
#print axioms Blind.weight_merge
#print axioms Blind.deterministic_cutoff_good
#print axioms Blind.deterministic_cutoff_null
#print axioms Blind.indistinguish_point
#print axioms Blind.indistinguish
#print axioms Blind.threshold_alignment
#print axioms Blind.finite_null
#print axioms Blind.finite_damage
#print axioms Blind.mean_weight
#print axioms Blind.testing_overlap
#print axioms Blind.likelihood_denial
#print axioms Blind.old_reward
#print axioms Blind.signature_conditional
#print axioms Blind.joint_positive
#print axioms Blind.single_cell
#print axioms Blind.row_cell
#print axioms Blind.row_total
#print axioms Blind.joint_advantage
#print axioms Blind.sign_policy
#print axioms Blind.one_pair_square
#print axioms Blind.one_pair_mean
#print axioms Blind.cap_value
#print axioms Blind.zero_observed
#print axioms Blind.optimal_polarity
#print axioms Blind.tied_half
#print axioms Blind.all_polarities
#print axioms Blind.hinge_pair
#print axioms Blind.hinge_mass
#print axioms Blind.recover_signal
#print axioms Blind.witness_charge
#print axioms Blind.clipped_identity
