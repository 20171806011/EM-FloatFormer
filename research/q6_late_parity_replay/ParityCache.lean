import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Q6Parity

abbrev Signature := Bool × Bool × Bool

def truth (a b : Bool) : Signature := (a,b,xor a b)
def err (a b : Bool) : Nat := if a = b then 0 else 1
def taskWeight (t p : Signature) : Nat :=
  err t.1 p.1 + err t.2.1 p.2.1 + 2*err t.2.2 p.2.2
def minCost (d0 d1 : Signature) (a b : Bool) : Nat :=
  min (taskWeight (truth a b) d0) (taskWeight (truth a b) d1)

/-- Every two-prototype Hamming menu has at least four units of weighted
loss, averaging over the four old states: weights are (1,1,2). -/
theorem two_prototype_certificate (d0 d1 : Signature) :
    4 ≤ minCost d0 d1 false false + minCost d0 d1 false true +
        minCost d0 d1 true false + minCost d0 d1 true true := by
  rcases d0 with ⟨a,b,c⟩
  rcases d1 with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def tally (f : Bool → Bool → Nat) : Nat :=
  f false false + f false true + f true false + f true true

def errorsU (p : Bool → Bool → Signature) : Nat := tally (fun a b => err a (p a b).1)
def errorsV (p : Bool → Bool → Signature) : Nat := tally (fun a b => err b (p a b).2.1)
def errorsParity (p : Bool → Bool → Signature) : Nat :=
  tally (fun a b => err (xor a b) (p a b).2.2)

/-- The encoder is arbitrary, and the decoder can choose different readouts per question. -/
theorem one_bit_arbitrary_encoder (enc : Bool → Bool → Bool) (read : Bool → Signature) :
    let p := fun a b => read (enc a b)
    4 ≤ errorsU p + errorsV p + 2*errorsParity p := by
  dsimp only
  have h (a b : Bool) :
      minCost (read false) (read true) a b ≤ taskWeight (truth a b) (read (enc a b)) := by
    cases hv : enc a b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h0 := two_prototype_certificate (read false) (read true)
  have h1 := h false false
  have h2 := h false true
  have h3 := h true false
  have h4 := h true true
  simp only [taskWeight,truth,errorsU,errorsV,errorsParity,tally] at *
  omega

theorem deterministic_choice_bound (eU eV eP : Nat) (h : 4 ≤ eU+eV+2*eP) :
    2 ≤ eU ∨ 2 ≤ eV ∨ 1 ≤ eP := by omega

def singleton (a b : Bool) : Signature :=
  let p := a || b
  (p,p,p)

def intactParity (a b : Bool) : Signature :=
  (false,false,xor a b)

def twoBit (a b : Bool) : Signature := (a,b,xor a b)

theorem singleton_counts :
    errorsU singleton=1 ∧ errorsV singleton=1 ∧ errorsParity singleton=1 := by decide

theorem intact_parity_counts :
    errorsU intactParity=2 ∧ errorsV intactParity=2 ∧ errorsParity intactParity=0 := by decide

theorem two_bit_counts :
    errorsU twoBit=0 ∧ errorsV twoBit=0 ∧ errorsParity twoBit=0 := by decide

theorem no_wave_counts (c : Signature) :
    errorsU (fun _ _ => c)=2 ∧ errorsV (fun _ _ => c)=2 ∧
      errorsParity (fun _ _ => c)=2 := by
  rcases c with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> decide

inductive PairName where | uv | uw | vw

def pairOf (pair : PairName) (u v flip : Bool) : Bool × Bool :=
  let w := xor (xor u v) flip
  match pair with
  | .uv => (u,v)
  | .uw => (u,w)
  | .vw => (v,w)

/-- Under either fixed flip value, every pair of true task labels is already uniform.
Mixing those flip values cannot reveal p to any pairwise label law. -/
theorem every_pair_uniform_each_flip (pair : PairName) (x y flip : Bool) :
    tally (fun u v => if pairOf pair u v flip = (x,y) then 1 else 0) = 1 := by
  cases pair <;> cases x <;> cases y <;> cases flip <;> decide

section Ordered
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Here a = 1−2p, where p is the independent post-seal flip probability. -/
def future (a e : R) : R := (1-a)/2+a*e

theorem independent_flip_identity (p e : R) :
    p*(1-e)+(1-p)*e = future (1-2*p) e := by
  unfold future
  ring

theorem irreducible_future_noise (a e : R) (ha : 0 ≤ a) (he : 0 ≤ e) :
    (1-a)/2 ≤ future a e := by
  unfold future
  linarith [mul_nonneg ha he]

/-- The affine weighted bound survives any finite probability mixture of deterministic
one-bit policies. Each deterministic table has an arbitrary decoder. -/
theorem mixture_preserves_bound {K : Type*} (S : Finset K) (w u v q : K → R)
    (hW : ∀ i ∈ S, 0 ≤ w i) (hSum : (∑ i∈S,w i)=1)
    (h : ∀ i ∈ S, 1 ≤ u i+v i+2*q i) :
    1 ≤ (∑ i∈S,w i*u i)+(∑ i∈S,w i*v i)+2*(∑ i∈S,w i*q i) := by
  have hL : (∑ i∈S,w i) ≤ ∑ i∈S,w i*(u i+v i+2*q i) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa using mul_le_mul_of_nonneg_left (h i hi) (hW i hi)
  rw [hSum] at hL
  simp only [mul_add,Finset.sum_add_distrib] at hL
  have he : (∑ i ∈ S,w i*(2*q i)) = 2*(∑ i ∈ S,w i*q i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he] at hL
  exact hL

/-- Normalization of the exact deterministic certificate. -/
theorem normalized_certificate (enc : Bool → Bool → Bool) (read : Bool → Signature) :
    let p := fun a b => read (enc a b)
    (1:R) ≤ (errorsU p:R)/4+(errorsV p:R)/4+2*((errorsParity p:R)/4) := by
  dsimp only
  have h := one_bit_arbitrary_encoder enc read
  push_cast at *
  have k : (4:R) ≤ (errorsU (fun a b => read (enc a b)):R) +
        (errorsV (fun a b => read (enc a b)):R) +
        2*(errorsParity (fun a b => read (enc a b)):R) := by exact_mod_cast h
  linarith

/-- Exact lower minimax risk of public mixtures of shared one-bit codes. -/
theorem shared_mixed_floor (a eu ev eq m : R) (ha : 0 ≤ a)
    (h : 1 ≤ eu+ev+2*eq) (hu : eu ≤ m) (hv : ev ≤ m) (hq : future a eq ≤ m) :
    1/(2*(1+a)) ≤ m := by
  rw [div_le_iff₀ (by linarith : (0:R) < 2*(1+a))]
  have A := mul_le_mul_of_nonneg_left h ha
  have B := mul_le_mul_of_nonneg_left hu ha
  have C := mul_le_mul_of_nonneg_left hv ha
  simp only [future] at hq
  simp only [mul_add] at A
  linarith

theorem shared_mixed_attained (a : R) (ha : 0 ≤ a) (hA : a ≤ 1) :
    ∃ lam : R, 0 ≤ lam ∧ lam ≤ 1 ∧
      (1-lam)/4+lam/2 = 1/(2*(1+a)) ∧
      future a ((1-lam)/4) = 1/(2*(1+a)) := by
  have h : 0 < 1+a := by linarith
  refine ⟨(1-a)/(1+a),div_nonneg (by linarith) h.le, (div_le_one₀ h).mpr (by linarith),?_,?_⟩
  · field_simp [ne_of_gt h]; ring
  · unfold future
    field_simp [ne_of_gt h]; ring

theorem shared_deterministic_floor (a m : R) (eU eV eP : Nat)
    (ha : 0 ≤ a) (_hA : a ≤ 1) (h : 4 ≤ eU+eV+2*eP)
    (hu : (eU:R)/4 ≤ m) (hv : (eV:R)/4 ≤ m) (hp : future a ((eP:R)/4) ≤ m) :
    future a (1/4) ≤ m := by
  rcases deterministic_choice_bound eU eV eP h with h1|h2|h3
  · have k : (2:R) ≤ eU := by exact_mod_cast h1
    unfold future
    linarith
  · have k : (2:R) ≤ eV := by exact_mod_cast h2
    unfold future
    linarith
  · have k : (1:R) ≤ eP := by exact_mod_cast h3
    have q := mul_le_mul_of_nonneg_left (show (1:R)/4 ≤ (eP:R)/4 by linarith) ha
    unfold future at hp ⊢
    linarith

theorem singleton_deterministic_value (a : R) (hA : a ≤ 1) : (1:R)/4 ≤ future a (1/4) := by
  unfold future
  linarith

/-- One private field is allocated source-independently; no other decoder sees that
field. The inequalities already give that field an optimal answer on its task. -/
theorem private_mixed_floor (a wu wv wq eu ev eq m : R)
    (ha : 0 ≤ a) (hbudget : wu+wv+wq ≤ 1)
    (hu : (1-wu)/2 ≤ eu) (hv : (1-wv)/2 ≤ ev) (hq : (1-a*wq)/2 ≤ eq)
    (U : eu ≤ m) (V : ev ≤ m) (Q : eq ≤ m) :
    (1+a)/(2*(1+2*a)) ≤ m := by
  rw [div_le_iff₀ (by linarith : (0:R) < 2*(1+2*a))]
  have A := mul_le_mul_of_nonneg_left hbudget ha
  have B := mul_le_mul_of_nonneg_left hu ha
  have C := mul_le_mul_of_nonneg_left hv ha
  have D := mul_le_mul_of_nonneg_left U ha
  have E := mul_le_mul_of_nonneg_left V ha
  linarith [A,B,C,D,E,hq,Q]

theorem private_mixed_attained (a : R) (ha : 0 ≤ a) :
    ∃ w wq : R, 0 ≤ w ∧ 0 ≤ wq ∧ w+w+wq=1 ∧
      (1-w)/2 = (1+a)/(2*(1+2*a)) ∧ (1-a*wq)/2 = (1+a)/(2*(1+2*a)) := by
  have h : 0 < 1+2*a := by linarith
  refine ⟨a/(1+2*a),1/(1+2*a),div_nonneg ha h.le,div_nonneg zero_le_one h.le,?_,?_,?_⟩
  all_goals field_simp [ne_of_gt h]; ring

theorem strict_shared_better (a : R) (ha : 0 < a) :
    1/(2*(1+a)) < (1+a)/(2*(1+2*a)) := by
  apply (div_lt_div_iff₀ (by linarith : (0:R)<2*(1+a)) (by linarith : (0:R)<2*(1+2*a))).mpr
  nlinarith [mul_pos ha ha]

theorem shared_private_equal_unpredictable :
    (1:R)/(2*(1+0)) = (1+0)/(2*(1+2*0)) := by ring
end Ordered

#print axioms two_prototype_certificate
#print axioms one_bit_arbitrary_encoder
#print axioms deterministic_choice_bound
#print axioms singleton_counts
#print axioms intact_parity_counts
#print axioms two_bit_counts
#print axioms no_wave_counts
#print axioms every_pair_uniform_each_flip
#print axioms independent_flip_identity
#print axioms irreducible_future_noise
#print axioms mixture_preserves_bound
#print axioms normalized_certificate
#print axioms shared_mixed_floor
#print axioms shared_mixed_attained
#print axioms shared_deterministic_floor
#print axioms singleton_deterministic_value
#print axioms private_mixed_floor
#print axioms private_mixed_attained
#print axioms strict_shared_better
#print axioms shared_private_equal_unpredictable
end Q6Parity
