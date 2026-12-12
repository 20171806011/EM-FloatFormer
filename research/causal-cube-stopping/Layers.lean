import Extremal
import Mathlib.Data.Nat.Choose.Sum
noncomputable section
namespace Transcript

-- The number of subsets of [d] of cardinality strictly less than k.
def layerSum (d k : ℕ) := ∑ i ∈ Finset.range k, d.choose i

theorem layer_empty (d : ℕ) : layerSum d 0=0 := by simp [layerSum]

theorem layer_step (d k : ℕ) : layerSum d (k+1)=layerSum d k + d.choose k :=
  Finset.sum_range_succ _ _

theorem layer_one (d : ℕ) : layerSum d 1=1 := by
  rw [layer_step,layer_empty,Nat.choose_zero_right]

theorem layer_two (d : ℕ) : layerSum d 2=d+1 := by
  rw [layer_step,layer_one,Nat.choose_one_right,Nat.add_comm]

theorem layer_zero (k : ℕ) : layerSum 0 (k+1)=1 := by
  induction k with
  | zero => exact layer_one 0
  | succ k ih =>
    rw [layer_step,ih,Nat.choose_eq_zero_of_lt (by omega),Nat.add_zero]

theorem layer_pascal (d k : ℕ) :
    layerSum (d+1) (k+1) = layerSum d (k+1) + layerSum d k := by
  induction k with
  | zero => rw [layer_one,layer_one,layer_empty,Nat.add_zero]
  | succ k ih =>
    rw [layer_step,ih,layer_step d (k+1),Nat.choose_succ_succ,Nat.succ_eq_add_one,layer_step d k]
    omega

theorem layer_mirror (d k : ℕ) (hk : k ≤ d+1) :
    layerSum d k + layerSum d (d+1-k)=2^d := by
  induction k with
  | zero =>
    rw [layer_empty,zero_add,Nat.sub_zero]
    exact Nat.sum_range_choose _
  | succ k ih =>
    have t := ih (by omega)
    have v := Nat.choose_symm (show k ≤ d by omega)
    rw [show d+1-k=d-k+1 by omega,layer_step d (d-k),v] at t
    rw [layer_step d k,show d+1-(k+1)=d-k by omega]
    omega

theorem layer_half (m : ℕ) : layerSum (2*m) (m+1)+layerSum (2*m) m=2^(2*m) := by
  have t := layer_mirror (2*m) (m+1) (by omega)
  rwa [show 2*m+1-(m+1)=m by omega] at t

theorem merged (d x y : ℕ) (u : near d y=x) :
    near (d+1) (x+y)=near d x+x := by
  subst x
  rw [stable_recursion,low_at]

theorem layer_near (d k : ℕ) :
    near d (layerSum d (k+1))=layerSum d (k+1+1) := by
  induction d generalizing k with
  | zero => rw [near,layer_zero,layer_zero]
  | succ d ih =>
    cases k with
    | zero => rw [layer_one,near_one,layer_two]
    | succ k =>
      rw [layer_pascal d (k+1),layer_pascal d (k+1+1),
        merged _ _ _ (ih k),ih (k+1)]

theorem near_two (d : ℕ) : near (d+1) 2=2*(d+1) := by
  induction d with
  | zero => simpa using near_full 1
  | succ d ih =>
    have u := high_iff (d+1) 2 1
    rw [near_one] at u
    have k : low (d+1) 2=2 := by unfold low; omega
    rw [stable_recursion,k,ih]
    omega

theorem layer_double (d k : ℕ) :
    near (d+1) (2*layerSum d (k+1))=2*layerSum d (k+1+1) := by
  induction d generalizing k with
  | zero =>
    rw [layer_zero,layer_zero,mul_one]
    simpa using near_full 1
  | succ d ih =>
    cases k with
    | zero =>
      rw [layer_one,layer_two,mul_one,near_two]
    | succ k =>
      rw [layer_pascal d (k+1),layer_pascal d (k+1+1),
        Nat.mul_add,Nat.mul_add,merged _ _ _ (ih k),ih (k+1)]

end Transcript
end

#print axioms Transcript.layer_empty
#print axioms Transcript.layer_step
#print axioms Transcript.layer_one
#print axioms Transcript.layer_two
#print axioms Transcript.layer_zero
#print axioms Transcript.layer_pascal
#print axioms Transcript.layer_mirror
#print axioms Transcript.layer_half
#print axioms Transcript.merged
#print axioms Transcript.layer_near
#print axioms Transcript.near_two
#print axioms Transcript.layer_double
