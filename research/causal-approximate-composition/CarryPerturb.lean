import CarryShop

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {p q : Law I} {u : I → ℝ} {a b L : ℝ}

theorem weighted_above (g : Minimal q p u) (full : ∀ i, 0 < q.p i)
    (w : 0 < a) (v : 0 ≤ L) (d : a-b ≤ L)
    (h : ∀ i, a*(1-u i)-b*(1-cdf q i) ≤ L) :
    tail (⟨p,q⟩ : Pair I) a b ≤ L := by
  let A : Pair I := ⟨p,q⟩
  have r : a*(b/a) = b := mul_div_cancel₀ _ w.ne'
  have e : tail A a b = a*profile A (b/a) := by
    rw [← tail_scaled _ w.le,r]
  change tail A a b ≤ L
  rw [e]
  rcases profile_contact g full (b/a) with y|y|⟨i,_,y⟩
  · rw [y,mul_zero]; exact v
  · rw [y,mul_sub,mul_one,r];exact d
  · rw [y,mul_sub a _ ((b/a)*(1-cdf q i)),← mul_assoc a (b/a),r]
    exact h i

/-- All task kernels share the same bill process. Only the distribution
of the uncontrollable mark on the paid atom changes. -/
def shifted (x : ℝ) (l : 0 ≤ x) (r : x < 1/3) : Pair Bool :=
  ⟨toss (2/3+x) (by linarith) (by linarith),toss (1/3+x) (by linarith) (by linarith)⟩

variable {x : ℝ} {l : 0 ≤ x} {r : x < 1/3}

theorem shift_zero :
    shifted 0 le_rfl (by norm_num) = halfMirror := by
  have h : ∀ i, (shifted 0 le_rfl (by norm_num)).left.p i = halfMirror.left.p i := by
    intro i; cases i <;> norm_num [shifted,toss,halfMirror,mirror]
  have k : ∀ i, (shifted 0 le_rfl (by norm_num)).right.p i = halfMirror.right.p i := by
    intro i; cases i <;> norm_num [shifted,toss,halfMirror,mirror]
  exact congrArg₂ Pair.mk (law_ext h) (law_ext k)

theorem shift_positive (l : 0 ≤ x) (r : x < 1/3) (i : Bool) :
    0 < (shifted x l r).left.p i ∧ 0 < (shifted x l r).right.p i := by
  cases i <;> simp only [shifted,toss_true,toss_false] <;> constructor <;> linarith

theorem shift_shared (l : 0 ≤ x) (r : x < 1/3) : Shared (shifted x l r) :=
  fun i _ => (shift_positive l r i).2

theorem shift_tv (l : 0 ≤ x) (r : x < 1/3) : tv (shifted x l r) = 1/3 := by
  simp only [tv,tail,Fintype.sum_bool,shifted,toss_true,toss_false,one_mul,pp]
  rw [max_eq_left (by linarith),max_eq_right (by linarith)]
  ring

theorem shift_bills (l : 0 ≤ x) (r : x < 1/3) :
    let C := shifted x l r
    paidMass C true = 2/3 ∧ paidMass C false = 1/3 ∧
    baseAtom C true = 1/3+x ∧ baseAtom C false = 1/3-x ∧
    (∀ z, freeAtom C false z = if z then 1/3 else 0) ∧
    (∀ z, freeAtom C true z = if z then 0 else 1/3) := by
  intro C
  have a := shift_tv l r
  simp only [C,paidMass,a]
  simp only [freeAtom,baseAtom,shifted,toss_true,toss_false,
    Bool.forall_bool,Bool.false_eq_true,ite_false,ite_true]
  simp only [min_eq_left (show 1-(2/3+x) ≤ 1-(1/3+x) by linarith),
    min_eq_right (show 1/3+x ≤ 2/3+x by linarith)]
  repeat' constructor
  all_goals linarith

omit [LinearOrder I] in
theorem shift_fixed (A : Pair I) (l : 0 ≤ x) (r : x < 1/3) :
    fixed A (shifted x l r) = tail A (2/3+x) (1/3+x) + tail A (1/3-x) (2/3-x) := by
  rw [fixed_swap]
  simp only [fixed,Fintype.sum_bool,shifted,toss_true,toss_false]
  rw [show 1-(2/3+x)=1/3-x by ring,show 1-(1/3+x)=2/3-x by ring]

theorem shift_forces (l : 0 ≤ x) (r : x < 1/3)
    (k : premium (⟨p,q⟩ : Pair I) (shifted x l r) ≤ L) (i : I) :
    (1/3+x)*cdf q i-(2/3+x)*cdf p i ≤ L := by
  let A : Pair I := ⟨p,q⟩
  have h := reward_le A (2/3+x) (1/3+x) (high i) (high_range i)
  change (2/3+x)*value p (high i)-(1/3+x)*value q (high i) ≤ tail A _ _ at h
  rw [high_value,high_value] at h
  change premium A _ ≤ L at k
  rw [premium,shift_fixed,shift_tv] at k
  have v := (pp_nonneg _).trans (tail_floor A (1/3-x) (2/3-x))
  linarith only [h,k,v]

end Carry

#print axioms Carry.weighted_above
#print axioms Carry.shift_zero
#print axioms Carry.shift_positive
#print axioms Carry.shift_shared
#print axioms Carry.shift_tv
#print axioms Carry.shift_bills
#print axioms Carry.shift_fixed
#print axioms Carry.shift_forces
