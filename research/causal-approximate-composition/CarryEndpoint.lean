import CarryCell

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ}

def rebate (i : Fin n) :=
  (if i.val = 0 then off n/2 else 0) + (if i.val+1 = n then off n/2 else 0)

def margin (n : ℕ) := 3*off n/2

theorem positions (h : 2 ≤ n) (i : Fin n) :
    margin n ≤ moved i ∧ moved i ≤ 1-margin n := by
  have u := off_pos n
  have d := off_id n
  rw [margin,midpoint,center]
  by_cases a : i.val = 0
  · have w : i.val+1 < n := by omega
    have b : 2 ≤ (n:ℝ) := by exact_mod_cast h
    rw [ite_eq_left w]
    simp only [a,Nat.cast_zero,lt_self_iff_false,ite_false]
    constructor <;> linarith [mul_le_mul_of_nonneg_right b u.le]
  have a' : 0 < i.val := by omega
  have e : 1 ≤ (i.val:ℝ) := by exact_mod_cast a'
  by_cases w : i.val+1 < n
  · have f : (i.val:ℝ)+2 ≤ n := by exact_mod_cast (show i.val+2 ≤ n by omega)
    simp only [ite_eq_left w,ite_eq_left a']
    constructor <;> linarith [mul_le_mul_of_nonneg_right e u.le,mul_le_mul_of_nonneg_right f u.le]
  · have f : (i.val:ℝ)+1 = n := by exact_mod_cast (show i.val+1 = n by omega)
    simp only [ite_eq_right w,ite_eq_left a']
    constructor <;> linarith [mul_le_mul_of_nonneg_right e u.le,congrArg (· *off n) f]

theorem movement (h : 2 ≤ n) (i : Fin n) : |moved i-center i| = rebate i := by
  rw [midpoint,rebate]
  have u := off_pos n
  split_ifs <;> first | omega | (ring_nf; norm_num [abs_of_pos u,abs_mul])

theorem inside_move (h : 2 ≤ n) (i : Fin n) :
    value (priorFiber n i) (fun x => |moved i-(rowBelief n).t x|) = off n - rebate i := by
  rw [priorFiber,fan_pair,neighbor_up,neighbor_down,midpoint,rebate]
  have u := off_pos n
  split_ifs <;> first | omega | (ring_nf; simp [abs_of_pos u,abs_mul]; ring)

def auditCell (z : Cell n × Bool) :=
  if z.1.1.val = 0 then (if z.2 then (1:ℝ) else 0)
  else if z.1.1.val+1 = n then (if z.2 then 0 else 1)
  else margin n

theorem audit_range (h : 2 ≤ n) (z : Cell n × Bool) :
    0 ≤ auditCell z ∧ auditCell z ≤ 1 := by
  have u := positions h z.1.1
  have w : 0 ≤ margin n := by unfold margin; have := off_pos n; positivity
  unfold auditCell
  split_ifs <;> constructor <;> linarith

theorem audit_new (h : 2 ≤ n) (m : Fin n) (x : Cell n) :
    margin n ≤ observe (moved m) auditCell x := by
  have u := positions h m
  simp only [observe,auditCell,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> linarith

theorem audit_old (h : 2 ≤ n) (x : Cell n) :
    observe ((rowBelief n).t x) auditCell x = margin n - rebate x.1 := by
  have w := off_id n
  simp only [observe,auditCell,ite_true,Bool.false_eq_true,ite_false,margin,rebate,rowBelief,center]
  split_ifs
  · omega
  · rename_i e _
    simp [e]
    ring
  · rename_i _ e
    have v : (x.1.val:ℝ)+1 = n := by exact_mod_cast e
    linarith [congrArg (· *off n) v]
  · ring

theorem rebate_sum (h : 2 ≤ n) : ∑ i : Fin n, rebate i = off n := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have z (i : Fin n) : i.val = 0 ↔ i = a := ⟨fun v => Fin.ext v,fun v => v.symm ▸ rfl⟩
  have y (i : Fin n) : i.val + 1 = n ↔ i = b := by
    rw [Fin.ext_iff]
    change i.val+1 = n ↔ i.val = n-1
    omega
  simp only [rebate,z,y,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

theorem average_rebate [NeZero n] (h : 2 ≤ n) :
    value (uniform n) rebate = off n / n := by
  simp only [value,uniform,← mul_sum,rebate_sum h]
  ring

end Carry

#print axioms Carry.positions
#print axioms Carry.movement
#print axioms Carry.inside_move
#print axioms Carry.audit_range
#print axioms Carry.audit_new
#print axioms Carry.audit_old
#print axioms Carry.rebate_sum
#print axioms Carry.average_rebate
