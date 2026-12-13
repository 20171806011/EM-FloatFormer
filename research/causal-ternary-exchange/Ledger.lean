import Bounds
noncomputable section
namespace Tri

-- Coefficients in the unscaled degree-two Bernstein basis.
def oneEnd (i : ℕ) := if i=0 then 0 else 3
def middle (m : ℕ) := [0,6,9,12,12,15,15,18,18,18].getD m 0
def last (m : ℕ) := if m=0 then 0 else 9

def charge (k i : ℕ) := max (middle i) (pb 2 i+k)
def finish (k i : ℕ) := if middle i < pb 2 i+k then pb 2 k else last i

def tally (v : Letter → ℕ) (cost : ℕ → ℕ) := total (fun i => cost (v i))
def forcedPost (v : Letter → ℕ) := tally v (fun i => max (pb 2 i) (top v))

abbrev RowAudit (v : Letter → ℕ) :=
  middle (total v) ≤ tally v oneEnd + 3*top v ∧ last (total v) ≤ 3*oneEnd (top v)

abbrev RootAudit (v : Letter → ℕ) :=
  (42 ≤ tally v middle + 3*top v ∧ 63 ≤ tally v last + 3*middle (top v) ∧
       27 ≤ 3*last (top v)) ∧
  ((30 ≤ tally v middle ∧ 27 ≤ tally v last) ∨
       (30 ≤ tally v (pa 2)+3*top v ∧ 27 ≤ 3*pa 2 (top v))) ∧
  ((33 ≤ tally v (pb 2)+3*top v ∧ 24 ≤ 3*pb 2 (top v)) ∨
       (32 ≤ tally v (pb 2)+3*top v ∧ 27 ≤ 3*pb 2 (top v))) ∧
  (33 ≤ tally v (charge (top v)) ∧ 26 ≤ tally v (finish (top v))) ∧
  (forcedPost v ≤ 21 → 33 ≤ tally v (pb 2)+3*top v ∧ 24 ≤ 3*pb 2 (top v))

set_option maxHeartbeats 2000000

theorem row_check : ∀ x y z : Fin 4, RowAudit (three x.val y.val z.val) := by
  decide +kernel

theorem root_check : ∀ x y : Fin 10, x.val+y.val ≤ 9 →
    RootAudit (three x.val y.val (9-x.val-y.val)) := by
  decide +kernel

theorem row_audit (v : Letter → ℕ) (h : ∀ i, v i ≤ 3) : RowAudit v := by
  have e : v=three (v .a) (v .b) (v .c) := by funext i;cases i <;> rfl
  rw [e]
  exact row_check ⟨_,Nat.lt_succ_of_le (h .a)⟩ ⟨_,Nat.lt_succ_of_le (h .b)⟩
    ⟨_,Nat.lt_succ_of_le (h .c)⟩

theorem root_audit (v : Letter → ℕ) (g : total v=9) : RootAudit v := by
  unfold total at g
  have e : v=three (v .a) (v .b) (9-v .a-v .b) := by
    funext i
    cases i <;> simp only [three]; omega
  rw [e]
  exact root_check ⟨v .a,by omega⟩ ⟨v .b,by omega⟩ (by simp only;omega)

theorem post_test (K : Letter → Event 2) :
    forcedPost (fun i => size (K i)) ≤ post (.fork K) := by
  exact (lift_pair K (fun i => three_lower (by omega) (K i))).2

end Tri
end

#print axioms Tri.row_check
#print axioms Tri.root_check
#print axioms Tri.row_audit
#print axioms Tri.root_audit
#print axioms Tri.post_test
