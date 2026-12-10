import Std

namespace TwoEditBudget

/-- Resource allocation for two output subspaces of ranks a,b and overlap c.
s shared rows, x/y private rows resident before the edit. -/
def Allocation (a b c p r : Int) : Prop :=
  ∃ s x y : Int, 0 ≤ s ∧ s ≤ c ∧ 0 ≤ x ∧ x ≤ a-c ∧
    0 ≤ y ∧ y ≤ b-c ∧ s+x+y ≤ p ∧ a ≤ s+x+r ∧ b ≤ s+y+r

theorem allocation_iff (a b c p r : Int) (hc : 0 ≤ c) (hca : c ≤ a)
    (hcb : c ≤ b) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    Allocation a b c p r ↔ a ≤ p+r ∧ b ≤ p+r ∧ a+b-c ≤ p+2*r := by
  constructor
  · rintro ⟨s,x,y,_,_,_,_,_,_,_,_,_⟩
    omega
  · rintro ⟨ha,hb,hab⟩
    by_cases hpc : p ≤ c
    · exact ⟨p,0,0,hp,hpc,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · refine ⟨c, max 0 (a-c-r), max 0 (b-c-r), hc, by omega,
          ?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem separate_tests_not_enough :
    (4:Int) ≤ 3+1 ∧ (4:Int) ≤ 3+1 ∧ ¬ Allocation 4 4 1 3 1 := by
  rw [allocation_iff 4 4 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

theorem two_reads_suffice :
    Allocation 4 4 1 3 2 := by
  rw [allocation_iff 4 4 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

#print axioms allocation_iff
#print axioms separate_tests_not_enough
#print axioms two_reads_suffice

end TwoEditBudget
