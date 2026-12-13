import Fan
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {S : Book J} {P : Process S X O} {U V : Supply} {s r t T A : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K}

theorem edge_capacity (ok : SoftOn P U T q) (stop : s+r=T) (x : X) :
    2*width (cell P x s)≤treeBill (Fintype.card O) U s r := by
  obtain ⟨v,cover,budget⟩ := fan_bound ok stop x
  have lo : (∑ j∈pending P x s,(2:K))≤∑ j∈pending P x s,v j := by
    apply sum_le_sum
    intro j m
    obtain ⟨y,g,h⟩ := both_signs m true
    obtain ⟨z,b,c⟩ := both_signs m false
    have a := cover.span y g z b j
    norm_num [target,signBit,h,c] at a
    exact a
  have mid := sum_le_sum_of_subset_of_nonneg (f:=v) (subset_univ (pending P x s))
    (fun j _ _ => cover.nonneg j)
  have z := lo.trans (mid.trans budget)
  rw [sum_const,nsmul_eq_mul,pending_size,mul_comm] at z
  exact_mod_cast z

def envelope (A : ℕ) (U : Supply) (s r : ℕ) :=
  min (fractionNeed (U s) (U (s+r)-U s)) (treeBill A U s r/2)

theorem fan_adequate (total : U T≤V T)
    (enough : ∀ s r, s+r=T → envelope (Fintype.card O) U s r+V s≤V T) :
    SoftSafe K U V T O := by
  intro I Y fi de C R live z ok
  obtain ⟨w,m⟩ := live
  obtain ⟨x,_⟩ := R.full _ m
  apply schedule_achieved
  constructor
  · exact (soft_size ok x).trans total
  intro y i le
  have one := soft_width ok y le
  have two := edge_capacity ok (show i+(T-i)=T by omega) y
  have bill := enough i (T-i) (by omega)
  unfold envelope at bill
  rw [show i+(T-i)=T by omega] at bill
  omega

theorem flat_bill (A s r : ℕ) :
    A*treeBill A (flatSupply 1) s r+A=treeBill A (flatSupply 1) s r+A^(r+1) := by
  induction r generalizing s with
  | zero => simp [treeBill]
  | succ r ih =>
    specialize ih (s+1)
    rw [treeBill,flat_slots,pow_succ]
    nlinarith [congrArg (fun x => A*x) ih]

theorem edge_geometric (big : 2≤A) (s r : ℕ) :
    treeBill A (flatSupply 1) s r+2≤2*A^r := by
  induction r generalizing s with
  | zero => simp [treeBill]
  | succ r ih =>
    have h := Nat.mul_le_mul_left A (ih (s+1))
    rw [treeBill,flat_slots,pow_succ]
    nlinarith

theorem uniform_width (big : 2≤Fintype.card O) (ok : SoftOn P (flatSupply 1) T q)
    (stop : s+r=T) (x : X) : width (cell P x s)<(Fintype.card O)^r := by
  have h := edge_capacity ok stop x
  have a := edge_geometric big s r
  omega

#print axioms edge_capacity
#print axioms fan_adequate
#print axioms flat_bill
#print axioms edge_geometric
#print axioms uniform_width
end Reveal
