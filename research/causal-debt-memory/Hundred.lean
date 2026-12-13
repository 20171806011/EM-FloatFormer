import Ranks
namespace Flush
open Finset
open scoped Classical

theorem prediction :
    (List.range 8).map (quota 7 4 2)=[5,7,9,11,15,25,35,35] := by decide

theorem examples : quota 100 50 2 0=53 ∧ quota 100 50 2 1=102 ∧
    quota 100 50 2 2=150 := by decide

set_option maxRecDepth 4000 in
theorem big : Nat.choose 100 50=100891344545564193334812497256 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 50≤100)]
  decide

theorem bits :
    2^5<53 ∧ 53≤2^6 ∧ 2^6<102 ∧ 102≤2^7 ∧ 2^7<150 ∧ 150≤2^8 ∧
    2^96<Nat.choose 100 50 ∧ Nat.choose 100 50≤2^97 := by
  rw [big]
  decide

variable {L : Type} [DecidableEq L] {U Q : Finset L} {M : ℕ}

theorem hundred (size : U.card=100) (q : Q⊆U) :
    (Feasible (U.powersetCard 50) ∅ 48 2 M ↔ 53≤M) ∧
    (Q.card=1 → (Feasible (U.powersetCard 50) Q 48 2 M ↔ 102≤M)) ∧
    (Q.card=2 → (Feasible (U.powersetCard 50) Q 48 2 M ↔ 150≤M)) ∧
    (Feasible (U.powersetCard 50) Q 0 50 M ↔ 100891344545564193334812497256≤M) := by
  have space : 50≤U.card := by omega
  have e := closed_iff (l:=2) (M:=M) q space (by decide : 50-48≤2)
  rw [size,and_iff_right (by decide : 50-48≤2),show 50-48=2 by decide] at e
  refine ⟨center_exact (m:=50) size (by decide),?_,?_,?_⟩
  · intro h; rw [e,h,examples.2.1]
  · intro h; rw [e,h,examples.2.2]
  rw [all_late_any space,size,big,and_iff_right le_rfl]

theorem matched (size : U.card=100) :
    EqualRanks (List.replicate 99 0++[48,2]) (List.replicate 99 0++[0,50]) ∧
    Feasible (U.powersetCard 50) ∅ 48 2 53 ∧
    ¬Feasible (U.powersetCard 50) ∅ 0 50 (2^96) := by
  refine ⟨moved _ 48 2 (by decide),(center_exact (m:=50) size (by decide)).mpr le_rfl,?_⟩
  rw [all_late_any (by omega : 50≤U.card),size,big]
  decide

#print axioms prediction
#print axioms examples
#print axioms big
#print axioms bits
#print axioms hundred
#print axioms matched
end Flush
