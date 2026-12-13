import Price
import Device
namespace Rescan
open Finset
open scoped Classical

theorem six_values : prices 2 4 3 2=[4,6,5] := by decide

theorem low_values : prices 2 4 3 1=[4,6,7] ∧ prices 3 3 3 1=[1,3,5,5] := by
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem large_values : prices 22 9 8 8=
    [9,35,80,120,125,95,55,27]++List.replicate 15 14 := by
  rw [calc_prices]
  decide

theorem comparison (M : ℕ) :
    (Region 2 4 3 3 2 2 M ↔ 6≤M) ∧ (Region 2 4 3 1 4 2 M ↔ 7≤M) ∧
    ¬Region 3 3 3 3 2 2 M ∧ (Region 3 3 3 1 4 2 M ↔ 5≤M) := by
  rw [region_price,region_price,region_price,region_price,
    show limit 3 3 2 2=2 by decide,show limit 3 1 4 2=1 by decide,
    six_values,low_values.1,low_values.2,
    show greatest [4,6,5]=6 by decide,show greatest [4,6,7]=7 by decide,
    show greatest [1,3,5,5]=5 by decide]
  omega

theorem large_threshold (M : ℕ) : Region 22 9 8 8 8 8 M ↔ 125≤M := by
  rw [region_price,show limit 8 8 8 8=8 by decide,large_values,
      show greatest ([9,35,80,120,125,95,55,27]++List.replicate 15 14)=125 by decide]
  omega

theorem reversal : Region 2 4 3 3 2 2 6 ∧ ¬Region 2 4 3 1 4 2 6 ∧
    ¬Region 3 3 3 3 2 2 6 ∧ Region 3 3 3 1 4 2 6 := by
  obtain ⟨a,b,c,d⟩ := comparison 6
  exact ⟨a.mpr le_rfl,fun h => (by omega : ¬7≤6) (b.mp h),c,d.mpr (by decide)⟩

variable {A B : Type} [DecidableEq A] [DecidableEq B] {P : Finset A} {N : Finset B}
  {M : ℕ}

theorem physical_six (p : P.card=2) (n : N.card=4) :
    (∃ a : Device A B M,Works a P N (layer P N 3) 3 3 2 2) ↔ 6≤M := by
  rw [device_region (by omega),p,n]
  exact (comparison M).1

theorem physical_large (p : P.card=22) (n : N.card=9) :
    (∃ a : Device A B M,Works a P N (layer P N 8) 8 8 8 8) ↔ 125≤M := by
  rw [device_region (by omega),p,n,large_threshold]

#print axioms six_values
#print axioms low_values
#print axioms large_values
#print axioms comparison
#print axioms large_threshold
#print axioms reversal
#print axioms physical_six
#print axioms physical_large
end Rescan
