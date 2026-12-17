import Std
namespace BridgeSharp

def smallMask3 (route : Nat) : Nat :=
  if route = 0 then 25 else if route ≤ 3 then 11 else
  if route = 4 then 19 else if route = 8 then 21 else 7

def smallMask2 (route : Nat) : Nat :=
  if route = 0 then 5 else if route = 1 then 5 else
  if route = 2 then 3 else 3

def wt3 (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) + (if x.testBit 2 then 1 else 0)

def conflict (n route diff : Nat) : Bool :=
  (List.range (2*(n-1))).any fun j =>
    let leaf := 1 + j % (n-1)
    let xt := if j < n-1 then 0 else leaf
    let yt := if j < n-1 then leaf else 0
    let observed := if route.testBit j then diff >>> n else diff &&& (2^n-1)
    (xor (diff.testBit xt) (diff.testBit (n+yt))) && decide (wt3 observed ≤ 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem small3 : ∀ route : Fin 16, ∀ diff : Fin 64,
    diff.val ≠ 0 → diff.val &&& smallMask3 route.val = diff.val →
      conflict 3 route.val diff.val = true := by decide

set_option maxRecDepth 8192 in
theorem small2 : ∀ route : Fin 4, ∀ diff : Fin 16,
    diff.val ≠ 0 → diff.val &&& smallMask2 route.val = diff.val →
      conflict 2 route.val diff.val = true := by decide

theorem maskWeight3 : ∀ route : Fin 16,
    wt3 (smallMask3 route.val &&& 7) + wt3 (smallMask3 route.val >>> 3) = 3 := by decide

theorem maskWeight2 : ∀ route : Fin 4,
    wt3 (smallMask2 route.val &&& 3) + wt3 (smallMask2 route.val >>> 2) = 2 := by decide

theorem splitMismatchBudget (distance e s : Nat)
    (h : distance ≤ e + 2*s) :
    ∃ erased l r : Nat,
      erased ≤ e ∧ l ≤ s ∧ r ≤ s ∧ distance = erased + l + r := by
  have h' : distance - min e distance ≤ 2*s := by omega
  refine ⟨min e distance, min s (distance - min e distance),
    distance - min e distance - min s (distance - min e distance), ?_, ?_, ?_, ?_⟩ <;> omega

theorem commonPossibleDistance (distance erased l r e s : Nat)
    (h : distance ≤ erased + l + r) (he : erased ≤ e) (hl : l ≤ s) (hr : r ≤ s) :
    distance ≤ e+2*s := by omega

#print axioms small3
#print axioms small2
#print axioms maskWeight3
#print axioms maskWeight2
#print axioms splitMismatchBudget
#print axioms commonPossibleDistance
end BridgeSharp
