import GraphOrderWitness

/-! These two five-row, six-age instances have the same degree at each row.
The first six oracle budgets are evaluated by the kernel (no native code). -/
namespace M8GraphOrder
open M8GraphEnvelope

def house : EdgePanel 5 6 where
  first := fun i => (#[0,0,0,1,2,3] : Array (Fin 5))[i.val]'(by simp)
  second := fun i => (#[1,2,4,3,4,4] : Array (Fin 5))[i.val]'(by simp)
  distinct := by decide

def bipartite : EdgePanel 5 6 where
  first := fun i => (#[0,0,0,1,2,3] : Array (Fin 5))[i.val]'(by simp)
  second := fun i => (#[1,2,3,4,4,4] : Array (Fin 5))[i.val]'(by simp)
  distinct := by decide

theorem same_degrees :
    (List.finRange 5).map (fun i => (neighbors house [] i).length) = [3,2,2,2,3] ∧
    (List.finRange 5).map (fun i => (neighbors bipartite [] i).length) = [3,2,2,2,3] := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem graph_budgets :
    (List.range 6).map (orderSearch house []) = [false,false,false,false,true,true] ∧
    (List.range 6).map (orderSearch bipartite []) = [false,false,false,false,false,true] := by
  decide

#print axioms same_degrees
#print axioms graph_budgets
end M8GraphOrder
