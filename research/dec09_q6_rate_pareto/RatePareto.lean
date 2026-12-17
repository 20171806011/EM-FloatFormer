import Std
namespace RatePareto

def states : List (Fin 6) := List.finRange 6
def high (i : Fin 6) : Bool := 3 ≤ i.val
def delay (i : Fin 6) : Nat := [0,1,6,1,3,4][i.val]!
def good (r : Nat) (i : Fin 6) (y : Nat) : Bool :=
  decide (y ≤ delay i+r ∧ delay i ≤ y+r)
def tag (c k : Nat) (i : Fin 6) := k / c^i.val % c
def cell (c k j : Nat) : List (Fin 6) := states.filter (fun i => tag c k i == j)
def ampErr (xs : List (Fin 6)) : Nat :=
  min (xs.filter high).length (xs.filter (fun i => !high i)).length
def timeHits (r : Nat) (xs : List (Fin 6)) (y : Nat) :=
  (xs.filter (fun i => good r i y)).length
def timeErr (r : Nat) (xs : List (Fin 6)) : Nat :=
  xs.length - ((List.range 7).map (timeHits r xs)).foldl max 0
def risk (c k r : Nat) : Nat × Nat :=
  let cells := (List.range c).map (cell c k)
  ((cells.map ampErr).sum,(cells.map (timeErr r)).sum)

theorem one_label_baseline : risk 1 0 1 = (3,3) := by decide

/-- Finite packing for the timing query independent of the amplitude decoder. -/
theorem separated_time_tri : ∀ y : Fin 7,
    (!(good 1 0 y.val && good 1 4 y.val) &&
     (!(good 1 0 y.val && good 1 2 y.val) &&
      !(good 1 4 y.val && good 1 2 y.val))) = true := by decide

/-- Shared zero failure needs four different messages among L0,L6,H1,H4. -/
def compatible (i j : Fin 6) : Bool :=
  (high i == high j) &&
    (List.range 7).any (fun y => good 1 i y && good 1 j y)

theorem shared_zero_conflict :
    ([((0 : Fin 6),2), (0,3), (0,5), (2,3), (2,5), (3,5)].all
      (fun p => !(compatible p.1 p.2))) = true := by decide

theorem within_class_time_hits_bound : ∀ y : Fin 7,
    timeHits 1 [0,1,2] y.val ≤ 2 ∧ timeHits 1 [3,4,5] y.val ≤ 2 := by decide

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem two_label_pareto_lower :
    ((List.range (2^6)).all (fun k =>
      let q := risk 2 k 1
      decide (1 ≤ q.2 ∧ 2 ≤ q.1+q.2))) = true := by decide

theorem three_label_pareto_lower :
    ((List.range (3^6)).all (fun k =>
      let q := risk 3 k 1
      decide (1 ≤ q.1+q.2))) = true := by decide

theorem both_two_label_vertices :
    risk 2 56 1 = (0,2) ∧ risk 2 48 1 = (1,1) := by decide

theorem both_three_label_vertices :
    risk 3 711 1 = (0,1) ∧ risk 3 657 1 = (1,0) := by decide

theorem four_label_perfect : risk 4 3984 1 = (0,0) := by decide

/-- Fixed decoder witness for a stochastic route of H@1 between its two cells. -/
def route (c : Nat) (fixAmp : Bool) (i : Fin 6) : Nat :=
  if i.val = 3 then (if fixAmp then c-1 else 0)
  else if i.val ≥ 4 then c-1
  else if i.val = 2 then (if c=2 then 0 else 1)
  else 0
def headHigh (c label : Nat) : Bool := c=label+1
def headTime (c label : Nat) : Nat :=
  if c=label+1 then 3 else if label = 1 then 6 else 1

def fixedFailureCounts (c : Nat) (fixAmp : Bool) : Nat × Nat :=
  ((states.filter (fun i => headHigh c (route c fixAmp i) != high i)).length,
   (states.filter (fun i => !good 1 i (headTime c (route c fixAmp i)))).length)

theorem fixed_head_routing :
    fixedFailureCounts 2 true = (0,2) ∧ fixedFailureCounts 2 false = (1,1) ∧
    fixedFailureCounts 3 true = (0,1) ∧ fixedFailureCounts 3 false = (1,0) := by decide

#print axioms one_label_baseline
#print axioms separated_time_tri
#print axioms shared_zero_conflict
#print axioms within_class_time_hits_bound
#print axioms two_label_pareto_lower
#print axioms three_label_pareto_lower
#print axioms both_two_label_vertices
#print axioms both_three_label_vertices
#print axioms four_label_perfect
#print axioms fixed_head_routing
end RatePareto
