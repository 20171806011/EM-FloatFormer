import Lean
def step (w : List Nat) (a : Nat) (y : Bool) :=
  (List.range 3).map (fun i => (w[i]?.getD 0) * if (decide (i=a)) = y then 3 else 1)
def mx (l : List Nat) := l.foldl max 0
def adaptive : Nat → List Nat → Nat
  | 0,w => mx w
  | n+1,w => mx ((List.range 3).map fun a => adaptive n (step w a true) + adaptive n (step w a false))
def fixed : List Nat → List Nat → Nat
  | [],w => mx w
  | a::tail,w => fixed tail (step w a true) + fixed tail (step w a false)
theorem adaptiveCounts : ([1,2,3,4].map fun n => adaptive n [1,1,1]) = [6,30,126,558] := by decide
theorem fixedFour : ([[0,0,0,0],[0,0,0,1],[0,0,1,1],[0,0,1,2]].map
  fun aa => fixed aa [1,1,1]) = [432,540,504,540] := by decide
#print axioms adaptiveCounts
#print axioms fixedFour
