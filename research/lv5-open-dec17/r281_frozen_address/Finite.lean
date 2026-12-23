import Lean

def bit (x i : Nat) : Nat := (x / 2^i) % 2

def cold (x i : Nat) : Nat :=
  if i = 0 || bit x 0 = 0 then bit x i else bit x (3-i)

def counts (t i j : Nat) : Nat :=
  (List.range 4).foldl (fun sum a =>
    let bucket := (List.range 8).filter (fun x => 2*cold x i + cold x j = a)
    let lo := (bucket.filter (fun x => bit x t = 0)).length
    let hi := (bucket.filter (fun x => bit x t = 1)).length
    sum + max lo hi) 0

theorem pairScores : [counts 1 0 1,counts 1 0 2,counts 1 1 2,
                      counts 2 0 1,counts 2 0 2,counts 2 1 2] =
                     [6,6,6,6,6,6] := by decide

def routed (x t : Nat) : Nat := cold x (if cold x 0 = 0 then t else 3-t)

theorem adaptiveScores : ([1,2].map fun t =>
  ((List.range 8).filter fun x => routed x t = bit x t).length) = [8,8] := by decide

#print axioms pairScores
#print axioms adaptiveScores
