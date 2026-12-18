import Lean

def bit (x i : Nat) : Nat := (x / 2^i) % 2

def χ (x q : Nat) : Int :=
  if (bit x 0 * bit q 0 + bit x 1 * bit q 1 + bit x 2 * bit q 2) % 2 = 0 then 1 else -1

def coldOne (x j : Nat) : Nat :=
  (bit x 0 * bit x 1 + j * bit x 2) % 2

def corr (q j : Nat) : Int :=
  (List.range 8).foldl (fun acc x =>
    acc + χ x q * (if coldOne x j = 0 then 1 else -1)) 0

theorem oneWitness : (List.range 7).map (fun i =>
  (corr (i+1) (bit (i+1) 2)).natAbs) = [4,4,4,4,4,4,4] := by decide

theorem oneReadGrid (n : Nat) (even : n % 2 = 0) (bound : 7*n*n ≤ 128) : n ≤ 4 := by
  by_cases h : n ≤ 4
  · exact h
  · exfalso
    have lower : 6 ≤ n := by omega
    have p : 7*6*6 ≤ 7*n*n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 7 lower) lower
    omega

def coldTwo (x : Nat) : Nat := bit x 2 + 2 * (bit x 0 * bit x 1)

def bayesNum (q : Nat) : Nat :=
  (List.range 4).foldl (fun acc a => acc +
    ((List.range 8).foldl (fun s x => s + if coldTwo x = a then χ x q else 0) (0:Int)).natAbs) 0

theorem twoWitness : (List.range 7).map (fun i => bayesNum (i+1)) =
  [4,4,4,8,4,4,4] := by decide

theorem twoReadGrid (n : Nat) (even : n % 2 = 0) (bound : 7*n*n ≤ 192) : n ≤ 4 := by
  by_cases h : n ≤ 4
  · exact h
  · exfalso
    have lower : 6 ≤ n := by omega
    have p : 7*6*6 ≤ 7*n*n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 7 lower) lower
    omega

#print axioms oneWitness
#print axioms oneReadGrid
#print axioms twoWitness
#print axioms twoReadGrid
