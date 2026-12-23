import Lean
def bit (x i : Nat) := (x / 2^i) % 2
def take (g x : Nat) :=
 (List.range 4).foldl (fun a i => a + if g ≤ i then bit x i else 0) 0
def words (g : Nat) := (List.range 16).filter (fun x => take g x % 2 = 0)
def projection (g mask : Nat) :=
  ((words g).map fun x => x &&& mask).eraseDups.length
theorem threeReadProjected : ([7,11,13,14].map fun m =>
 [projection 0 m,projection 1 m]) = [[8,8],[8,8],[8,8],[8,4]] := by decide
#print axioms threeReadProjected
