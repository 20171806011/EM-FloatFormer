import Std
set_option maxRecDepth 8000
namespace Witness
def table : Array Nat := #[1,2,0,1,0,0,0,1,0,3,0,2,0,0,2,3]
def dot7 (a b:Nat) : Nat :=
  ((List.range 7).filter (fun j => a.testBit j && b.testBit j)).length%2
def disc (x:Nat) : Bool :=
  table[(x/4%2) + 2*(x/16%2) + 4*(x%2) + 8*(x/2%2)]! != 0
def cols : List Nat := [1,2,4,8,16,32,64,85,102,120]
def wt (r:Nat) : Nat := ((List.range 10).filter r.testBit).length
def maskSum (r:Nat) : Nat :=
  cols.zipIdx.foldl (fun a (c,j) => if r.testBit j then a ^^^ c else a) 0
def short : List Nat := ((List.range 1024).filter (fun r => wt r ≤ 3)).map maskSum
theorem saturation : ((List.range 128).filter (fun x => !disc x)).length = 64 := by decide
theorem disc_coeff_20 :
    ((List.range 128).map (fun x=> if (dot7 20 x == 1) ^^ disc x then (-1:Int) else 1)).sum = -32 := by decide
theorem missingPair : 15 ∉ short ∧ 27 ∉ short ∧ (15 ^^^ 20:Nat)=27 := by decide
#print axioms saturation
#print axioms disc_coeff_20
#print axioms missingPair
end Witness
