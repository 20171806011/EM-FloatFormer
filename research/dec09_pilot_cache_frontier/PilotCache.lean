import Std
namespace PilotCache

def pts := List.range 6
def classes := [[0],[2,4],[1],[3,5]]
def ok (x y z : Nat) : Bool := decide ((x+y+7-z)%6 ≤ 2)
def covers (x : Nat) (cls : List Nat) (z : Nat) := cls.all (fun y => ok x y z)
def points (mask : Nat) := pts.filter (fun z => mask.testBit z)
def masks := List.range 64

/-- The two observationally identical pairs each force one absolute center. -/
theorem forced_centers :
    pts.all (fun x => pts.all (fun z =>
      (covers x [2,4] z == (z==(x+3)%6)) &&
      (covers x [3,5] z == (z==(x+4)%6)))) = true := by decide

/-- The ordinary blind 3-label coding uses one common representative center. -/
theorem blind_menu :
    pts.all (fun x =>
      covers x [0] (x%6) && covers x [1] (x%6) &&
      covers x [2,4] ((x+3)%6) && covers x [3,5] ((x+4)%6)) = true := by decide

/-- Two receive centers cannot serve all identifiable classes at one old phase. -/
theorem need_three_for_one :
    pts.all (fun x => masks.all (fun mask =>
      !(decide ((points mask).length<3)) ||
      !(classes.all (fun ys => (points mask).any (fun z => covers x ys z))))) = true := by decide

/-- If the decoder retains only a colliding old label, its common answer menu
must have at least 4 distinct centers, even if the sensor knows one disambiguating bit. -/
theorem need_four_for_two :
    pts.all (fun x => pts.all (fun x' => masks.all (fun mask =>
      x==x' || !(decide ((points mask).length<4)) ||
      !([x,x'].all (fun t => classes.all (fun ys =>
        (points mask).any (fun z => covers t ys z))))))) = true := by decide

def sideCenter (b classKey : Nat) : Nat :=
  if classKey==1 then b+3 else if classKey==3 then b+4 else 1

/-- c=floor(x/2), b=x%2; sensor sees b only. Output uses a shared menu
of relative centers 1,3,4,5. -/
theorem hidden_bit_construction :
    pts.all (fun x => (List.range 4).all (fun k =>
      [1,3,4,5].contains (sideCenter (x%2) k) &&
      covers x (classes[k]!) ((2*(x/2)+sideCenter (x%2) k)%6))) = true := by decide

theorem three_old_two_contexts :
    pts.all (fun x => decide (x/2<3) && decide (x%2<2) &&
      ((2*(x/2)+x%2)==x)) = true := by decide

#print axioms forced_centers
#print axioms blind_menu
#print axioms need_three_for_one
#print axioms need_four_for_two
#print axioms hidden_bit_construction
#print axioms three_old_two_contexts
end PilotCache
