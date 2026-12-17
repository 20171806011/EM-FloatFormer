import Std
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace ElevenSlots

def wt (n : Nat) : Nat :=
  n%2+n/2%2+n/4%2+n/8%2+n/16%2+n/32%2+n/64%2+n/128%2+n/256%2+n/512%2+n/1024%2

def columns : List Nat := [1,2,4,8,16,32,64,96,63,95,127]
def sumColumns (mask : Nat) : Nat :=
  (List.zipIdx columns).foldl (fun acc p=> if mask.testBit p.2 then acc ^^^ p.1 else acc) 0

def shortMask (query : Nat) : Nat :=
  let s:=query%32
  let p:=query/32
  if wt s≤2 then s+(if p=3 then 128 else 32*p)
  else if 0<p then (31 ^^^ s)+(2^(7+p))
  else if wt s=3 then s else (31 ^^^ s)+32+256

theorem allQueriesThreeReads :
    ∀ q : Fin 128, shortMask q.val<2048 ∧ wt (shortMask q.val)≤3 ∧
      sumColumns (shortMask q.val)=q.val := by decide

/-- A pair of identical coordinates in every codeword causes exactly
    one mismatch to 0,1 no matter the shared coordinate value. -/
theorem identicalColumnsCostOne (b : Bool) :
    (if b then (1:Nat) else 0)+(if b then 0 else 1)=1 := by cases b <;> decide

def simplexKernelDist (u : Nat) : Nat :=
  ((List.range 8).filter (fun c=>wt (c &&& u)%2=0)).length

theorem allEightTypesWorst :
    ∀ u : Fin 8, simplexKernelDist u.val=(if u.val=0 then 8 else 4) := by decide

theorem sixCubeRadiusOneInsufficient : (8:Nat)*(1+6)<2^6 := by decide
theorem elevenBitDegreeTwoInsufficient : (1+11+(11*10)/2:Nat)<2^7 := by decide

#print axioms allQueriesThreeReads
#print axioms identicalColumnsCostOne
#print axioms allEightTypesWorst
#print axioms sixCubeRadiusOneInsufficient
#print axioms elevenBitDegreeTwoInsufficient

end ElevenSlots
