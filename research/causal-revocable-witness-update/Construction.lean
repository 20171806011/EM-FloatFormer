import Audit
namespace Revise
open Finset

/-- Order 0..15; row i is occupied on the rail numbered by bit i. -/
def encode4 (a : Row) : Row :=
  ([0,6,4,12,2,10,8,14,1,7,5,13,3,11,9,15] : List Row).getD a.val 0

def route (c : Row) : Fin 4 × Bool :=
  ([(0,false),(0,false),(1,false),(1,false),(2,false),(2,false),(3,false),(3,true),
    (3,false),(3,true),(2,true),(2,true),(1,true),(1,true),(0,true),(0,true)] :
    List (Fin 4 × Bool)).getD c.val (0,false)

def move (c : Row) (i : Fin 4) : Row :=
  let L : List Row := match i.val with
  | 0 => [0,1,0,1,0,1,14,15,0,1,14,15,14,15,14,15]
  | 1 => [2,3,2,3,12,13,2,3,12,13,2,3,12,13,12,13]
  | 2 => [4,5,10,11,4,5,4,5,10,11,10,11,4,5,10,11]
  | _ => [8,9,6,7,6,7,6,7,8,9,8,9,8,9,6,7]
  L.getD c.val 0

theorem permutation : Function.Injective encode4 := by
  show ∀ ⦃a b⦄, encode4 a=encode4 b → a=b
  decide +kernel

theorem admitted : ∀ a, (route (encode4 a)).2=lane a (route (encode4 a)).1 := by
  decide +kernel

theorem one_move : ∀ a i, d4 (encode4 a) (move (encode4 a) i)≤1 ∧
    route (move (encode4 a) i)=(i,lane a i) := by decide +kernel

def bank (A : Raw) : Five :=
  let x := recover A
  (x.1,encode4 x.2)

theorem bank_actual (x : Five) : bank (record x)=(x.1,encode4 x.2) := by
  simp [bank,actual_archive]

def start6 (A : Raw) : Six := (bank A,false)

def read6 (s : Six) : Report :=
  if s.2 then ((s.1.1,false),none) else ((s.1.1,true),some (route s.1.2))

def update6 (s : Six) (j : Group) : Six :=
  if s.2 then s else
    match j with
    | none => (s.1,true)
    | some i => ((s.1.1,move s.1.2 i),false)

theorem initial6 : before start6 read6 := by
  intro x
  simp [initial,start6,read6,bank_actual,record,admitted]

theorem one_six : revised d6 1 start6 update6 read6 := by
  intro x j
  cases j with
  | none => simp [start6,bank_actual,update6,read6,accepts,target,surviving,answers,
      d6,d5,d4,cost]
  | some i =>
    obtain ⟨pay,hit⟩ := one_move x.2 i
    simp [start6,bank_actual,update6,read6,accepts,target,surviving,answers,
      d6,d5,cost,pay,hit]

def fallback (c : Row) : Row := if d4 c 0≤2 then 0 else 15
def avoidEnds (z : Row) : Row := if z=0 then 1 else if z=15 then 14 else z

def update5 (s : Five) (j : Group) : Five :=
  (s.1,match j with
      | none => fallback s.2
      | some i => avoidEnds (move s.2 i))

def read5 (s : Five) : Report :=
  if s.2=0 ∨ s.2=15 then ((s.1,false),none) else ((s.1,true),some (route s.2))

def old5 (s : Five) : Report := ((s.1,true),some (route s.2))

theorem initial5 : before bank old5 := by
  intro x
  simp [initial,old5,bank_actual,record,admitted]

set_option maxHeartbeats 1000000 in
theorem table5 : ∀ (x : Five) (j : Group), let s := (x.1,encode4 x.2)
    d5 s (update5 s j)≤2 ∧ read5 (update5 s j)=target x j := by decide +kernel

theorem two_five : revised d5 2 bank update5 read5 := by
  intro x j
  simp only [bank_actual,accepts]
  exact table5 x j

/- Even when post-processing the flag matters, the pre-update stable bit and
pointer remain valid under the same readout, before attaching the flag. -/
set_option maxHeartbeats 1000000 in
theorem old_address : ∀ x, let z := read5 (x.1,encode4 x.2)
    record x z.2=some z.1.1 := by decide +kernel

#print axioms permutation
#print axioms admitted
#print axioms one_move
#print axioms bank_actual
#print axioms initial6
#print axioms one_six
#print axioms initial5
#print axioms table5
#print axioms two_five
#print axioms old_address
end Revise
