import Init
namespace EBQ

/-- Legal physical truth on a full line. -/
inductive Site where | z | o | t
  deriving DecidableEq

/-- u is a refusal, not the phase zero. -/
inductive Ans where | z | o | t | u
  deriving DecidableEq

def truth : Site → Ans
  | .z => .z
  | .o => .o
  | .t => .t

def rot : Ans → Ans
  | .z => .o
  | .o => .t
  | .t => .z
  | .u => .u

def conj : Ans → Ans
  | .o => .t
  | .t => .o
  | x => x

structure Line where
  a : Ans
  b : Ans
  c : Ans
  deriving DecidableEq

def out (l : Line) : Site → Ans
  | .z => l.a
  | .o => l.b
  | .t => l.c

def miss (a b : Ans) : Nat := if a = b then 0 else 1
def refused (a : Ans) : Nat := if a = .u then 1 else 0
def charge (t : Bool) (l : Line) : Nat :=
  miss l.a .z + miss l.b (rot l.a) +
  miss l.c (if t then conj l.b else rot l.b) + miss l.a (rot l.c)
def rejects (l : Line) : Nat := refused l.a + refused l.b + refused l.c
def hon : Line := ⟨.z, .o, .t⟩
def wrong : Line := ⟨.o, .t, .z⟩
def noneLine : Line := ⟨.u, .u, .u⟩
def active (l : Line) : Bool := decide (l ≠ hon)

theorem different_rules : rot .o = conj .o ∧ rot (conj .z) ≠ conj (rot .z) := by decide
theorem loop_actions (a : Ans) :
    rot (rot (rot a)) = a ∧ rot (conj (rot a)) = conj a := by
  cases a <;> decide

theorem honest_at (j : Site) : out hon j = truth j := by cases j <;> rfl
theorem wrong_at (j : Site) : out wrong j ≠ truth j := by cases j <;> decide
theorem refuse_at (j : Site) : out noneLine j ≠ truth j := by cases j <;> decide

theorem must_pay (t : Bool) (l : Line) : charge t l = 0 ↔ active l = false := by
  cases l with | mk a b c =>
    cases a <;> cases b <;> cases c <;> cases t <;> decide

theorem one_twisted (l : Line) : charge true l = 1 ↔ l = noneLine := by
  cases l with | mk a b c =>
    cases a <;> cases b <;> cases c <;> decide

theorem ordinary_one : charge false wrong = 1 ∧ charge true wrong = 2 ∧
    rejects wrong = 0 ∧ rejects noneLine = 3 := by decide

end EBQ

#print axioms EBQ.different_rules
#print axioms EBQ.loop_actions
#print axioms EBQ.honest_at
#print axioms EBQ.wrong_at
#print axioms EBQ.refuse_at
#print axioms EBQ.must_pay
#print axioms EBQ.one_twisted
#print axioms EBQ.ordinary_one
