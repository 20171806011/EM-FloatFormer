import Lean

def bit (x i : Nat) := (x / 2^i) % 2
def wt (i : Nat) : Nat := if i < 2 then 2 else if i = 2 then 4 else 3
def cost (i : Nat) : Nat := if i < 2 then 1 else if i = 2 then 4 else 2

def costOf (m : Nat) :=
  (List.range 5).foldl (fun a i => a + bit m i * cost i) 0

def score32 (m : Nat) :=
  (List.range 32).foldl (fun total x => total +
    ((List.range 5).foldl (fun (s : Int) i =>
      let v : Int := ↑(bit m i * wt i)
      s + if bit x i = 1 then v else -v) 0).natAbs) 0

def fixed32 :=
  (List.range 32).foldl (fun v m => if costOf m ≤ 6 then max v (score32 m) else v) 0

def adaptiveScaled : Nat → Nat → Int → Nat → Nat
  | 0, _, s, _ => s.natAbs
  | t+1, m, s, b =>
      (List.range 5).foldl (fun best i =>
        if bit m i = 1 ∧ cost i ≤ b then
          let v : Int := ↑(wt i)
          let next := m - 2^i
          max best (adaptiveScaled t next (s+v) (b-cost i) +
                    adaptiveScaled t next (s-v) (b-cost i))
        else best) (2^(t+1) * s.natAbs)

theorem fixedBest : fixed32 = 128 := by decide
theorem adaptiveBest : adaptiveScaled 5 31 0 6 = 144 := by decide

#print axioms fixedBest
#print axioms adaptiveBest
