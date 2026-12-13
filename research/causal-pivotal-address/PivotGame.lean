import PivotLow
namespace Pivotal

inductive Site where
  | pay (question address : Nat)
  | sel (raw : Nat)

structure Game where
  m : Nat
  N : Nat
  H : Nat
  A : Table
  word : Nat → Nat → Nat
  bad : Nat → Bool
  trigger : Nat → Nat → Nat → Nat → Bool

structure Policy where
  tag : Nat → Nat → Nat
  report : Nat → Nat → Rat
  cite : Nat → Nat → Site

def changes (G : Game) (x h i : Nat) : Site → Bool
  | .pay j a => decide (i=j) && decide (G.A x i=a)
  | .sel c => G.bad h && G.trigger x h i c

def price (b : Bool) : Nat := if b then 3 else 1
def chance (b : Bool) : Rat := if b then 3/4 else 1/4
def pair32 (b c : Bool) : Nat := 2*(price b*(4-price c)+(4-price b)*price c)
def baseline (G : Game) (x h i : Nat) := (G.word x h).testBit i

def score (G : Game) (x h i : Nat) (s : Site) :=
  pair32 (baseline G x h i) (xor (baseline G x h i) (changes G x h i s))
def total (G : Game) (P : Policy) :=
  sigma G.H (fun h => sigma G.N (fun x =>
    sigma G.m (fun i => score G x h i (P.cite (P.tag x h) i))))
def rsigma : Nat → (Nat → Rat) → Rat
  | 0,_ => 0
  | n+1,f => rsigma n f + f n
def gap (u v : Rat) := (u-v)*(u-v)
def risk (G : Game) (P : Policy) :=
  rsigma G.H (fun h => rsigma G.N (fun x => rsigma G.m (fun i =>
    gap (P.report (P.tag x h) i) (chance (baseline G x h i)))))

def fits (G : Game) (P : Policy) (M : Nat) := ∀ x h, x<G.N → h<G.H → P.tag x h<M
def feasible (G : Game) (M : Nat) :=
  ∃ P, fits G P M ∧ 128*risk G P ≤ ((G.H*(G.N*G.m):Nat):Rat) ∧
    G.H*(G.N*(19*G.m)) ≤ total G P

theorem audit (G : Game) (x h i : Nat) (s : Site) :
    score G x h i s=12+8*(changes G x h i s).toNat := by
  unfold score
  cases baseline G x h i <;> cases changes G x h i s <;> decide

theorem zero_sum {n : Nat} {f : Nat → Rat}
    (v : ∀ i, i<n → f i=0) : rsigma n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsigma,ih (fun i l => v i (by omega)),v n (by omega),Rat.zero_add]

theorem calibrated {G : Game} {P : Policy}
    (v : ∀ x h i, x<G.N → h<G.H → i<G.m →
      P.report (P.tag x h) i=chance (baseline G x h i)) : risk G P=0 := by
  apply zero_sum
  intro h hH
  apply zero_sum
  intro x xN
  apply zero_sum
  intro i im
  simp only [gap,v x h i xN hH im,Rat.sub_self,Rat.zero_mul]

end Pivotal

#print axioms Pivotal.audit
#print axioms Pivotal.zero_sum
#print axioms Pivotal.calibrated
