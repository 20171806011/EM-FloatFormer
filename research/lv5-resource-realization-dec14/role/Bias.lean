import GraphRole

namespace Roles
set_option maxHeartbeats 3000000

def Pairs : Nat → Type
  | 0 => Unit
  | n+1 => (Bool×Bool) × Pairs n

def sumPairs : (n : Nat) → (Pairs n → Int) → Int
  | 0, f => f ()
  | n+1, f =>
      sumPairs n (fun a => f ((false,false),a)) +
      sumPairs n (fun a => f ((false,true),a)) +
      sumPairs n (fun a => f ((true,false),a)) +
      sumPairs n (fun a => f ((true,true),a))

def sgn (b : Bool) : Int := if b then -1 else 1

def quad : (n : Nat) → Pairs n → Bool
  | 0, _ => false
  | n+1, z => (z.1.1 && z.1.2) ^^ quad n z.2

theorem sum_constant (n : Nat) (p : Int) :
    sumPairs n (fun _ => p) = (4:Int)^n * p := by
  induction n with
  | zero => simp [sumPairs]
  | succ n ih =>
    change sumPairs n (fun _ => p) + sumPairs n (fun _ => p) +
      sumPairs n (fun _ => p) + sumPairs n (fun _ => p) = _
    rw [ih, Int.pow_succ]
    grind

theorem sum_neg (n : Nat) (f : Pairs n → Int) :
    sumPairs n (fun z => - f z) = -sumPairs n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumPairs,ih]
    omega

theorem sign_toggle (a : Bool) : sgn (true ^^ a) = -sgn a := by cases a <;> decide

/-- Every omitted uniform bilinear pair divides the clean correlation by two. -/
theorem tail_bias (n : Nat) : sumPairs n (fun p => sgn (quad n p)) = (2:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumPairs,quad,Bool.and_true,Bool.and_false,Bool.false_xor,
      sign_toggle,sum_neg,ih,Int.pow_succ]
    omega

theorem noisy_risk_equation (mass flip trials wrong : Nat) (hn : 2*flip ≤ mass) :
    (trials-wrong)*flip + wrong*(mass-flip) =
    trials*flip+wrong*(mass-2*flip) ∨ trials < wrong := by
  by_cases h : wrong≤trials
  · left
    have h1 : trials-wrong+wrong=trials := by omega
    have h2 : mass-flip=(mass-2*flip)+flip := by omega
    rw [h2,Nat.mul_add,← Nat.add_assoc, Nat.add_right_comm]
    have h3 := congrArg (fun y => y*flip) h1
    simp only [Nat.add_mul] at h3
    grind
  · right; omega

theorem multiplicative_pair_bound (d c r : Nat) (h : 2*r ≥ d) :
    2*(r+c) ≥ d := by omega

/-- Restricted one-pair score, useful for a sharp near-Bayes deficit. -/
theorem single_pair_errors : sumPairs 1 (fun p => if quad 1 p then 1 else 0)=1 := by
  decide

end Roles

