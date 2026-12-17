import Residual

namespace Transition
set_option maxHeartbeats 2000000

def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def sumWord : (n : Nat) → (Word n → Int) → Int
  | 0, f => f ()
  | n+1, f => sumWord n (fun x => f (false,x)) + sumWord n (fun x => f (true,x))

def phase : (n : Nat) → Word n → Word n → Bool
  | 0, _, _ => false
  | n+1, x, y => (x.1 && y.1) ^^ phase n x.2 y.2

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem sumWord_add (n : Nat) (f g : Word n → Int) :
    sumWord n (fun y => f y + g y) = sumWord n f + sumWord n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumWord,ih]
    omega

theorem sumWord_mul (n : Nat) (c : Int) (f : Word n → Int) :
    sumWord n (fun y => c*f y) = c*sumWord n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWord,ih,Int.mul_add]

theorem sumWord_neg (n : Nat) (f : Word n → Int) :
    sumWord n (fun y => -f y) = -sumWord n f := by
  have h := sumWord_mul n (-1) f
  simp at h; exact h

theorem sumWord_sub (n : Nat) (f g : Word n → Int) :
    sumWord n (fun y => f y - g y) = sumWord n f - sumWord n g := by
  simp only [Int.sub_eq_add_neg,sumWord_add,sumWord_neg]

def walsh (n : Nat) (f : Word n → Int) (x : Word n) : Int :=
  sumWord n (fun y => f y * sign (phase n x y))

theorem walsh_zero (n : Nat) (f : Word (n+1) → Int) (x : Word n) :
    walsh (n+1) f (false,x) =
      walsh n (fun y => f (false,y) + f (true,y)) x := by
  unfold walsh
  simp only [sumWord,phase,Bool.false_and,Bool.false_xor,Int.add_mul,sumWord_add]

theorem walsh_one (n : Nat) (f : Word (n+1) → Int) (x : Word n) :
    walsh (n+1) f (true,x) =
      walsh n (fun y => f (false,y) - f (true,y)) x := by
  have hs (z : Bool) : sign (true ^^ z) = -sign z := by cases z <;> decide
  unfold walsh
  simp only [sumWord,phase,Bool.and_false,Bool.and_true,Bool.false_xor,hs,
    Int.sub_mul,sumWord_sub,Int.mul_neg,sumWord_neg]
  omega

theorem pair_square (a b : Int) : (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by
  grind

/-- Exact, arbitrary-length unnormalized Hadamard energy identity. -/
theorem parseval (n : Nat) (f : Word n → Int) :
    sumWord n (fun x => (walsh n f x)^2) = (2:Int)^n * sumWord n (fun y => f y ^ 2) := by
  induction n with
  | zero => simp [sumWord,walsh,sign,phase]
  | succ n ih =>
    simp only [sumWord,walsh_zero,walsh_one]
    rw [ih (fun y => f (false,y)+f (true,y)),ih (fun y => f (false,y)-f (true,y)),
      ← Int.mul_add,← sumWord_add]
    have h1 := funext (fun y : Word n => pair_square (f (false,y)) (f (true,y)))
    rw [h1,sumWord_mul,sumWord_add,Int.pow_succ]
    grind

theorem cauchy_list (l : List (Int × Int)) :
    ((l.map fun p => p.1 * p.2).sum)^2 ≤
    (l.map fun p => p.1^2).sum * (l.map fun p => p.2^2).sum := by
  -- Induct on the cross-term inequality, using an exact sum of squared minors.
  have key : ∀ (s : List (Int×Int)) (a b : Int),
      2*a*b*(s.map fun p => p.1*p.2).sum ≤
      a^2*(s.map fun p => p.2^2).sum+b^2*(s.map fun p => p.1^2).sum := by
    intro s a b
    induction s with
    | nil => simp
    | cons x s ih =>
      simp only [List.map_cons,List.sum_cons]
      have hh : 0 ≤ (a*x.2-b*x.1)^2 := by
        rw [Int.pow_succ,Int.pow_one]
        let d := a*x.2-b*x.1
        change 0 ≤ d*d
        by_cases hn : 0 ≤ d
        · exact Int.mul_nonneg hn hn
        · have hneg : 0 ≤ -d := by omega
          have := Int.mul_nonneg hneg hneg
          grind
      grind
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := key l p.1 p.2
    simp only [List.map_cons,List.sum_cons]
    grind

end Transition
