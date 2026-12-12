import CarrySharp
import CarryGroup
import CarryNames

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M]

structure Belief (I : Type) where
  t : I → ℝ
  lo : ∀ i, 0 ≤ t i
  hi : ∀ i, t i ≤ 1

def drawAt (a : Belief I) (x y : I) : Law (I × Bool) :=
  push (toss (a.t x) (a.lo x) (a.hi x)) fun b => (y,b)

def observe (t : ℝ) (f : I × Bool → ℝ) (x : I) :=
  t * f (x,true) + (1-t)*f (x,false)

theorem drawAt_test (a : Belief I) (x y : I) (f : I × Bool → ℝ) :
    value (drawAt a x y) f = observe (a.t x) f y := by
  rw [drawAt,push_test,value,Fintype.sum_bool]
  rfl

/-- W is a distribution of messages. D is the old record conditional on
the message. The hidden bit is drawn from the old record, never from G. -/
def experiment (a : Belief I) (W : Law M) (D G : Channel M I) : Pair (I × Bool) where
  left := mix W fun m => mix (D m) fun x => mix (G m) (drawAt a x)
  right := mix W fun m => mix (D m) fun x => drawAt a x x

def msgBelief (a : Belief I) (D : Channel M I) (m : M) := value (D m) a.t

theorem average_test (a : Belief I) (p : Law I) (f : I × Bool → ℝ) (y : I) :
    value p (fun x => observe (a.t x) f y) = observe (value p a.t) f y := by
  unfold observe
  have h (t u : ℝ) : t*u = u*t := mul_comm _ _
  simp only [h _ (f (y,true)),h _ (f (y,false)),val_add,val_mul,val_sub,val_const]

theorem experiment_left (a : Belief I) (W : Law M) (D G : Channel M I)
    (f : I × Bool → ℝ) :
    value (experiment a W D G).left f =
      value W (fun m => value (G m) (observe (msgBelief a D m) f)) := by
  simp only [experiment,mix_test,drawAt_test]
  apply congrArg (value W)
  funext m
  rw [val_comm]
  simp only [average_test,msgBelief]

theorem experiment_right (a : Belief I) (W : Law M) (D G : Channel M I)
    (f : I × Bool → ℝ) :
    value (experiment a W D G).right f =
      value W (fun m => value (D m) fun x => observe (a.t x) f x) := by
  simp only [experiment,mix_test,drawAt_test]

def brier (a : Belief I) (z : I × Bool) :=
  if z.2 then (1-a.t z.1)^2 else (a.t z.1)^2

omit [Fintype I] in
theorem brier_range (a : Belief I) (z : I × Bool) :
    0 ≤ brier a z ∧ brier a z ≤ 1 := by
  unfold brier
  have l := a.lo z.1
  have h := a.hi z.1
  split <;> exact ⟨sq_nonneg _,by nlinarith⟩

omit [Fintype I] in
theorem brier_eq (a : Belief I) (x y : I) :
    observe (a.t x) (brier a) y - observe (a.t x) (brier a) x = (a.t x - a.t y)^2 := by
  simp only [observe,brier,ite_true,Bool.false_eq_true,ite_false]
  ring

def distance (a : Belief I) (W : Law M) (D G : Channel M I) :=
  value W fun m => value (D m) fun x => value (G m) fun y => (a.t x - a.t y)^2

def dispersion (a : Belief I) (W : Law M) (D : Channel M I) :=
  value W fun m => value (D m) fun x => (a.t x - msgBelief a D m)^2

theorem brier_identity (a : Belief I) (W : Law M) (D G : Channel M I) :
    value (experiment a W D G).left (brier a) - value (experiment a W D G).right (brier a) =
      distance a W D G := by
  simp only [experiment,mix_test,drawAt_test,distance,← brier_eq,val_sub,val_const]

theorem brier_lower (a : Belief I) (W : Law M) (D G : Channel M I) :
    distance a W D G ≤ tv (experiment a W D G) := by
  rw [← brier_identity]
  simpa only [one_mul,tv] using reward_le (experiment a W D G) 1 1 (brier a) (brier_range a)

omit [Fintype M] in
theorem square_center (p : Law I) (f : I → ℝ) (z : ℝ) :
    value p (fun x => (f x-z)^2) = value p (fun x => (f x - value p f)^2) +
      (value p f-z)^2 := by
  have aux (x y : ℝ) : (x-y)^2 = (x^2 - (2*y)*x) + y^2 := by ring
  simp only [aux,val_add,val_sub,val_mul,val_const]
  ring

theorem dispersion_lower (a : Belief I) (W : Law M) (D G : Channel M I) :
    dispersion a W D ≤ distance a W D G := by
  apply val_mono
  intro m
  rw [val_comm]
  rw [← val_const (G m) (value (D m) fun x => (a.t x - msgBelief a D m)^2)]
  apply val_mono
  intro y
  rw [square_center (D m) a.t (a.t y)]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Carry

#print axioms Carry.drawAt_test
#print axioms Carry.average_test
#print axioms Carry.experiment_left
#print axioms Carry.experiment_right
#print axioms Carry.brier_range
#print axioms Carry.brier_eq
#print axioms Carry.brier_identity
#print axioms Carry.brier_lower
#print axioms Carry.square_center
#print axioms Carry.dispersion_lower
