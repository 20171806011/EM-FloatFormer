import Physical
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

noncomputable section
namespace Marginal

variable {P p : ℕ} {η δ : ℝ} {M : Type}

def phase (h : 0 < P) (t : ℕ) : Fin P := ⟨t % P,Nat.mod_lt _ h⟩
def tick (s : Fin P) := phase ((Nat.zero_le _).trans_lt s.isLt) (s.val+1)

theorem tick_phase (h : 0 < P) (t : ℕ) :
    tick (phase h t) = phase h (t+1) :=
  Fin.ext (Nat.mod_add_mod _ _ _)

/-- No additional component storing a reset phase, count or birth date. -/
structure RingMachine (P : ℕ) (M : Type) where
  pos : 0 < P
  init : M
  step : Fin P → M → Input → M
  query : Fin P → M → Plan

def asPublic (c : RingMachine P M) : Machine M where
  init := c.init
  next t := c.step (phase c.pos t)
  stop t := c.query (phase c.pos t)

def asPrivate (c : RingMachine P M) : Machine (Fin P × M) where
  init := (phase c.pos 0,c.init)
  next _ item i := (tick item.1,c.step item.1 item.2 i)
  stop _ item := c.query item.1 item.2

theorem lift_label (c : RingMachine P M) (w : Word) :
    label (asPrivate c) w = (phase c.pos w.length,label (asPublic c) w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [label,ih,label,List.length_cons]
    exact Prod.ext (tick_phase c.pos _) rfl

theorem lift_stop (c : RingMachine P M) (w : Word) :
    (asPrivate c).stop 0 (label (asPrivate c) w) =
    (asPublic c).stop w.length (label (asPublic c) w) := by
  rw [lift_label]
  rfl

structure RingTest (P : ℕ) (M : Type) (p : ℕ) (η δ : ℝ) extends RingMachine P M where
  state : Word → ℝ
  positive : ∀ w, 0 < state w
  upper : ∀ w, state w ≤ 1
  law : ∀ w, age η w*(state w)^p=1
  success : ∀ w, actualLoss (query (phase pos w.length)
    (label (asPublic toRingMachine) w)) (state w) ≤ 31/32 + δ^2/32

def forgetCycle (c : RingTest P M p η δ) : Test M p η δ :=
  ⟨asPublic c.toRingMachine,c.state,c.positive,c.upper,c.law,c.success⟩

def chargeCycle (c : RingTest P M p η δ) : Test (Fin P × M) p η δ where
  toMachine := asPrivate c.toRingMachine
  state := c.state
  positive := c.positive
  upper := c.upper
  law := c.law
  success w := by
    change actualLoss ((asPrivate c.toRingMachine).stop 0 _) _ ≤ _
    rw [lift_stop]
    exact c.success w

def cyclicCost (P p : ℕ) (η δ : ℝ) : ℝ :=
  1/δ + η^(p-1)/δ^p + 1/(P*δ^p)

/-- Every finite deterministic machine, arbitrary two sign answer vectors,
    every word. No post-read restriction is used. -/
theorem cyclic_obstruction [Fintype M] (c : RingTest P M p η δ)
    (hp : 2 ≤ p) (hd : 0 < δ) (he : 0 ≤ η) (ee : η ≤ 1) :
    cyclicCost P p η δ ≤ (factor p + 4^p) * Fintype.card M := by
  have hP : (0:ℝ) < P := by exact_mod_cast c.pos
  have a := public_obstruction (forgetCycle c) hp hd he ee
  have b := autonomous_obstruction (chargeCycle c)
    ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩ hd
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at b
  have d : 1/((P:ℝ)*δ^p) ≤ 4^p * (Fintype.card M:ℝ) := by
    apply le_of_mul_le_mul_left _ hP
    rw [← mul_div_assoc,mul_div_mul_left _ _ hP.ne']
    linarith
  unfold cyclicCost
  linarith

end Marginal
#print axioms Marginal.tick_phase
#print axioms Marginal.lift_label
#print axioms Marginal.lift_stop
#print axioms Marginal.cyclic_obstruction
