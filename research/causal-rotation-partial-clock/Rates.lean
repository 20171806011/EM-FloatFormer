import Period
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PhaseCost
variable {A B M N C : Type} {p T P W U : ℕ}
variable {test : (ℕ → A) → B → Prop}

/-- Phase-dependent renaming. Decodability is only required on histories
actually reached in that phase. No inverse is needed on unused cells. -/
def repack (m : Machine A B M) (T p : ℕ)
    (enc : ℕ → M → N) (dec : ℕ → N → M) : Machine A B N where
  start := enc 0 m.start
  write r z a := enc r (m.write r (dec (previous p r) z) a)
  out z := m.out (dec (T%p) z)

theorem repack_run (hp : 0 < p) (m : Machine A B M)
    (enc : ℕ → M → N) (dec : ℕ → N → M)
    (inv : ∀ x t, t ≤ T → dec (t%p) (enc (t%p) (run m p x t)) = run m p x t)
    (x : ℕ → A) (t : ℕ) (ht : t ≤ T) :
    run (repack m T p enc dec) p x t = enc (t%p) (run m p x t) := by
  induction t with
  | zero => simp [run, repack]
  | succ t ih =>
    rw [run, ih (by omega)]
    simp only [repack, previous_phase hp, inv x t (by omega : t ≤ T)]
    rfl

theorem repack_output (hp : 0 < p) (m : Machine A B M)
    (enc : ℕ → M → N) (dec : ℕ → N → M)
    (inv : ∀ x t, t ≤ T → dec (t%p) (enc (t%p) (run m p x t)) = run m p x t)
    (x : ℕ → A) :
    (repack m T p enc dec).out (run (repack m T p enc dec) p x T) =
      m.out (run m p x T) := by
  rw [repack_run hp m enc dec inv x T le_rfl]
  exact congrArg m.out (inv x T le_rfl)

structure Clock (C : Type) where
  start : C
  next : C → C
  tag : C → ℕ

def joint (c : Clock C) (m : Machine A B M) : Machine A B (C × M) where
  start := (c.start, m.start)
  write _ z a := (c.next z.1, m.write (c.tag z.1) z.2 a)
  out z := m.out z.2

def clocked (c : Clock C) (m : Machine A B M) (x : ℕ → A) : ℕ → M
  | 0 => m.start
  | t+1 => m.write (c.tag (c.next^[t] c.start)) (clocked c m x t) (x t)

theorem joint_run (c : Clock C) (m : Machine A B M) (x : ℕ → A) (t : ℕ) :
    run (joint c m) 1 x t = (c.next^[t] c.start, clocked c m x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, Function.iterate_succ_apply']
    rfl

theorem any_clock [Fintype C] [Fintype M]
    (c : Clock C) (m : Machine A B M)
    (ok : ∀ x, test x (m.out (clocked c m x T))) :
    Fits test T 1 (Fintype.card C * Fintype.card M) := by
  refine ⟨C × M, inferInstance, (Fintype.card_prod C M).le, joint c m, ?_⟩
  intro x
  rw [joint_run]
  exact ok x

theorem counted_product (hT : 0 < T) (hp : 0 < p) (aut : Optimal test T 1 U) (ph : Fits test T p W) :
    U ≤ min p T * W := by
  rcases le_total p T with h | h
  · rw [min_eq_left h]
    exact aut.2 _ (to_autonomous hp ph)
  rw [min_eq_right h]
  have sim := public_to_phase (by decide : 0 < 1) (to_public ph)
  have atT : slots T 1 = T := by simp [slots]; omega
  rw [atT] at sim
  exact aut.2 _ sim

theorem effective_slots (hT : 0 < T) (hp : 0 < p) :
    min p T * slots T p ≤ 2*T := by
  rcases le_total p T with h | h
  · rw [min_eq_left h]
    have e := (slots_ceiling hT hp).2
    omega
  rw [min_eq_right h, slot_small hT h, Nat.mul_one]
  omega

/-- Numerical transfer only. `strict` and `register` are the two
continuous-model estimates proved in PhysicalLower and PeriodicRotation. -/
theorem uniform (hT : 0 < T) (hp : 0 < p)
    (pub : Optimal test T 0 P) (aut : Optimal test T 1 U)
    (ph : Optimal test T p W)
    (strict : T^5 < 2^96*U) (register : P ≤ 4*T^4) :
    T^5 < 2^96*(min p T * W) ∧
    slots T p * T^4 < 2^97*W ∧
    slots T p * P < 2^99*W ∧ W ≤ slots T p * P := by
  have lower := strict.trans_le (Nat.mul_le_mul_left _ (counted_product hT hp aut ph.1))
  have product : slots T p * T^4 < 2^97*W := by
    apply Nat.lt_of_mul_lt_mul_left (a:=min p T)
    calc
      _ = (min p T * slots T p)*T^4 := by ring
      _ ≤ 2*T*T^4 := Nat.mul_le_mul_right _ (effective_slots hT hp)
      _ = 2*T^5 := by ring
      _ < 2*(2^96*(min p T * W)) := Nat.mul_lt_mul_of_pos_left lower (by decide)
      _ = _ := by ring
  refine ⟨lower, product, ?_, ph.2 _ (public_to_phase hp pub.1)⟩
  calc
    _ ≤ slots T p * (4*T^4) := Nat.mul_le_mul_left _ register
    _ = 4 * (slots T p * T^4) := by ring
    _ < 4 * (2^97*W) := Nat.mul_lt_mul_of_pos_left product (by decide)
    _ = _ := by ring

#print axioms repack_run
#print axioms repack_output
#print axioms joint_run
#print axioms any_clock
#print axioms counted_product
#print axioms effective_slots
#print axioms uniform
end PhaseCost
