import Golden
import FractionalFloor
import Separation
namespace Reveal
open Finset

/-- Cumulative, publicly known slot capacity. Plateaus are allowed. -/
structure Supply where
  atTime : ℕ → ℕ
  zero : atTime 0=0
  mono : Monotone atTime

instance : CoeFun Supply (fun _ => ℕ → ℕ) where coe := Supply.atTime

def slots (U : Supply) (t : ℕ) := U (t+1)-U t

def flatSupply (b : ℕ) : Supply where
  atTime t := b*t
  zero := by simp
  mono := fun _ _ le => Nat.mul_le_mul_left b le

theorem add_slots (U : Supply) (t : ℕ) : U t+slots U t=U (t+1) :=
  Nat.add_sub_of_le (U.mono (Nat.le_succ t))

theorem flat_slots (b t : ℕ) : slots (flatSupply b) t=b := by
  change b*(t+1)-b*t=b
  rw [Nat.mul_succ,Nat.add_sub_cancel_left]

def Covers (U V : Supply) (T : ℕ) :=
  ∀ t, t≤T → U T+V t≤V T+U t

theorem all_ends (U V : Supply) :
    (∀ T, Covers U V T) ↔ (∀ t, slots U t≤slots V t) := by
  constructor
  · intro h t
    have c := h (t+1) t (Nat.le_succ _)
    have x := add_slots U t
    have y := add_slots V t
    omega
  intro speed T t le
  induction T,le using Nat.le_induction with
  | base => omega
  | succ i _ ih =>
    have x := add_slots U i
    have y := add_slots V i
    have z := speed i
    omega

variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U V : Supply} {T t s b L : ℕ} {q : Policy X J}

structure EndOn (P : Process S X O) (U : Supply) (T : ℕ) (q : Policy X J) : Prop where
  causal : ∀ t x y, same P t x y → q x t=q y t
  init : ∀ x, q x 0=∅
  speed : ∀ x t, t<T → dist (q x t) (q x (t+1))≤slots U t
  done : ∀ x, q x T=ideal (P.goal x)

def Limited (P : Process S X O) (U : Supply) (T L : ℕ) :=
  ∃ q, EndOn P U T q ∧ ∀ x t, t≤T → (q x t \ ideal (P.goal x)).card≤L

def Hard (P : Process S X O) (U : Supply) (T : ℕ) := ∃ q, EndOn P U T q

theorem flat_hard (P : Process S X O) :
    Hard P (flatSupply b) T ↔ ∃ q, EndB P b T q := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,h.causal,h.init,fun x t g => by simpa [flat_slots] using h.speed x t g,h.done⟩
  rintro ⟨q,h⟩
  exact ⟨q,h.causal,h.init,fun x t g => by rw [flat_slots];exact h.speed x t g,h.done⟩

theorem timed_travel (ok : EndOn P U T q) (x : X) (start : s≤t) (stop : t≤T) :
    dist (q x s) (q x t)+U s≤U t := by
  induction t,start using Nat.le_induction with
  | base => rw [self_dist,zero_add]
  | succ i _ ih =>
    have a := triangle (q x s) (q x i) (q x (i+1))
    have z := ih (by omega)
    have b := ok.speed x i stop
    have c := add_slots U i
    omega

theorem remaining (ok : EndOn P U T q) (x : X) (stop : t≤T) :
    dist (q x t) (ideal (P.goal x))+U t≤U T := by
  rw [←ok.done x]
  exact timed_travel ok _ stop (le_refl _)

omit [Fintype J] in
theorem zero_dist_iff {A B : Board J} : dist A B=0 ↔ A=B := by
  constructor
  · intro h
    unfold dist at h
    exact Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  intro h
  rw [h,self_dist]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure SoftOn (P : Process S X O) (U : Supply) (T : ℕ) (x : X → ℕ → J → K) : Prop where
  causal : ∀ t i j, same P t i j → x i t=x j t
  init : ∀ i, x i 0=0
  within : ∀ i t, t≤T → box (x i t)
  speed : ∀ i t, t<T → gap (x i t) (x i (t+1))≤slots U t
  done : ∀ i, x i T=target (P.goal i)

omit [DecidableEq J] in
theorem soft_envelope {x : X → ℕ → J → K} (ok : SoftOn P U T x) :
    SoftEnd P (U T) T x := by
  refine ⟨ok.causal,ok.init,ok.within,?_,ok.done⟩
  intro i t l
  have a : U (t+1)≤U T := U.mono l
  exact (ok.speed i t l).trans (Nat.cast_le.mpr (by unfold slots;omega))

omit [DecidableEq J] [IsStrictOrderedRing K] in
theorem flat_fraction {x : X → ℕ → J → K} (ok : SoftEnd P b T x) :
    SoftOn P (flatSupply b) T x :=
  ⟨ok.causal,ok.init,ok.within,fun i t p => by rw [flat_slots];exact ok.speed i t p,ok.done⟩

#print axioms add_slots
#print axioms flat_slots
#print axioms all_ends
#print axioms flat_hard
#print axioms timed_travel
#print axioms remaining
#print axioms zero_dist_iff
#print axioms soft_envelope
#print axioms flat_fraction
end Reveal
