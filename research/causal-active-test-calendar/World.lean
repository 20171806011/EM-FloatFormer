import Motion
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
namespace Reveal
open Finset

abbrev Truth (J : Type) := J → Bool
abbrev Board (J : Type) := Finset (J × Bool)
abbrev Book (J : Type) := Finset (Truth J)
abbrev Policy (X J : Type) := X → ℕ → Board J

variable {J X O : Type} [Fintype J] [DecidableEq J]

def ideal (f : Truth J) : Board J := univ.image (fun j => (j,f j))

theorem belongs (g : Truth J) (j : J) (b : Bool) :
    (j,b)∈ideal g ↔ g j=b := by simp [ideal]

theorem size (g : Truth J) : (ideal g).card=Fintype.card J := by
  have inj : Function.Injective (fun j => (j,g j)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [ideal,card_image_of_injective _ inj,card_univ]

/-- Multiple external trajectories may have the same target. The target
image is exactly C. No deployed bit is an input to the signal. -/
structure Process (C : Book J) (X O : Type) where
  goal : X → Truth J
  signal : X → ℕ → O
  inside : ∀ x, goal x∈C
  full : ∀ w∈C, ∃ x, goal x=w

variable {C : Book J} {P : Process C X O} {T h : ℕ}

def same (P : Process C X O) (t : ℕ) (x y : X) :=
  ∀ r, r<t → P.signal x r=P.signal y r

structure Terminal (P : Process C X O) (T : ℕ) (q : Policy X J) : Prop where
  causal : ∀ t x y, same P t x y → q x t=q y t
  init : ∀ x, q x 0=∅
  speed : ∀ x t, t<T → dist (q x t) (q x (t+1))≤1
  done : ∀ x, q x T=ideal (P.goal x)

def Feasible (P : Process C X O) (T h : ℕ) :=
  ∃ q, Terminal P T q ∧ ∀ x t, t≤T → (q x t \ ideal (P.goal x)).card≤h

def Universal (C : Book J) :=
  ∀ (X O : Type) (P : Process C X O) T, (∃ q, Terminal P T q) → Feasible P T 0

def OneEnough (C : Book J) :=
  ∀ (X O : Type) (P : Process C X O) T, Feasible P T 1 → Feasible P T 0

theorem write_floor {q : Policy X J} (ok : Terminal P T q) (x : X) :
    Fintype.card J≤T := by
  have path := bounded_path (q x) (ok.speed x) (Nat.zero_le T) (le_refl T)
  simpa [ok.init,ok.done,dist,size] using path

theorem residual {q : Policy X J} (ok : Terminal P T q) (x : X) (t : ℕ) (time : t≤T) :
    dist (q x t) (ideal (P.goal x))≤T-t := by
  rw [← ok.done x]
  exact bounded_path (q x) (ok.speed x) time (le_refl _)

theorem common_bound {q : Policy X J} (ok : Terminal P T q) {x y : X} {t : ℕ}
    (time : t≤T) (common : same P t x y) :
    dist (ideal (P.goal x)) (ideal (P.goal y))≤2*(T-t) := by
  have a := residual ok x _ time
  have b := residual ok y _ time
  rw [← ok.causal _ _ _ common] at b
  have c := triangle (ideal (P.goal x)) (q x t) (ideal (P.goal y))
  rw [symmetry (ideal (P.goal x)) (q x t)] at c
  omega

#print axioms belongs
#print axioms size
#print axioms write_floor
#print axioms residual
#print axioms common_bound
end Reveal
