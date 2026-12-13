import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Transcript

abbrev World := Bool → Bool

-- An action can depend on the source point and the announced question.
-- The continuations are addressed by the public question, action and sign.
inductive Plan (Ω : Type) : ℕ → Type
  | done : Plan Ω 0
  | act {n : ℕ} (f : Bool → Ω → Bool)
      (k : Bool → Bool → Bool → Plan Ω n) : Plan Ω (n+1)

-- A selector sees the action and sign, never the private point or correctness.
inductive Ask : ℕ → Type
  | done : Ask 0
  | play {n : ℕ} (q : Bool) (d : Bool → Bool → Ask n) : Ask (n+1)

def fixed : (n : ℕ) → Ask n
  | 0 => .done
  | n+1 => .play false (fun _ _ => fixed n)

variable {Ω : Type} (w : Ω → ℝ) (s : Finset Ω)

def cut (s : Finset Ω) (f : Ω → Bool) (a : Bool) := s.filter fun i => f i = a

def mass : ℝ := ∑ i ∈ s,w i

def bias (f : Ω → Bool) := mass w (cut s f true) - mass w (cut s f false)

def dir (b : Bool) : ℝ := if b then 1 else -1

-- Source-weighted expected excess hits minus misses. Each sign has mass 1/2.
def edge (w : Ω → ℝ) (h : World) : {n : ℕ} → Finset Ω → Plan Ω n → Ask n → ℝ
  | 0,_,.done,.done => 0
  | _+1,t,.act f k,.play q d =>
      dir (h q)*bias w t (f q) +
        (∑ a : Bool,∑ z : Bool,edge w h (cut t (f q) a) (k q a z) (d a z))/2

def balanced (w : Ω → ℝ) : {n : ℕ} → Finset Ω → Plan Ω n → Prop
  | 0,_,.done => True
  | _+1,t,.act f k => ∀ q, bias w t (f q)=0 ∧
      ∀ a z, balanced w (cut t (f q) a) (k q a z)

variable {n : ℕ} (P : Plan Ω n)
def holds := ∀ (h : World) (A : Ask n), 0 ≤ edge w h s P A
def flat := ∀ (h : World) (A B : Ask n), edge w h s P A=edge w h s P B

theorem split_mass (f : Ω → Bool) :
    mass w (cut s f true) + mass w (cut s f false) = mass w s := by
  simp only [mass,cut,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases f i <;> simp

theorem halves (f : Ω → Bool) (b : bias w s f=0) (a : Bool) :
    mass w (cut s f a)*2=mass w s := by
  unfold bias at b
  cases a <;> linarith [split_mass w s f]

theorem antipode (h : World) (A : Ask n) :
    edge w (fun q => !(h q)) s P A= -edge w h s P A := by
  induction P generalizing s with
  | done => cases A; simp [edge]
  | act f k ih =>
    cases A with
    | play q d =>
      have u : dir (!(h q)) = -dir (h q) := by cases h q <;> simp [dir]
      simp only [edge,u,Fintype.sum_bool,ih]
      ring

theorem zero_edge (b : holds w s P) (h : World) (A : Ask n) :
    edge w h s P A=0 := by
  have v := b (fun q => !(h q)) A
  rw [antipode] at v
  linarith [b h A]

theorem balanced_edge (b : balanced w s P) (h : World) (A : Ask n) :
    edge w h s P A=0 := by
  induction P generalizing s with
  | done => cases A; simp [edge]
  | act f k ih =>
    cases A with
    | play q d =>
      rw [balanced] at b
      have t (a z : Bool) : edge w h (cut s (f q) a) (k q a z) (d a z)=0 :=
        ih q a z _ ((b q).2 a z) (d a z)
      simp [edge,(b q).1,t]

end Transcript
end

#print axioms Transcript.split_mass
#print axioms Transcript.halves
#print axioms Transcript.antipode
#print axioms Transcript.zero_edge
#print axioms Transcript.balanced_edge
