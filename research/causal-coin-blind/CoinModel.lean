import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Words are chronological. No field carries the previous report. -/
noncomputable section
namespace Needle

abbrev Word := List Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

def heads : Word → ℕ
  | [] => 0
  | b :: w => bit b + heads w

def score (x : Word) : ℤ := 2*(heads x : ℤ) - x.length

theorem heads_le (x : Word) : heads x ≤ x.length := by
  induction x with
  | nil => simp [heads]
  | cons b x h =>
    cases b <;> simp [heads,bit] <;> omega

theorem heads_append (x y : Word) : heads (x ++ y) = heads x + heads y := by
  induction x with
  | nil => simp [heads]
  | cons b x h => simp [heads,h,Nat.add_assoc]

theorem score_append (x y : Word) : score (x ++ y) = score x + score y := by
  simp only [score,heads_append,List.length_append,Nat.cast_add]
  ring

theorem score_cons (b : Bool) (x : Word) :
    score (b :: x) = score x + (if b then 1 else -1) := by
  cases b <;> simp [score,heads,bit] <;> omega

theorem score_bounds (x : Word) : -(x.length : ℤ) ≤ score x ∧ score x ≤ x.length := by
  have a := heads_le x
  unfold score
  omega

theorem equal_or_apart {x y : Word} (e : x.length = y.length) :
    score x = score y ∨ score x + 2 ≤ score y ∨ score y + 2 ≤ score x := by
  unfold score
  omega

/-- A representative for each count at a cut. -/
def row (t k : ℕ) : Word := List.replicate k true ++ List.replicate (t-k) false

theorem repeated (b : Bool) (n : ℕ) :
    heads (List.replicate n b) = n*bit b := by
  induction n with
  | zero => simp [heads]
  | succ n h => simp [List.replicate_succ,heads,h,Nat.succ_mul,add_comm]

theorem row_length {t k : ℕ} (e : k ≤ t) : (row t k).length = t := by
  simp only [row,List.length_append,List.length_replicate]
  omega

theorem row_score (t k : ℕ) : score (row t k) = 2*(k : ℤ) - (row t k).length := by
  simp [score,row,heads_append,repeated,bit]

/-- The clock before a write is the length of the prefix already read. -/
structure Device (S : Type) where
  start : S
  write : ℕ → S → Bool → S
  read : ℕ → S → ℝ
  valid : ∀ t s, 0 ≤ read t s ∧ read t s ≤ 1

variable {S : Type}

def walk (D : Device S) : ℕ → S → Word → S
  | _, s, [] => s
  | t, s, b :: x => walk D (t+1) (D.write t s b) x

def state (D : Device S) (x : Word) := walk D 0 D.start x
def out (D : Device S) (x : Word) := D.read x.length (state D x)

theorem walk_append (D : Device S) (x y : Word) (t : ℕ) (s : S) :
    walk D t s (x ++ y) = walk D (t+x.length) (walk D t s x) y := by
  induction x generalizing t s with
  | nil => simp [walk]
  | cons b x h =>
    simp only [List.cons_append,walk,List.length_cons]
    rw [h,show t+1+x.length = t+(x.length+1) by omega]

theorem state_append (D : Device S) (x y : Word) :
    state D (x ++ y) = walk D x.length (state D x) y := by
  simp only [state,walk_append,zero_add]

theorem one_write (D : Device S) (x : Word) (b : Bool) :
    state D (x ++ [b]) = D.write x.length (state D x) b := by
  rw [state_append]
  rfl

theorem same_future {D : Device S} {x y : Word}
    (l : x.length = y.length) (e : state D x = state D y) (z : Word) :
    out D (x ++ z) = out D (y ++ z) := by
  simp only [out,List.length_append,state_append,l,e]

def Uniform (D : Device S) (f : Word → ℝ) (T : ℕ) (ε : ℝ) :=
  ∀ x : Word, x.length ≤ T → |out D x - f x| ≤ ε

def UniformRoom (w : ℕ) (f : Word → ℝ) (T : ℕ) (ε : ℝ) :=
  ∃ (S : Type) (_ : Fintype S) (D : Device S), Fintype.card S ≤ w ∧ Uniform D f T ε

/-- Every continuation up to the deadline is tested, including the empty one. -/
theorem continuation_test {D : Device S} {f : Word → ℝ} {T : ℕ} {ε : ℝ}
    (h : Uniform D f T ε) {x y : Word} (l : x.length = y.length)
    (e : state D x = state D y) (z : Word) (k : x.length + z.length ≤ T) :
    |f (x ++ z) - f (y ++ z)| ≤ 2*ε := by
  have a := abs_le.mp (h (x ++ z) (by simpa using k))
  have b := abs_le.mp (h (y ++ z) (by simpa [l] using k))
  rw [same_future l e z] at a
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Sum over all chronological continuations of length n. -/
def nodes : ℕ → (Word → ℝ) → Word → ℝ
  | 0, F, x => F x
  | n+1, F, x => nodes n F (x ++ [false]) + nodes n F (x ++ [true])

theorem level_add (F : Word → ℝ) (x : Word) (n : ℕ) :
    nodes (n+1) F x = nodes n (fun u => F (u ++ [false]) + F (u ++ [true])) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [nodes,ih,ih,nodes]

theorem nodes_congr {F G : Word → ℝ} (n : ℕ) (x : Word)
    (h : ∀ y : Word, y.length = x.length+n → F y = G y) :
    nodes n F x = nodes n G x := by
  induction n generalizing x with
  | zero => exact h _ (by omega)
  | succ n ih =>
    rw [nodes,nodes]
    have sub (b : Bool) : nodes n F (x ++ [b]) = nodes n G (x ++ [b]) := by
      apply ih
      intro y l
      simp only [List.length_append,List.length_cons,List.length_nil] at l
      exact h y (by omega)
    exact congrArg₂ (· + ·) (sub false) (sub true)

def Balanced (μ : Word → ℝ) :=
  μ [] = 1 ∧ (∀ x, 0 < μ x) ∧
    ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x

theorem normalized {μ : Word → ℝ} (h : Balanced μ) (n : ℕ) :
    nodes n μ [] = 1 := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    rw [level_add,← ih]
    exact nodes_congr _ _ (fun y _ => h.2.2 y)

def loss (D : Device S) (μ f : Word → ℝ) (x : Word) :=
  μ x * |out D x - f x|
def risk (D : Device S) (μ f : Word → ℝ) (t : ℕ) :=
  nodes t (loss D μ f) []

def Mean (D : Device S) (μ f : Word → ℝ) (T : ℕ) (ε : ℝ) :=
  ∀ t ≤ T, risk D μ f t ≤ ε

def MeanRoom (w : ℕ) (μ f : Word → ℝ) (T : ℕ) (ε : ℝ) :=
  ∃ (S : Type) (_ : Fintype S) (D : Device S), Fintype.card S ≤ w ∧ Mean D μ f T ε

end Needle

#print axioms Needle.heads_le
#print axioms Needle.heads_append
#print axioms Needle.score_append
#print axioms Needle.score_cons
#print axioms Needle.score_bounds
#print axioms Needle.equal_or_apart
#print axioms Needle.repeated
#print axioms Needle.row_length
#print axioms Needle.row_score
#print axioms Needle.walk_append
#print axioms Needle.state_append
#print axioms Needle.one_write
#print axioms Needle.same_future
#print axioms Needle.continuation_test
#print axioms Needle.level_add
#print axioms Needle.nodes_congr
#print axioms Needle.normalized
