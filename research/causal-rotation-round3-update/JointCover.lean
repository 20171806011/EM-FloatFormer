import Mathlib.Data.Fintype.Basic

/-! Exact joint lifting. k is the visible row key before observing u:
k=(t,m) for a public clock, k=m for a time-homogeneous transition.
The terminal predicate is an arbitrary downward-closed service test.
-/
namespace JointCover

variable {X M U K : Type}

def reachable (x₀ : X) (m₀ : M) (step : ℕ → X → U → X)
    (key : ℕ → M → K) (f : K → U → M) : ℕ → M → X → Prop
  | 0, m, x => m = m₀ ∧ x = x₀
  | t+1, n, y => ∃ m x u, reachable x₀ m₀ step key f t m x ∧
       f (key t m) u = n ∧ step t x u = y

def succeeds (T : ℕ) (x₀ : X) (m₀ : M) (step : ℕ → X → U → X)
    (key : ℕ → M → K) (legal : ℕ → M → X → U → M → Prop)
    (good : M → (X → Prop) → Prop) (f : K → U → M) : Prop :=
  (∀ t, t < T → ∀ m x, reachable x₀ m₀ step key f t m x →
     ∀ u, legal t m x u (f (key t m) u)) ∧
  ∀ m, good m (reachable x₀ m₀ step key f T m)

def closes (T : ℕ) (x₀ : X) (m₀ : M) (step : ℕ → X → U → X)
    (key : ℕ → M → K) (legal : ℕ → M → X → U → M → Prop)
    (good : M → (X → Prop) → Prop) (sets : ℕ → M → X → Prop) : Prop :=
  sets 0 m₀ x₀ ∧
  (∀ k u, ∃ n, ∀ t, t < T → ∀ m, key t m = k → ∀ x, sets t m x →
    legal t m x u n ∧ sets (t+1) n (step t x u)) ∧
  ∀ m, good m (sets T m)

/-- The successor is common to every hidden state in the row, and to
every occurrence of its visible key across *all* layers. -/
theorem lift_iff (T : ℕ) (x₀ : X) (m₀ : M) (step : ℕ → X → U → X)
    (key : ℕ → M → K) (legal : ℕ → M → X → U → M → Prop)
    (good : M → (X → Prop) → Prop)
    (downward : ∀ m A B, (∀ x, A x → B x) → good m B → good m A) :
    (∃ f, succeeds T x₀ m₀ step key legal good f) ↔
    (∃ sets, closes T x₀ m₀ step key legal good sets) := by
  constructor
  · rintro ⟨f, hl, hg⟩
    refine ⟨reachable x₀ m₀ step key f, ⟨rfl,rfl⟩, ?_, hg⟩
    intro k u
    refine ⟨f k u, ?_⟩
    intro t ht m hk x hx
    subst k
    exact ⟨hl t ht m x hx u, m, x, u, hx, rfl, rfl⟩
  · rintro ⟨sets, hinit, hr, ht⟩
    let f := fun k u => Classical.choose (hr k u)
    have hf : ∀ k u t, t < T → ∀ m, key t m = k → ∀ x, sets t m x →
        legal t m x u (f k u) ∧ sets (t+1) (f k u) (step t x u) :=
      fun k u => Classical.choose_spec (hr k u)
    have inv : ∀ t, t ≤ T → ∀ m x, reachable x₀ m₀ step key f t m x → sets t m x := by
      intro t
      induction t with
      | zero =>
        intro _ m x hx
        obtain ⟨rfl,rfl⟩ := hx
        exact hinit
      | succ t ih =>
        intro h n y hy
        obtain ⟨m,x,u,hx,rfl,rfl⟩ := hy
        exact (hf _ u t h m rfl x (ih (by omega) m x hx)).2
    exact ⟨f, fun t h m x hx u => (hf _ u t h m rfl x (inv t h.le m x hx)).1,
      fun m => downward m _ _ (inv T (by omega) m) (ht m)⟩

/-- A common physical state maps identical input words to the same successor.
There is no stage argument in f. -/
theorem common_word (f : M → U → M) (i j suffix : List U) (m₀ : M)
    (h : i.foldl f m₀ = j.foldl f m₀) :
    (i ++ suffix).foldl f m₀ = (j ++ suffix).foldl f m₀ := by
  rw [List.foldl_append, List.foldl_append, h]

end JointCover

#print axioms JointCover.lift_iff
#print axioms JointCover.common_word

