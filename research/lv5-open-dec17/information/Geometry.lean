import Std
namespace GeometricCofailure

/- These are abstract finite/discrete pieces. The finite-field geometry
   and the information inequalities are proved in the accompanying paper. -/

def orbit {A : Type} (f : A → A) (a : A) : Nat → A
 | 0 => a
 | n+1 => f (orbit f a n)

theorem orbit_preserved {A : Type} (f : A → A) (a : A) (s : A → Bool)
    (hi : ∀ u, s (f u) = s u) (n : Nat) : s (orbit f a n) = s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orbit,hi,ih]

/-- Stripe restrictions force invariance under both reflections. When
their composition is transitive, a single forced-zero stripe eliminates
the only possible nonempty kernel. -/
theorem anchored_transitive_kernel {A : Type} (R S : A → A) (flag : A → Bool)
    (a : A) (anchor : flag a = false)
    (hR : ∀ u, flag (R u) = flag u) (hS : ∀ u, flag (S u) = flag u)
    (cover : ∀ u, ∃ n, orbit (fun v => S (R v)) a n = u) :
    ∀ u, flag u = false := by
  intro u
  obtain ⟨n,hn⟩ := cover u
  have hi (v : A) : flag ((fun v => S (R v)) v) = flag v :=
    (hS (R v)).trans (hR v)
  simpa [hn,anchor] using orbit_preserved (fun v => S (R v)) a flag hi n

def differences (prev : Bool) : List Bool → List Bool
 | [] => []
 | b::t => (prev ^^ b) :: differences b t

def solvePath (prev : Bool) : List Bool → List Bool
 | [] => []
 | b::t => (prev ^^ b) :: solvePath (prev ^^ b) t

/-- Read the boundary equation, then propagate along the stripe path;
each known parity transfers to the next missing bit without ambiguity. -/
theorem loss_path_decode (a : Bool) (rest : List Bool) :
    solvePath a (differences a rest) = rest := by
  induction rest generalizing a with
  | nil => rfl
  | cons b t ih =>
    have h : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> decide
    simp only [solvePath,differences,h,ih]

/-- At small overlap, two messages' high-mass modes cannot share a
label. The paper supplies the pigeonhole/mass guarantee for probability
measures and derives the numerical bit lower bound. -/
theorem different_modes {A M : Type} (p : A → M → Nat)
    (mode : A → M) (cap : Nat) (x y : A)
    (hx : cap < p x (mode x)) (hy : cap < p y (mode y))
    (ho : ∀ m, min (p x m) (p y m) ≤ cap) :
    mode x ≠ mode y := by
  intro h
  have hv := ho (mode y)
  rw [h] at hx
  by_cases hxy : p x (mode y) ≤ p y (mode y)
  · rw [Nat.min_eq_left hxy] at hv
    exact (Nat.not_lt_of_ge hv) hx
  · have hyx : p y (mode y) ≤ p x (mode y) := Nat.le_of_lt (Nat.lt_of_not_ge hxy)
    rw [Nat.min_eq_right hyx] at hv
    exact (Nat.not_lt_of_ge hv) hy

#print axioms orbit_preserved
#print axioms anchored_transitive_kernel
#print axioms loss_path_decode
#print axioms different_modes
end GeometricCofailure

