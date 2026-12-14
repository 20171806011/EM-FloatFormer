import Std
/-!
 A finite message cut inside a sequence of disjoint correlation tests.
 No independence assumption on decisions, carry states or error signs.
-/
namespace LateMask
set_option maxHeartbeats 2000000

inductive Word : Nat → Type where
  | nil : Word 0
  | cons {n : Nat} (b : Bool) (x : Word n) : Word (n+1)
  deriving DecidableEq

def sign (b : Bool) : Rat := if b then -1 else 1

def wal : {n : Nat} → Word n → Word n → Rat
  | _, .nil, .nil => 1
  | _, .cons b x, .cons a y => sign (b && a) * wal x y

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

theorem wal_unit {n : Nat} (x y : Word n) : wal x y = 1 ∨ wal x y = -1 := by
  induction x with
  | nil => cases y; simp [wal]
  | cons b x ih =>
    cases y with
    | cons a y =>
      rw [wal]
      rcases ih y with h|h <;> rw [h] <;> cases b <;> cases a <;> simp [sign] <;> grind

def E : {n : Nat} → (Word n → Rat) → Rat
  | 0, f => f .nil
  | _+1, f => (E (fun y => f (.cons false y)) + E (fun y => f (.cons true y))) / 2

theorem E_lin {n : Nat} (a b : Rat) (f g : Word n → Rat) :
    E (fun y => a*f y + b*g y) = a*E f + b*E g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [E, ih]
    grind

theorem E_const {n : Nat} (c : Rat) : E (fun _ : Word n => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [E,ih]
    grind

theorem E_scale {n : Nat} (c : Rat) (f : Word n → Rat) :
    E (fun y => c*f y) = c*E f := by
  simpa [Rat.add_zero] using E_lin c 0 f f

theorem E_mono {n : Nat} (f g : Word n → Rat) (h : ∀ y, f y ≤ g y) :
    E f ≤ E g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    rw [E,E]
    have h₀ := ih (fun y => f (.cons false y)) (fun y => g (.cons false y)) (fun _ => h _)
    have h₁ := ih (fun y => f (.cons true y)) (fun y => g (.cons true y)) (fun _ => h _)
    grind

theorem E_upper {n : Nat} (f : Word n → Rat) (c : Rat) (h : ∀ y, f y ≤ c) :
    E f ≤ c := by
  have ht := E_mono f (fun _ => c) h
  rwa [E_const] at ht

theorem E_add {n : Nat} (f g : Word n → Rat) :
    E (fun y => f y + g y) = E f + E g := by
  simpa using E_lin 1 1 f g

theorem E_congr {n : Nat} (f g : Word n → Rat) (h : ∀ y, f y = g y) :
    E f = E g := congrArg E (funext h)

theorem wal_orth {n : Nat} (x z : Word n) (h : x ≠ z) :
    E (fun y => wal x y * wal z y) = 0 := by
  induction x with
  | nil => cases z; exact False.elim (h rfl)
  | cons b x ih =>
    cases z with
    | cons a z =>
      have hal (j : Bool) :
          E (fun y => wal (.cons b x) (.cons j y) * wal (.cons a z) (.cons j y)) =
          (sign (b && j) * sign (a && j)) * E (fun y => wal x y * wal z y) := by
        rw [← E_scale]; apply E_congr; intro y; simp only [wal]; grind
      rw [E,hal,hal]
      by_cases he : a = b
      · subst a
        have hne : x ≠ z := fun hx => h (by rw [hx])
        rw [ih z hne]
        grind
      · cases b <;> cases a <;> simp [sign] at * <;> grind

def test {n : Nat} (phase : Word n → Bool) (x y : Word n) : Rat :=
  sign (phase x) * wal x y

theorem test_unit {n : Nat} (phase : Word n → Bool) (x y : Word n) :
    test phase x y = 1 ∨ test phase x y = -1 := by
  unfold test
  rcases wal_unit x y with h|h <;> rw [h] <;>
    rcases sign_cases (phase x) with k|k <;> rw [k] <;> grind

theorem test_orth {n : Nat} (phase : Word n → Bool) (x z : Word n) (h : x ≠ z) :
    E (fun y => test phase x y * test phase z y) = 0 := by
  calc
    _ = (sign (phase x) * sign (phase z)) * E (fun y => wal x y * wal z y) := by
      rw [← E_scale]; apply E_congr; intro y; unfold test; grind
    _ = 0 := by rw [wal_orth _ _ h]; simp

def corr {n : Nat} (phase : Word n → Bool) (x : Word n) (g : Word n → Rat) :=
  E (fun y => test phase x y * g y)

def Bounded {X : Type} (g : X → Rat) (c : Rat) := ∀ y, -c ≤ g y ∧ g y ≤ c

theorem corr_bound {n : Nat} (phase : Word n → Bool) (x : Word n) (g : Word n → Rat)
    (c : Rat) (hg : Bounded g c) : corr phase x g ≤ c := by
  apply E_upper
  intro y
  have := hg y
  rcases test_unit phase x y with h|h <;> rw [h] <;> grind

theorem corr_pair {n : Nat} (phase : Word n → Bool) (x z : Word n) (hne : x ≠ z)
    (g : Word n → Rat) (c : Rat) (hg : Bounded g c) :
    corr phase x g + corr phase z g ≤ c := by
  unfold corr
  rw [← E_add]
  have h := E_mono (fun y => test phase x y * g y + test phase z y * g y)
    (fun y => c + c * (test phase x y * test phase z y)) (by
      intro y
      have := hg y
      rcases test_unit phase x y with hx|hx <;> rw [hx] <;>
        rcases test_unit phase z y with hz|hz <;> rw [hz] <;> grind)
  rwa [E_add (fun _ => c), E_const, E_scale, test_orth phase x z hne, Rat.mul_zero, Rat.add_zero] at h

end LateMask
