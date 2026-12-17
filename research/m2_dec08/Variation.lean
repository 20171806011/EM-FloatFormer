import Std

/-! Finite dyadic risk transfer. The inputs are band first moments and
nonnegative charges. The band square estimate is the probabilistic
Cauchy--Schwarz/sublevel input; the theorem sums over arbitrarily many bands. -/
namespace Dec08Variation
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def tot (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k+1 => tot k f + f k

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem tot_affine (n : Nat) (f g : Nat → R) (a b c : R) :
    tot n (fun i => a*f i + b*g i + c) =
    a*tot n f + b*tot n g + (n:R)*c := by
  induction n with
  | zero => simp only [tot, Semiring.natCast_zero]; grind
  | succ n ih => simp only [tot,ih,Semiring.natCast_succ]; grind

theorem tot_mono (n : Nat) (f g : Nat → R) (h : ∀ j, j<n → f j ≤ g j) :
     tot n f ≤ tot n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have h₀ := ih (fun j hj => h j (by omega))
    have h₁ := h n (by omega)
    simp only [tot]; grind

theorem finite_cauchy (n : Nat) (f : Nat → R) :
    (tot n f)^2 ≤ (n:R) * tot n (fun i => (f i)^2) := by
  let q := fun i => (f i)^2
  have row (i : Nat) :
      2*f i*tot n f ≤ (n:R)*q i+tot n q := by
    have step := tot_mono n (fun j => 2*f i*f j+0*q j+0)
        (fun j => 0*f j+1*q j+q i) (fun j _ => by
          have hs := OrderedRing.sq_nonneg (a:=f i-f j)
          dsimp [q]; grind)
    rw [tot_affine,tot_affine] at step
    grind
  have h := tot_mono n (fun i => (2*tot n f)*f i+0*q i+0)
      (fun i => 0*f i+(n:R)*q i+tot n q)
      (fun i _ => by have h := row i; grind)
  rw [tot_affine,tot_affine] at h
  dsimp [q] at *
  grind

/-- n head bands with square means h_j² ≤ a e_j, Σ e_j ≤ E, and one tail
with first moment t satisfying t² ≤ T*a. The proof permits an empty head. -/
theorem dyadic_transfer (n : Nat) (h e : Nat → R) (a E t T : R)
    (ha : 0 ≤ a) (hn : 0 ≤ (n:R))
    (hb : ∀ j, j < n → (h j)^2 ≤ a*e j)
    (he : tot n e ≤ E) (ht : t^2 ≤ T*a) :
    (tot n h+t)^2 ≤ 2*((n:R)*E+T)*a := by
  have hh := tot_mono n (fun j => (h j)^2) (fun j => a*e j+0*e j+0)
    (fun j hj => by have h := hb j hj; grind)
  rw [tot_affine] at hh
  have hc := finite_cauchy n h
  have hA := OrderedRing.mul_le_mul_of_nonneg_left he ha
  have hN := OrderedRing.mul_le_mul_of_nonneg_left
    (show tot n (fun j => (h j)^2) ≤ a*E by grind) hn
  have hs := OrderedRing.sq_nonneg (a:=tot n h-t)
  grind

/-- Two endpoint means bounded by the same second-moment coefficient.
B is the total squared bias; division by strictly positive B is justified. -/
theorem two_budget (B k H w v : R) (hB : 0 < B) (hk : 0 ≤ k)
    (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hb : B ≤ k*(w+v)) (hu : w^2 ≤ H*B) (hu' : v^2 ≤ H*B) :
    B ≤ 4*k^2*H := by
  have hsum := OrderedRing.sq_nonneg (a:=w-v)
  have hp := OrderedRing.mul_nonneg (show 0 ≤ k*(w+v)-B by grind)
    (show 0 ≤ k*(w+v)+B by
      have := OrderedRing.mul_nonneg hk (show 0 ≤ w+v by grind); grind)
  have hh := OrderedRing.mul_le_mul_of_nonneg_left
    (show (w+v)^2 ≤ 4*H*B by grind) (OrderedRing.sq_nonneg (a:=k))
  by_cases hc : B ≤ 4*k^2*H
  · exact hc
  · have := OrderedRing.mul_pos hB (show 0 < B-4*k^2*H by grind)
    grind

/-- b is the controlled endpoint's root mean squared bias. Its square
budget and the anisotropic band estimate imply the cubic bound. -/
theorem one_budget (b k H w : R) (hb : 0 < b) (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hbud : b^2 ≤ k*w) (hgain : w^2 ≤ H*b) :
    b^3 ≤ k^2*H := by
  have hp := OrderedRing.mul_nonneg (show 0 ≤ k*w-b^2 by grind)
    (show 0 ≤ k*w+b^2 by
      have := OrderedRing.mul_nonneg hk hw
      have := OrderedRing.sq_nonneg (a:=b); grind)
  have hh := OrderedRing.mul_le_mul_of_nonneg_left hgain (OrderedRing.sq_nonneg (a:=k))
  by_cases hc : b^3 ≤ k^2*H
  · exact hc
  · have := OrderedRing.mul_pos hb (show 0 < b^3-k^2*H by grind)
    grind

/-- Integer form of the truncated second-moment series in the sharpness
example. After multiplication by x²/2 this is the prefix mass of W². -/
theorem geometric_prefix (n : Nat) :
    (List.range n |>.map (fun j => 2^j) |>.sum) + 1 = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [List.range_succ, Nat.pow_succ]
    omega

/-- Constant first-moment contribution at each counterexample atom
after clearing the common probability denominator. -/
theorem dyadic_cancel (n j : Nat) (hj : j ≤ n) :
    2^(n-j)*2^j = 2^n := by
  rw [← Nat.pow_add]
  congr 1
  omega

#print axioms geometric_prefix
#print axioms dyadic_cancel
#print axioms tot_affine
#print axioms tot_mono
#print axioms finite_cauchy
#print axioms dyadic_transfer
#print axioms two_budget
#print axioms one_budget
end Dec08Variation
