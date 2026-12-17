import Std

/-! Local kernel for a modified query. At fixed source and frozen seeds,
decoding searches a finite set of sensor bins. The correct candidate has
probability 1-p, the remaining n candidates have masses w. All outputs,
including the sign bit, are deterministic given that candidate. -/
namespace M2Lift
open Lean.Grind Std

section
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

def weighted (w f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => weighted w f n + w n * f n

theorem weighted_mono (n : Nat) (w f g : Nat → R)
    (hw : ∀ i, i < n → 0 ≤ w i) (h : ∀ i, i < n → f i ≤ g i) :
    weighted w f n ≤ weighted w g n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have hl := ih (fun i hi => hw i (by omega)) (fun i hi => h i (by omega))
    have hr := OrderedRing.mul_le_mul_of_nonneg_left (h n (by omega)) (hw n (by omega))
    simp only [weighted]
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem weighted_const (n : Nat) (w : Nat → R) (c : R) :
    weighted w (fun _ => c) n = c * weighted w (fun _ => 1) n := by
  induction n with
  | zero => simp only [weighted]; grind
  | succ n ih => simp only [weighted, ih]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem weighted_shift (n : Nat) (w f : Nat → R) (c : R) :
    weighted w (fun i => f i-c) n =
    weighted w f n - c * weighted w (fun _ => 1) n := by
  induction n with
  | zero => simp only [weighted]; grind
  | succ n ih => simp only [weighted, ih]; grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem weighted_sq_shift (n : Nat) (w f : Nat → R) (c : R) :
    weighted w (fun i => (f i-c)^2) n =
    weighted w (fun i => (f i)^2) n - 2*c*weighted w f n +
    c^2*weighted w (fun _ => 1) n := by
  induction n with
  | zero => simp only [weighted]; grind
  | succ n ih => simp only [weighted, ih]; grind

/-- For any nonnegative weights summing to p, a bounded observable on the
wrong-bin outcomes has unnormalised expectation between lo*p and hi*p. -/
theorem wrong_moments (n : Nat) (w f : Nat → R) (lo hi p : R)
    (hw : ∀ i, i < n → 0 ≤ w i) (mass : weighted w (fun _ => 1) n = p)
    (h : ∀ i, i < n → lo ≤ f i ∧ f i ≤ hi) :
    lo*p ≤ weighted w f n ∧ weighted w f n ≤ hi*p := by
  have hl := weighted_mono n w (fun _ => lo) f hw (fun i hi => (h i hi).1)
  have hr := weighted_mono n w f (fun _ => hi) hw (fun i hi => (h i hi).2)
  rw [weighted_const, mass] at hl hr
  exact ⟨hl,hr⟩

/-- Difference from the successful output, with no continuity required
of the original or modified readout. -/
theorem mean_near_success (n : Nat) (w f : Nat → R) (p m success C : R)
    (hw : ∀ i, i < n → 0 ≤ w i) (mass : weighted w (fun _ => 1) n = p)
    (hm : m=(1-p)*success+weighted w f n)
    (diam : ∀ i, i < n → -C ≤ f i-success ∧ f i-success ≤ C) :
    -(C*p) ≤ m-success ∧ m-success ≤ C*p := by
  have h := wrong_moments n w (fun i => f i-success) (-C) C p hw mass diam
  rw [weighted_shift, mass] at h
  grind

theorem square_le_cap (x C : R) (hl : -C ≤ x) (hu : x ≤ C) : x^2 ≤ C^2 := by
  have hp : 0 ≤ C+x := by grind
  have hm : 0 ≤ C-x := by grind
  have := OrderedRing.mul_nonneg hp hm
  grind

/-- Actual conditional variance of the finite-output decoder is at
most diameter² times its bin error probability. -/
theorem variance_bound (n : Nat) (w f : Nat → R) (p m success C : R)
    (hw : ∀ i, i < n → 0 ≤ w i) (mass : weighted w (fun _ => 1) n = p)
    (hm : m=(1-p)*success+weighted w f n)
    (diam : ∀ i, i < n → -C ≤ f i-success ∧ f i-success ≤ C) :
    (1-p)*(success-m)^2+weighted w (fun i => (f i-m)^2) n ≤ C^2*p := by
  have hu := weighted_mono n w (fun i => (f i-success)^2) (fun _ => C^2) hw
    (fun i hi => square_le_cap _ _ (diam i hi).1 (diam i hi).2)
  rw [weighted_const, mass, weighted_sq_shift, mass] at hu
  rw [weighted_sq_shift, mass]
  have hs := OrderedRing.sq_nonneg (a := m-success)
  have eq := congrArg (fun v : R => 2*(m-success)*v) hm
  grind

/-- Choose the transmitted sign away from the true target. If the mean
shift due to wrong bins is at most half the signed displacement, every
source has squared conditional bias at least r²/64. -/
theorem forced_bias (m a t r u tail : R) (hr : 0 ≤ r) (hu : 4*u=r)
    (ht : 8*tail ≤ r)
    (direction : (t ≤ a ∧ -(tail) ≤ m-(a+u)) ∨
                 (a ≤ t ∧ m-(a-u) ≤ tail)) :
    r^2 ≤ 64*(m-t)^2 := by
  rcases direction with h|h
  · have h1 : 0 ≤ 8*(m-t)-r := by grind
    have h2 : 0 ≤ 8*(m-t)+r := by grind
    have := OrderedRing.mul_nonneg h1 h2
    grind
  · have h1 : 0 ≤ 8*(t-m)-r := by grind
    have h2 : 0 ≤ 8*(t-m)+r := by grind
    have := OrderedRing.mul_nonneg h1 h2
    grind

/-- Squared success loss including a signed r/4 shift: the geometric
quantizer has eta=1/8; mag is |T-q(mu*)|, bounded in second moment
by twice the Gaussian conditional risk. -/
theorem success_loss (error mag r Rpoint shift : R)
    (hquant : 64*error^2 ≤ (r+mag)^2)
    (htilt : mag^2 ≤ 2*Rpoint)
    (hsign : 4*shift=r ∨ 4*shift= -r) :
    32*(error+shift)^2 ≤ 6*r^2+4*Rpoint := by
  have h1 := OrderedRing.sq_nonneg (a := r-mag)
  have h2 := OrderedRing.sq_nonneg (a := error-shift)
  have e1 : (r+mag)^2+(r-mag)^2=2*r^2+2*mag^2 := by grind
  have e2 : (error+shift)^2+(error-shift)^2=2*error^2+2*shift^2 := by grind
  have e3 : (4*shift)^2=16*shift^2 := by grind
  have e4 : (-r)^2=r^2 := by grind
  rcases hsign with hg|hg
  all_goals
    have h3 := congrArg (fun u : R => u^2) hg
    grind

/-- Risk before integration in the source and seeds. The total risk
of the original selected row may subsequently be bounded by r². -/
theorem conditional_loss (n : Nat) (w f : Nat → R) (p t success F r Rpoint : R)
    (hw : ∀ i, i < n → 0 ≤ w i) (mass : weighted w (fun _ => 1) n = p)
    (hp : 0 ≤ p) (hs : 32*(success-t)^2 ≤ 6*r^2+4*Rpoint)
    (bound : ∀ i, i < n → (f i-t)^2 ≤ F^2) :
    32*((1-p)*(success-t)^2+weighted w (fun i => (f i-t)^2) n)
      ≤ 6*r^2+4*Rpoint+32*F^2*p := by
  have hu := weighted_mono n w (fun i => (f i-t)^2) (fun _ => F^2) hw bound
  rw [weighted_const, mass] at hu
  have hs0 := OrderedRing.mul_nonneg hp (OrderedRing.sq_nonneg (a := success-t))
  grind

theorem integrated_loss (risk orig r failCap : R)
    (h : 32*risk ≤ 6*r^2+4*orig+32*failCap)
    (horig : orig ≤ r^2) (hfail : 32*failCap ≤ 22*r^2) :
    risk ≤ r^2 := by grind

end
#print axioms weighted_mono
#print axioms weighted_const
#print axioms weighted_shift
#print axioms weighted_sq_shift
#print axioms wrong_moments
#print axioms mean_near_success
#print axioms square_le_cap
#print axioms variance_bound
#print axioms forced_bias
#print axioms success_loss
#print axioms conditional_loss
#print axioms integrated_loss
end M2Lift
