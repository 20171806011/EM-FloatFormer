import Std

namespace HeldViewGauge

def raw (p : Int → Int) (a b k : Int) : Int := p k + (a + k * b)

def curvature (p : Int → Int) (k : Int) : Int := p (k-1) + p (k+1) - 2 * p k

-- Phase exponents may be real or interpreted modulo a period in the written proof.
theorem phaseRampCancels (p : Int → Int) (a b k : Int) :
    curvature (raw p a b) k = curvature p k := by
  simp only [curvature, raw, Int.sub_mul, Int.add_mul, Int.one_mul]
  omega

-- If phases are specified as unwrapped integers, equal curvatures leave
-- just one unknown intercept and one unknown constant first difference.
theorem equalCurvatureAffine (p q : Int → Int)
    (h : ∀ k, curvature p k = curvature q k) (n : Nat) :
    q n - p n = (q 0 - p 0) + (n : Int) * ((q 1 - p 1) - (q 0 - p 0)) := by
  let d : Nat → Int := fun k => q k - p k
  let s : Int := d 1 - d 0
  have recurrence (k : Nat) : d k + d (k + 2) = 2 * d (k + 1) := by
    have g := h ((k : Int) + 1)
    simp only [curvature] at g
    have h0 : (k : Int) + 1 - 1 = (k : Int) := by omega
    rw [h0] at g
    change q (k : Int) - p (k : Int) +
      (q ((k+2 : Nat) : Int) - p ((k+2 : Nat) : Int)) =
      2 * (q ((k+1 : Nat) : Int) - p ((k+1 : Nat) : Int))
    simp only [Int.natCast_add]
    change q (k : Int) - p (k : Int) + (q ((k : Int) + 2) - p ((k : Int) + 2)) = 2 * (q ((k : Int) + 1) - p ((k : Int) + 1))
    have he : (k : Int) + 1 + 1 = (k : Int) + 2 := by omega
    rw [he] at g
    omega
  have diff (k : Nat) : d (k + 1) = d k + s := by
    induction k with
    | zero =>
      change d 1 = d 0 + (d 1 - d 0)
      omega
    | succ m ih =>
      have hr := recurrence m
      change d (m + 2) = d (m+1) + s
      omega
  change d n = d 0 + (n : Int) * s
  induction n with
  | zero => simp
  | succ m ih =>
    change d (m + 1) = d 0 + ((m+1 : Nat) : Int) * s
    rw [diff, ih, Int.natCast_add, Int.add_mul]
    simp [Int.add_assoc]

def propagate (g s : Int) (h : Int → Int) (k : Int) : Int :=
  g * (s ^ k.toNat) * h k

-- Exact indistinguishable even anchors and distinct hidden middle ± phases.
theorem evenAnchorAlias :
    propagate 1 1 (fun _ => 1) 0 = propagate 1 (-1) (fun _ => 1) 0 ∧
    propagate 1 1 (fun _ => 1) 2 = propagate 1 (-1) (fun _ => 1) 2 ∧
    propagate 1 1 (fun _ => 1) 1 ≠ propagate 1 (-1) (fun _ => 1) 1 := by decide

def pilotInputs (s : Int) : Int × Int :=
  (propagate 1 s (fun _ => 1) 0, propagate 1 s (fun _ => 1) 2)

def midpointPhase (s : Int) : Int := propagate 1 s (fun _ => 1) 1

theorem noEvenOnlyCorrectPredictor (f : Int × Int → Int) :
    ¬ (f (pilotInputs 1) = midpointPhase 1 ∧
       f (pilotInputs (-1)) = midpointPhase (-1)) := by
  intro h
  change f (1,1) = 1 ∧ f (1,1) = -1 at h
  omega

theorem adjacentAnchorSeparates :
    propagate 1 1 (fun _ => 1) 1 ≠ propagate 1 (-1) (fun _ => 1) 1 := by decide

#print axioms phaseRampCancels
#print axioms equalCurvatureAffine
#print axioms evenAnchorAlias
#print axioms noEvenOnlyCorrectPredictor
#print axioms adjacentAnchorSeparates

end HeldViewGauge
