import Std

namespace Coupling

def flip (x y : Bool) : Bool := if x then !y else y

def Tape (I : Type) := I → Bool

def mask {I : Type} (c z : Tape I) : Tape I := fun i => flip (c i) (z i)

theorem mask_involution {I : Type} (c z : Tape I) :
    mask c (mask c z) = z := by
  funext i
  simp only [mask, flip]
  cases c i <;> cases z i <;> rfl

def err (prediction answer : Bool) : Nat := if prediction = answer then 0 else 1

theorem opposed_errors (p a b : Bool) (h : a ≠ b) :
    err p a + err p b = 1 := by
  cases p <;> cases a <;> cases b <;> simp_all [err]

-- This compares the two worlds at the same complete future sensor tape
-- and the same noise tape. A one-read protocol is a special case of D.
theorem colliding_cache_pair {I M : Type} (E : Tape I → M)
    (D : M → I → Tape I → Bool) (c d y η : Tape I) (i : I)
    (hm : E c = E d) (hc : c i ≠ d i) :
    err (D (E c) i y) (mask c (mask η y) i) +
    err (D (E d) i y) (mask d (mask η y) i) = 1 := by
  rw [← hm]
  apply opposed_errors
  unfold mask
  cases ca : c i <;> cases da : d i <;>
    cases a : flip (η i) (y i) <;> simp_all [flip]

theorem noiseless_exact_requires_injection {I M : Type}
    (E : Tape I → M) (D : M → I → Tape I → Bool)
    (h : ∀ c i y, D (E c) i y = mask c y i) :
    ∀ ⦃c d⦄, E c = E d → c = d := by
  intro c d hm
  funext i
  have he := (h c i (fun _ => false)).symm.trans
    ((congrArg (fun m => D m i (fun _ => false)) hm).trans (h d i (fun _ => false)))
  change flip (c i) false = flip (d i) false at he
  cases ca : c i <;> cases da : d i <;> simp_all [flip]

theorem one_read_with_mask {I : Type} (c z η : Tape I) (i : I) :
    flip (c i) (mask η (mask c z) i) = flip (η i) (z i) := by
  simp only [mask, flip]
  cases c i <;> cases z i <;> cases η i <;> rfl

-- Integer weights: p = number of noise flips; q = non-flips, p ≤ q.
-- r,s count the c_i=false and c_i=true states in the message cell.
-- For either observed bit y, the best conditional error numerator
-- (with this orientation of y) is min(r*p+s*q, r*q+s*p).
theorem weighted_cell_min (r s p q : Nat) (hp : p ≤ q) :
    min (r*p+s*q) (r*q+s*p) = (r+s)*p + min r s * (q-p) := by
  have he : q = p + (q-p) := by omega
  have hr : r*q = r*(p + (q-p)) := congrArg (fun t => r*t) he
  have hs : s*q = s*(p + (q-p)) := congrArg (fun t => s*t) he
  rw [hr, hs]
  simp only [Nat.mul_add]
  by_cases h : r ≤ s
  · have hh := Nat.mul_le_mul_right (q-p) h
    rw [Nat.min_eq_left h, Nat.min_eq_right (by omega)]
    rw [Nat.add_mul]
    omega
  · have h' : s ≤ r := by omega
    have hh := Nat.mul_le_mul_right (q-p) h'
    rw [Nat.min_eq_right h', Nat.min_eq_left (by omega)]
    rw [Nat.add_mul]
    omega

#print axioms mask_involution
#print axioms opposed_errors
#print axioms colliding_cache_pair
#print axioms noiseless_exact_requires_injection
#print axioms one_read_with_mask
#print axioms weighted_cell_min

end Coupling
