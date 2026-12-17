import Five

/-! Independent exhaustive verification. This file is not imported by
the affine obstruction or the real-policy promise theorem. -/
namespace PhaseCost.Five
def f (t : Fin 16) (q u : Bool) : Bool := t.val.testBit (2*q.toNat + u.toNat)

theorem encode (row : Bool → Bool → Bool) :
    ∃ t : Fin 16, ∀ q u, f t q u = row q u := by
  have keys : ∀ a b c d : Bool, ∃ t : Fin 16,
      f t false false = a ∧ f t false true = b ∧ f t true false = c ∧ f t true true = d :=
    by decide +kernel
  obtain ⟨t, h0, h1, h2, h3⟩ := keys (row false false) (row false true)
    (row true false) (row true true)
  exact ⟨t, by rintro (_|_) (_|_) <;> assumption⟩

def rows3 (a b c : Fin 16) (r : Nat) :=
  if r = 1 then f a else if r = 2 then f b else f c

def state3 (a b c : Fin 16) (w : Nat) := drive 3 (rows3 a b c) false w 14

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem exhaustive : ∀ a b c : Fin 16, split (state3 a b c) = false := by
  decide +kernel

theorem impossible (row : Nat → Bool → Bool → Bool) (probe : Bool → Bool → Bool) :
    ¬ Valid (fun w => drive 3 row false w 14) probe := by
  obtain ⟨a, ha⟩ := encode (row 1)
  obtain ⟨b, hb⟩ := encode (row 2)
  obtain ⟨c, hc⟩ := encode (row 0)
  have eq (w n : Nat) : drive 3 (rows3 a b c) false w n = drive 3 row false w n := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [drive, drive, ih]
      have : (i+1)%3 = 0 ∨ (i+1)%3 = 1 ∨ (i+1)%3 = 2 := by omega
      rcases this with h|h|h
      · rw [h]; exact hc _ _
      · rw [h]; exact ha _ _
      · rw [h]; exact hb _ _
  intro ok
  have bad := forced ok
  have rev : state3 a b c = fun w => drive 3 row false w 14 := funext (fun w => eq w 14)
  rw [← rev, exhaustive] at bad
  contradiction

#print axioms encode
#print axioms exhaustive
#print axioms impossible

end PhaseCost.Five
