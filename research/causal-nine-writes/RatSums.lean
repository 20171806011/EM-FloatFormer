import ClipAtEight
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {n : Nat} {f g : Nat → Rat}

theorem same_sum (z : ∀ i, i<n → f i=g i) : addRat n f = addRat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addRat,addRat,ih (fun i l => z i (by omega)),z _ (by omega)]

theorem less_sum (z : ∀ i, i<n → f i≤g i) : addRat n f ≤ addRat n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have u := ih (fun i l => z i (by omega))
    have v := z n (by omega)
    rw [addRat,addRat];grind

theorem scaled_sum (n : Nat) (z : Rat) (f : Nat → Rat) :
    addRat n (fun i => z*f i) = z*addRat n f := by
  induction n with
  | zero => simp [addRat]
  | succ n ih => rw [addRat,ih,addRat,Rat.mul_add]

theorem cast_sum (n : Nat) (f : Nat → Nat) : addRat n (fun i => (f i:Rat))=(total n f:Rat) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addRat,ih,total,Rat.natCast_add]

theorem span_sum (q n : Nat) (f : Nat → Rat) :
    addRat (q+n) f=addRat q f+addRat n (fun a => f (q+a)) := by
  induction n with
  | zero => simp [addRat,Rat.add_zero]
  | succ n ih => rw [←Nat.add_assoc,addRat,ih,addRat,Rat.add_assoc]

theorem radix_rat (n : Nat) (f : Nat → Rat) :
    addRat (8*n) f=addRat n (fun i => addRat 8 (fun a => f (8*i+a))) := by
  induction n with
  | zero => simp [addRat]
  | succ n ih => rw [Nat.mul_succ,span_sum,ih]; rfl

end Nine

#print axioms Nine.same_sum
#print axioms Nine.less_sum
#print axioms Nine.scaled_sum
#print axioms Nine.cast_sum
#print axioms Nine.span_sum
#print axioms Nine.radix_rat
