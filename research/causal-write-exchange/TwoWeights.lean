import WeightedMean
namespace Switching
open Rolling Bridge Beacon Window

variable {N b n h C : Nat}

/-- A fibre can contain many rows, contributing total mass at most C. -/
theorem two_weights (p : Reg b) (tag : Nat → Reg b)
    (mass : Nat → Nat) (u v : Nat) (property P : Nat → Prop)
    (base : FibreCap N C property tag mass)
    (incl : ∀ i, i<N → P i → property i) (ub : n≤b) (same : Tail N n P tag) :
    total N (fun i => hit (P i)*mass i*weight u v p (tag i) n) ≤ C*(v+u)^n := by
  induction n generalizing P with
  | zero =>
    simp only [weight,Nat.mul_one,Nat.pow_zero]
    apply base P incl
    intro i j l r h g
    funext x
    have a := same _ _ l r h g x.val (by omega) x.isLt
    simpa [bit,x.isLt] using a
  | succ n ih =>
    let A := fun i => P i ∧ bit p n=bit (tag i) n
    let D := fun i => P i ∧ bit p n≠bit (tag i) n
    have a : Tail N n A tag := by
      intro i j ei ej hi hj r e g
      by_cases t : r=n
      · exact t.symm ▸ (hi.2.symm.trans hj.2)
      · exact same i j ei ej hi.1 hj.1 r (by omega) g
    have c : Tail N n D tag := by
      intro i j ei ej hi hj r e g
      by_cases t : r=n
      · subst r
        have t := hi.2
        have h := hj.2
        exact (Bool.eq_not_of_ne (Ne.symm t)).trans (Bool.eq_not_of_ne (Ne.symm h)).symm
      · exact same i j ei ej hi.1 hj.1 r (by omega) g
    have s (i : Nat) : hit (P i)*mass i*weight u v p (tag i) (n+1)=
        hit (A i)*mass i*weight u v p (tag i) n*v + hit (D i)*mass i*weight u v p (tag i) n*u := by
      unfold A D hit
      rw [weight]
      unfold factor
      by_cases x : P i <;> by_cases y : bit p n=bit (tag i) n <;> simp [x,y,Nat.mul_assoc]
    rw [eq_sum (fun i _ => s i),sum_add,sum_right,sum_right,Nat.pow_succ,
      ←Nat.mul_assoc C,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (ih A (fun i l h => incl i l h.1) (by omega) a))
      (Nat.mul_le_mul_right u (ih D (fun i l h => incl i l h.1) (by omega) c))

theorem full_sum (p : Reg b) (tag : Nat → Reg b)
    (mass : Nat → Nat) (u v : Nat) (P : Nat → Prop)
    (base : FibreCap N C P tag mass) :
    total N (fun i => hit (P i)*mass i*weight u v p (tag i) b) ≤ C*(v+u)^b :=
  two_weights p tag mass u v P P base (fun _ _ q => q) (Nat.le_refl _)
    (fun _ _ _ _ _ _ _ a c => False.elim (by omega))

end Switching

#print axioms Switching.two_weights
#print axioms Switching.full_sum
