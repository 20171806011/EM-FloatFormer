import ArithmeticLaws
namespace Window
open Rolling Bridge Beacon

variable {N j : Nat} {w v f g : Nat → Nat}

def foldMom (N : Nat) (w v : Nat → Nat) : Nat → (Nat → Nat) → Nat
  | 0, G => G 0
  | t+1, G => total N (fun i => w i*foldMom N w v t (fun z => G (v i+z)))

theorem mom_le (h : ∀ z, f z≤g z) : foldMom N w v j f≤foldMom N w v j g := by
  induction j generalizing f g with
  | zero => exact h 0
  | succ j ih =>
    rw [foldMom,foldMom]
    exact le_sum (fun i _ => Nat.mul_le_mul_left _ (ih (fun z => h (v i+z))))

theorem mom_add (f g : Nat → Nat) :
    foldMom N w v j (fun z => f z+g z) = foldMom N w v j f + foldMom N w v j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    simp only [foldMom,ih (fun z => f (_+z)) (fun z => g (_+z)),Nat.mul_add,sum_add]

theorem mom_scale (f : Nat → Nat) (a : Nat) :
    foldMom N w v j (fun z => f z*a) = foldMom N w v j f*a := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [foldMom,foldMom,←sum_right]
    apply eq_sum
    intro i _
    rw [ih (fun z => f (v i+z)),Nat.mul_assoc]

theorem mom_constant (a : Nat) :
    foldMom N w v j (fun _ => a) = (total N w)^j*a := by
  induction j with
  | zero => simp [foldMom]
  | succ j ih => rw [foldMom,Nat.pow_succ];simp only [ih,sum_right];ac_rfl

theorem mom_exp :
    foldMom N w v j (fun z => 16^z) = (total N (fun i => w i*16^(v i)))^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [foldMom,Nat.pow_succ,Nat.mul_comm,←sum_right]
    apply eq_sum
    intro i _
    simp only [Nat.pow_add,Nat.mul_comm (16^v i),mom_scale,ih]
    ac_rfl

theorem mom_mean :
    foldMom N w v j (fun z => z) * total N w =
      j*total N (fun i => w i*v i)*(total N w)^j := by
  induction j with
  | zero => simp [foldMom]
  | succ j ih =>
    have e (i : Nat) :
        foldMom N w v j (fun z => v i+z) =
          (total N w)^j*v i+foldMom N w v j (fun z => z) := by
      rw [mom_add (fun _ => v i) (fun z => z),mom_constant]
    rw [foldMom]
    simp only [e,Nat.mul_add,sum_add,sum_right]
    have a (i : Nat) (_ : i<N) :
        w i*((total N w)^j*v i) = w i*v i*(total N w)^j := by ac_rfl
    rw [eq_sum a,sum_right,Nat.add_mul,Nat.mul_assoc _ (foldMom _ _ _ _ _),ih,
      Nat.succ_mul,Nat.pow_succ,Nat.add_mul,Nat.add_comm]
    congr 1 <;> ac_rfl

end Window

#print axioms Window.mom_le
#print axioms Window.mom_add
#print axioms Window.mom_scale
#print axioms Window.mom_constant
#print axioms Window.mom_exp
#print axioms Window.mom_mean
