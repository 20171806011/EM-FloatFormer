import Star
namespace Rolling

variable {d b Q n k u v : Nat} {F : Word → Nat}

/-- Weight v per agreeing bit and u per disagreeing bit. -/
def factor (u v : Nat) (p q : Reg b) (i : Nat) :=
  if bit p i=bit q i then v else u

def weight (u v : Nat) (p q : Reg b) : Nat → Nat
  | 0 => 1
  | n+1 => weight u v p q n * factor u v p q n

theorem center (p : Reg b) (u v n : Nat) : weight u v p p n=v^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weight,ih,factor,Nat.pow_succ]

theorem suffix_flip (p q : Reg b) (u v n i : Nat) (e : n<i) (ub : n≤b) :
    weight u v p (flip q i) n=weight u v p q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : n+1≠i := by omega
    rw [weight,weight,ih (by omega) (by omega)]
    unfold factor
    rw [changed q i (by omega),ite_eq_right t]

theorem one_step (p q : Reg b) (uv : u≤v) (n i : Nat) (ub : n≤b) :
    weight u v p q n*u ≤ weight u v p (flip q i) n*v := by
  induction n with
  | zero => simpa [weight] using uv
  | succ n ih =>
    rw [weight,weight]
    by_cases e : n+1=i
    · rw [suffix_flip p q u v n i (by omega) (by omega),Nat.mul_assoc,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      unfold factor
      split <;> split
      · exact Nat.mul_le_mul_left _ uv
      · exact Nat.le_of_eq (Nat.mul_comm v u)
      · exact Nat.mul_le_mul uv uv
      · exact Nat.mul_le_mul_left _ uv
    · have a := Nat.mul_le_mul_right (factor u v p q n) (ih (by omega))
      have t : factor u v p (flip q i) n=factor u v p q n := by
        unfold factor
        rw [changed q i (by omega),ite_eq_right e]
      rw [t,Nat.mul_right_comm _ _ u,Nat.mul_right_comm _ _ v]
      exact a

theorem reached_weight (tag : Word → Reg b)
    (mob : ∀ w i, Legal d w → i<d → Sparse (tag w) (tag (i::w)))
    (uv : u≤v) {w : Word} (g : Legal d w) :
    v^b*u^w.length ≤ v^w.length*weight u v (tag []) (tag w) b := by
  induction w with
  | nil => simp [center]
  | cons i w ih =>
    obtain ⟨a,_,e⟩ := (hamming _ _).mpr (mob _ _ g.1 g.2)
    have t := one_step (tag []) (tag w) uv b a (Nat.le_refl _)
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,e,←Nat.mul_assoc]
    calc
      _ ≤ v^w.length*weight u v (tag []) (tag w) b*u := Nat.mul_le_mul_right _ (ih g.1)
      _ = v^w.length*(weight u v (tag []) (tag w) b*u) := Nat.mul_assoc _ _ _
      _ ≤ v^w.length*(weight u v (tag []) (flip (tag w) a) b*v) := Nat.mul_le_mul_left _ t
      _ = _ := by ac_rfl

/-- Distinct words in one tail class need not exhaust the subcube. -/
def Tail (Q n : Nat) (P : Nat → Prop) (tag : Nat → Reg b) :=
  ∀ i j, i<Q → j<Q → P i → P j → ∀ r, n≤r → r<b → bit (tag i) r=bit (tag j) r

theorem cube_sum (p : Reg b) (tag : Nat → Reg b) (u v : Nat)
    (inj : ∀ i j, i<Q → j<Q → tag i=tag j → i=j) (P : Nat → Prop)
    (ub : n≤b) (same : Tail Q n P tag) :
    total Q (fun i => hit (P i) * weight u v p (tag i) n) ≤ (v+u)^n := by
  induction n generalizing P with
  | zero =>
    simp only [weight,Nat.mul_one,Nat.pow_zero]
    apply one_hit
    intro i j ei ej hi hj
    apply inj i j ei ej
    funext z
    have t := same i j ei ej hi hj z.val (Nat.zero_le _) z.isLt
    simpa [bit,z.isLt] using t
  | succ n ih =>
    let A := fun i => P i ∧ bit p n=bit (tag i) n
    let D := fun i => P i ∧ bit p n≠bit (tag i) n
    have a : Tail Q n A tag := by
      intro i j ei ej hi hj r e g
      by_cases t : r=n
      · exact t.symm ▸ (hi.2.symm.trans hj.2)
      · exact same i j ei ej hi.1 hj.1 r (by omega) g
    have c : Tail Q n D tag := by
      intro i j ei ej hi hj r e g
      by_cases t : r=n
      · subst r
        have t := hi.2
        have h := hj.2
        cases x : bit (tag i) n <;> cases y : bit (tag j) n <;> cases z : bit p n <;> grind
      · exact same i j ei ej hi.1 hj.1 r (by omega) g
    have s (i : Nat) :
        hit (P i)*weight u v p (tag i) (n+1)=
        hit (A i)*weight u v p (tag i) n*v + hit (D i)*weight u v p (tag i) n*u := by
      unfold A D hit
      rw [weight]
      unfold factor
      by_cases x : P i <;> by_cases y : bit p n=bit (tag i) n <;> simp [x,y]
    rw [eq_sum (fun i _ => s i),sum_add,sum_right,sum_right,Nat.pow_succ,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (ih A (by omega) a))
      (Nat.mul_le_mul_right u (ih D (by omega) c))

theorem weighted_bound (a : Reaches d Q n F) (w : Weak d F b) (uv : u≤v) :
    Q*(v^b*u^n) ≤ v^n*(v+u)^b := by
  obtain ⟨tag,sep,mob⟩ := w
  let f := fun i => tag (exampleWord a i)
  have inj (i j : Nat) (x : i<Q) (y : j<Q) (eq : f i=f j) : i=j := by
    obtain ⟨hi,l,u⟩ := ex_spec a x
    obtain ⟨hj,m,v⟩ := ex_spec a y
    have := sep _ _ hi hj (l.trans m.symm) eq
    omega
  have t := cube_sum (tag []) f u v inj (fun _ => True) (Nat.le_refl b)
    (fun _ _ _ _ _ _ _ h g => False.elim (by omega))
  simp only [hits trivial,Nat.one_mul] at t
  have row (i : Nat) (x : i<Q) :
      v^b*u^n ≤ v^n * weight u v (tag []) (f i) b := by
    obtain ⟨ok,l,_⟩ := ex_spec a x
    have h := reached_weight tag mob uv ok
    rw [l] at h; exact h
  have z := le_sum row
  rw [sum_const,sum_scale] at z
  exact Nat.le_trans z (Nat.mul_le_mul_left _ t)

end Rolling

#print axioms Rolling.center
#print axioms Rolling.suffix_flip
#print axioms Rolling.one_step
#print axioms Rolling.reached_weight
#print axioms Rolling.cube_sum
#print axioms Rolling.weighted_bound
