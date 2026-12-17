import Std

/- Finite support path-shortening, scaled budget obstruction, and
   the scalar-code lower bounds. No probability/limit interchange here. -/
namespace Credit

variable {α : Type} {R : α → α → Prop}

/-- Stores every predecessor, not the terminal vertex. -/
inductive Walk (R : α → α → Prop) : α → List α → α → Prop
| stop (x : α) : Walk R x [] x
| step {x y z : α} {l : List α} :
  R x y → Walk R y l z → Walk R x (x :: l) z

theorem suffix {x z a : α} {l : List α} (w : Walk R x l z)
    (ha : a ∈ l) : ∃ k, Walk R a k z ∧ k.Sublist l := by
  induction w with
  | stop x => simp at ha
  | @step x y z l edge tail ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact ⟨_, Walk.step edge tail, List.Sublist.refl _⟩
    · obtain ⟨k, path, sub⟩ := ih h
      exact ⟨k, path, sub.cons x⟩

theorem eraseCycles {x z : α} {l : List α} (w : Walk R x l z) :
    ∃ k, Walk R x k z ∧ k.Sublist l ∧ (k ++ [z]).Nodup := by
  classical
  induction w with
  | stop x => exact ⟨[], .stop x, List.Sublist.refl _, by simp⟩
  | @step x y z l edge _ ih =>
    obtain ⟨k, path, sub, nd⟩ := ih
    by_cases hx : x ∈ k ++ [z]
    · rcases List.mem_append.mp hx with h | h
      · obtain ⟨j, suffixWalk, rel⟩ := suffix path h
        exact ⟨j, suffixWalk, (rel.trans sub).cons x, (rel.append_right [z]).nodup nd⟩
      · simp at h
        subst x
        exact ⟨[], .stop z, List.nil_sublist _, by simp⟩
    · exact ⟨x :: k, .step edge path, sub.cons₂ x, List.nodup_cons.mpr ⟨hx, nd⟩⟩

theorem distinctBound {k room : List α} (nd : k.Nodup) (sub : k ⊆ room) :
    k.length ≤ room.length := by
  classical
  induction k generalizing room with
  | nil => simp
  | cons x l ih =>
    have hx := sub (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨no, tail⟩ := List.nodup_cons.mp nd
    have rem : l ⊆ room.erase x := by
      intro y hy
      have ne : y ≠ x := fun h => no (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons.mpr (Or.inr hy)))
    have n := ih tail rem
    rw [List.length_erase_of_mem hx] at n
    have pos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem shortenedBudget {x z : α} {l room : List α} (w : Walk R x l z)
    (sub : l ++ [z] ⊆ room) (den num paid h L : Nat)
    (safe : ∀ k, Walk R x k z → k.length ≤ l.length →
      den * paid ≤ num * (h + k.length + L)) :
    den * paid ≤ num * (h + (room.length - 1) + L) := by
  obtain ⟨k, path, rel, nd⟩ := eraseCycles w
  have size := distinctBound nd (List.Subset.trans (rel.append_right [z]).subset sub)
  simp only [List.length_append, List.length_cons, List.length_nil] at size
  exact Nat.le_trans (safe k path rel.length_le) (Nat.mul_le_mul_left num (by omega))

#print axioms suffix
#print axioms eraseCycles
#print axioms distinctBound
#print axioms shortenedBudget


/-- Columns 0,1,2 are ordinary outputs; column 3 is a read.
    All charges use a common positive denominator within each test. -/
def charge (truth wrongPrice readPrice : Nat) (action : Fin 4) : Nat :=
  if action.val = 3 then readPrice else if action.val = truth then 0 else wrongPrice

def nextCost (e0 e1 e2 : Bool) (d0 d1 : Fin 4) : Prop :=
  let x := if e0 then d1 else d0
  let y := if e1 then d1 else d0
  let z := if e2 then d1 else d0
  let loose := if e0 = e1 ∧ e1 ≠ e2 then 1 else 0
  let h := charge 0 5 1 x + charge 1 5 1 y
  let c := charge 2 1 1 z
  (2 ≤ h + 2*c) ∧
  (5 ≤ h + 5*c + 3*loose) ∧
  (2*loose ≤ charge 0 2 1 x + charge 1 2 1 y)

instance decideCost (e0 e1 e2 : Bool) (d0 d1 : Fin 4) :
    Decidable (nextCost e0 e1 e2 d0 d1) := by
  unfold nextCost
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem scalarCodeCertificate :
    ∀ (e0 e1 e2 : Bool) (d0 d1 : Fin 4), nextCost e0 e1 e2 d0 d1 := by
  decide

/-- t/n bounds both penalized-test lower bounds, p = k/n. -/
theorem staticLower (t n k : Nat)
    (a : 13 * n ≤ 140 * t + 12 * k)
    (b : 4 * k ≤ 8 * t + n) : 5 * n ≤ 82 * t := by
  omega

theorem dynamicStrict (n : Nat) (hp : 0 < n) : 82 * n < 20 * (5 * n) := by
  omega

#print axioms scalarCodeCertificate
#print axioms staticLower
#print axioms dynamicStrict


theorem amgmAux (x y : Nat) :
    x*y + y*x ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- In rational price units lambda = l/u, the adaptive mixing
    upper bound requires 20*l*u <= (u+5*l)^2. -/
theorem adaptiveUpper (l u : Nat) : 20*l*u ≤ (u+5*l)*(u+5*l) := by
  have h := amgmAux u (5*l)
  rw [Nat.mul_comm u (5*l)] at h
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm u (5*l)]
  rw [Nat.mul_assoc 20, Nat.mul_assoc 5 l u]
  rw [Nat.mul_assoc 5 l u] at h
  omega

theorem debtBound (q z s D : Nat) (hz : z ≤ D) (hs : s ≤ D) :
    (q+z-s)*(q+z-s) + (q*s+s*q) ≤ q*q + (q*z+z*q) + D*D := by
  by_cases h : s ≤ q+z
  · have h1 := Nat.sub_add_cancel h
    have h2 : (q+z-s+s)*(q+z-s+s) = (q+z)*(q+z) := by rw [h1]
    have h3 : (q+z-s+s)*s = (q+z)*s := by rw [h1]
    have h4 : s*(q+z-s+s) = s*(q+z) := by rw [h1]
    have h5 : z*z+s*s ≤ D*D+(z*s+s*z) := by
      rcases Nat.le_total z s with hh | hh
      · have xx := Nat.mul_le_mul_left z hh
        have yy := Nat.mul_le_mul hs hs
        omega
      · have xx := Nat.mul_le_mul_left s hh
        have yy := Nat.mul_le_mul hz hz
        omega
    simp only [Nat.mul_add, Nat.add_mul] at h2 h3 h4
    omega
  · have h0 : q+z-s=0 := by omega
    have h1 := amgmAux q s
    have h2 := Nat.mul_le_mul hs hs
    rw [h0,Nat.zero_mul]
    omega

#print axioms amgmAux
#print axioms adaptiveUpper
#print axioms debtBound

end Credit
