import ElevenSteps
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k n b : Nat} {u v : Word}

def mult (C : Rat) (c : Rat → Bool → Rat) := fun z x => C*c z x

theorem abs_sep : Separating (mult 16 ae) := by
  constructor
  · intro r x
    exact Rat.mul_nonneg (by decide) Rat.abs_nonneg
  · intro r x y h
    unfold mult ae
    have a (t : Rat) : t≤t.abs ∧ -t≤t.abs := by
      rcases @Rat.le_total t 0 with u|u
      · rw [Rat.abs_of_nonpos u];grind
      · rw [Rat.abs_of_nonneg u];grind
    have e := a (r-prob x)
    have f := a (r-prob y)
    cases x <;> cases y <;> simp [prob] at * <;> grind

theorem sq_sep : Separating (mult 512 se) := by
  constructor
  · intro r x
    exact Rat.mul_nonneg (by decide) (positive_sq _)
  · intro r x y h
    have p := positive_sq (r-1/8)
    cases x <;> cases y <;> simp [mult,se,prob] at * <;> grind

def eachCost (k : Nat) (E : Writer b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) :=
  c (out u.length (atW E u)) (lowX k u)

def weighed (k : Nat) (u : Word) (n : Nat) (f : Word → Rat) :=
  addRat (8^n) (fun i => (actual k u n i:Rat)*f (digits 8 n i))

def scored (k : Nat) (E : Writer b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) (n : Nat) :=
  weighed k u n (fun w => eachCost k E out c (w++u))

theorem differing (p : 0<k) (a : Legal 8 u) (d : Legal 8 v) (l : u.length=v.length)
    {E : Writer b} (eq : atW E u=atW E v) (out : Report b)
    {c : Rat → Bool → Rat} (s : Separating c) (j : n<3*k)
    (thenX : (track (hard k) u).testBit n≠(track (hard k) v).testBit n) :
    (↑(total (8^n) (minMass k u v n)):Rat) ≤ scored k E out c u n+scored k E out c v n := by
  apply finite_pair
  intro i _
  obtain ⟨f,g⟩ := digits_ok (by decide :0<8) i n
  have z := exposed p a d f (by omega)
  rw [g] at z
  have op : lowX k (digits 8 n i++u)≠lowX k (digits 8 n i++v) := by
    intro e
    unfold lowX at e
    rw [e,Bool.xor_self] at z
    exact thenX (xor_false z.symm)
  let w := digits 8 n i
  let r := out (w++v).length (atW E (w++v))
  have t := Rat.mul_le_mul_of_nonneg_left (s.2 r _ _ op) (@Rat.natCast_nonneg (minMass k u v n i))
  rw [Rat.mul_one,Rat.mul_add] at t
  apply Rat.le_trans t
  dsimp only [eachCost]
  rw [sync eq l,show (digits 8 n i++u).length=(digits 8 n i++v).length by simp [l]]
  have e := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.min_le_left (actual k u n i) (actual k v n i))) (s.1 r (lowX k (w++u)))
  have y := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.min_le_right (actual k u n i) (actual k v n i))) (s.1 r (lowX k (w++v)))
  unfold minMass r w at *
  grind

end Nine

#print axioms Nine.abs_sep
#print axioms Nine.sq_sep
#print axioms Nine.differing
