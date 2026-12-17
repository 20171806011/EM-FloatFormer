import LegacyLaw
namespace Window
open Rolling Bridge Beacon

variable {k n b : Nat} {u v : Word}

def oldP (x : Bool) : Rat := if x then 3/8 else 1/8
def penaltyA (z : Rat) (x : Bool) := 4*(z-oldP x).abs
def penaltyB (z : Rat) (x : Bool) := 32*((z-oldP x)*(z-oldP x))

def Separating (c : Rat → Bool → Rat) :=
  (∀ r x, 0≤c r x) ∧ (∀ r x y, x≠y → 1≤c r x+c r y)

theorem penaltyA_sep : Separating penaltyA := by
  constructor
  · exact fun _ _ => Rat.mul_nonneg (by decide) Rat.abs_nonneg
  · intro r x y h
    unfold penaltyA
    have a (t : Rat) : t≤t.abs ∧ -t≤t.abs := by
      rcases @Rat.le_total t 0 with u|u
      · rw [Rat.abs_of_nonpos u];grind
      · rw [Rat.abs_of_nonneg u];grind
    have e := a (r-oldP x)
    have f := a (r-oldP y)
    cases x <;> cases y <;> simp [oldP] at * <;> grind

theorem positive_sq (z : Rat) : 0≤z*z := by
  rcases @Rat.le_total z 0 with u|u
  · have t := Rat.mul_nonneg (show 0≤-z by grind) (show 0≤-z by grind)
    grind
  · exact Rat.mul_nonneg u u

theorem penaltyB_sep : Separating penaltyB := by
  constructor
  · exact fun _ _ => Rat.mul_nonneg (by decide) (positive_sq _)
  · intro r x y h
    unfold penaltyB
    have p := positive_sq (r-1/4)
    cases x <;> cases y <;> simp [oldP] at * <;> grind

theorem finite_pair (n : Nat) (p : Nat → Nat) (q s : Nat → Rat)
    (a : ∀ i, i<n → (p i : Rat)≤q i+s i) :
    (total n p : Rat) ≤ addRat n q+addRat n s := by
  induction n with
  | zero => simp [total,addRat];decide +kernel
  | succ n ih =>
    have f := ih (fun i l => a i (by omega))
    have z := a n (by omega)
    rw [total,Rat.natCast_add,addRat,addRat]
    grind

def oneTerm (k : Nat) (E : Encoder b) (out : Report b) (c : Rat → Bool → Rat) (u w : Word) :=
  (weight48 k u w : Rat)*c (out (w++u).length (run E (w++u))) ((track (hard k) (w++u)).testBit 0)

def hitTime (k : Nat) (E : Encoder b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) (n : Nat) :=
  addRat (8^n) (fun i => oneTerm k E out c u (digits 8 n i))

theorem disagree (p : 0<k) (a : Legal 8 u) (d : Legal 8 v) (l : u.length=v.length)
    {E : Encoder b} (eq : run E u=run E v) (out : Report b)
    {c : Rat → Bool → Rat} (s : Separating c) (j : n<3*k)
    (before : ∀ i, i<n → (track (hard k) u).testBit i=(track (hard k) v).testBit i)
    (thenX : (track (hard k) u).testBit n≠(track (hard k) v).testBit n) :
    (↑((36:Nat)^n) : Rat) ≤ hitTime k E out c u n+hitTime k E out c v n := by
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr (legacy_overlap p a d (by omega : n≤3*k) before))
  apply finite_pair
  intro i _
  obtain ⟨f,g⟩ := digits_ok (by decide :0<8) i n
  have z := exposed p a d f (by omega)
  rw [g] at z
  have op : (track (hard k) (digits 8 n i++u)).testBit 0≠
      (track (hard k) (digits 8 n i++v)).testBit 0 := by
    intro e
    rw [e,Bool.xor_self] at z
    exact thenX (xor_false z.symm)
  let w := digits 8 n i
  let r := out (w++v).length (run E (w++v))
  have t := Rat.mul_le_mul_of_nonneg_left (s.2 r _ _ op) (@Rat.natCast_nonneg (shared k u v w))
  rw [Rat.mul_one,Rat.mul_add] at t
  apply Rat.le_trans t
  dsimp only [oneTerm]
  rw [run_sync eq l,show (digits 8 n i++u).length=(digits 8 n i++v).length by simp [l]]
  have e := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (minorized k u v w).1)
    (s.1 r ((track (hard k) (w++u)).testBit 0))
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (minorized k u v w).2)
    (s.1 r ((track (hard k) (w++v)).testBit 0))
  unfold r w at *
  grind

end Window

#print axioms Window.penaltyA_sep
#print axioms Window.positive_sq
#print axioms Window.penaltyB_sep
#print axioms Window.finite_pair
#print axioms Window.disagree
