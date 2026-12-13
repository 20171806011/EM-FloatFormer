import HeavyMass
namespace Window
open Rolling Bridge Beacon

variable {k b : Nat} {c : Rat → Bool → Rat}

theorem below_sum (n : Nat) (f : Nat → Rat) (p : ∀ i, i<n → 0≤f i) :
    0≤addRat n f ∧ ∀ j, j<n → f j≤addRat n f := by
  induction n with
  | zero => exact ⟨by rw [addRat];decide,fun j h => False.elim (by omega)⟩
  | succ n ih =>
    have u := ih (fun i h => p i (by omega))
    have a := p n (by omega)
    rw [addRat]
    refine ⟨Rat.add_nonneg u.1 a,?_⟩
    intro j h
    by_cases t : j=n
    · rw [t];grind
    · have v := u.2 j (by omega)
      grind

def ticks (k : Nat) (E : Encoder b) (out : Report b) (c : Rat → Bool → Rat)
    (u : Word) (T j : Nat) := (↑((48:Nat)^(T-j)) : Rat)*hitTime k E out c u j

theorem positive_ticks (k : Nat) (E : Encoder b) (out : Report b) (s : Separating c)
    (u : Word) (T j : Nat) : 0≤ticks k E out c u T j := by
  apply Rat.mul_nonneg Rat.natCast_nonneg
  apply (below_sum _ _ _).1
  intro i _
  exact Rat.mul_nonneg Rat.natCast_nonneg (s.1 _ _)

def post (E : Encoder b) (out : Report b) (c : Rat → Bool → Rat) (u : Word) :=
  addRat 12 (ticks 4 E out c u 11)

theorem scale11 (j : Nat) (t : j<12) : 36^11 ≤ 48^(11-j)*36^j := by
  have b := Nat.mul_le_mul_right (36^j) (Nat.pow_le_pow_left (by decide :36≤48) (11-j))
  rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : j≤11)] at b
  exact b

theorem heavy_pay (E : Encoder b) (out : Report b) (s : Separating c) (u : Word) :
    (↑((hit (¬Light 4 E out c u)*36^11):Nat) : Rat) ≤ 2*post E out c u := by
  have a := below_sum 12 (ticks 4 E out c u 11)
    (fun i _ => positive_ticks 4 E out s u 11 i)
  unfold post
  by_cases t : Light 4 E out c u
  · rw [show hit (¬Light 4 E out c u)=0 by simp [hit,t],Nat.zero_mul]
    exact Rat.mul_nonneg (by decide) a.1
  · rw [hits t,Nat.one_mul]
    unfold Light at t
    obtain ⟨j,t⟩ := Classical.not_forall.mp t
    have x : j<12 := by exact Classical.byContradiction (fun m => t (fun y => False.elim (m y)))
    have d := Rat.not_lt.mp (fun h => t (fun _ => h))
    have q := Rat.mul_le_mul_of_nonneg_left d (@Rat.natCast_nonneg ((48:Nat)^(11-j)))
    have f := Rat.natCast_le_natCast.mpr (scale11 j x)
    rw [Rat.natCast_mul] at f
    have z := Rat.le_trans f q
    have y := a.2 j x
    rw [←Rat.mul_assoc,Rat.mul_comm _ (2:Rat),Rat.mul_assoc] at z
    exact Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left y (by decide))

end Window

#print axioms Window.below_sum
#print axioms Window.positive_ticks
#print axioms Window.scale11
#print axioms Window.heavy_pay
