import LocalOverlap
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k n : Nat} {u v w : Word}

def lowX (k : Nat) (u : Word) := (track (hard k) u).testBit 0
def lowY (k : Nat) (u : Word) := (track (easy k) u).testBit 0

def common (k : Nat) (u v : Word) (a : Nat) :=
  if lowX k u=lowX k v then bridgeRow (lowX k u) (lowY k u) (lowY k v) a else 0

def bridgeMass (k : Nat) (u v : Word) : Word → Nat
  | [] => 1
  | a::w => bridgeMass k u v w * common k (w++u) (w++v) a

theorem single_bound (k : Nat) (u v : Word) {a : Nat} (x : a<8) :
    (common k u v a)^2 ≤ 1000^2 * channel k u a * channel k v a := by
  change _ ≤ 1000^2*units (lowX k u) (lowY k u) a*units (lowX k v) (lowY k v) a
  unfold common
  split
  next q => rw [←q];exact column_ceiling _ _ _ ⟨a,x⟩
  next _ => simp

theorem square_ceiling (k : Nat) (u v : Word) (a : Legal 8 w) :
    bridgeMass k u v w ^ 2 ≤ (1000^w.length)^2 * intensity k u w * intensity k v w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons i w ih =>
    rw [bridgeMass,Nat.mul_pow,List.length_cons,Nat.pow_succ 1000,Nat.mul_pow,
        intensity,intensity]
    exact Nat.le_trans (Nat.mul_le_mul (ih a.1) (single_bound k (w++u) (w++v) a.2))
      (Nat.le_of_eq (by ac_rfl))

theorem bridge_floor (p : 0<k) (a : Legal 8 u) (c : Legal 8 v) (l : n≤3*k)
    (z : ∀ i, i<n → (track (hard k) u).testBit i=(track (hard k) v).testBit i) :
    95520^n≤total (8^n) (fun i => bridgeMass k u v (digits 8 n i)) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have row (i : Nat) (_ : i<8^n) : bridgeMass k u v (digits 8 n i)*95520 ≤
        total 8 (fun j => bridgeMass k u v (digits 8 (n+1) (8*i+j))) := by
      obtain ⟨d,s⟩ := digits_ok (by decide :0<8) i n
      have e := exposed p a c d (by omega)
      rw [s,z n (by omega),Bool.xor_self] at e
      have eq (j : Nat) (h : j<8) :
          bridgeMass k u v (digits 8 (n+1) (8*i+j)) =
          bridgeMass k u v (digits 8 n i)*
            common k (digits 8 n i++u) (digits 8 n i++v) j := by
        rw [digits,Nat.mul_add_mod,Nat.mod_eq_of_lt h,
          Nat.mul_add_div (by decide :0<8),Nat.div_eq_of_lt h,Nat.add_zero,bridgeMass]
      rw [eq_sum eq,sum_scale]
      apply Nat.mul_le_mul_left
      have r : lowX k (digits 8 n i++u) = lowX k (digits 8 n i++v) := xor_false e
      unfold common
      simp only [ite_eq_left r]
      exact row_floor _ _ _
    have y := le_sum row
    rw [sum_right] at y
    rw [Nat.pow_succ 8,Nat.mul_comm _ 8,radix_sum,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega) (fun i h => z i (by omega)))) y

end Nine

#print axioms Nine.single_bound
#print axioms Nine.square_ceiling
#print axioms Nine.bridge_floor
