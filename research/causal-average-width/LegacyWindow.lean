import HeavyTime
namespace Window
open Rolling Bridge Beacon

variable {b : Nat} {E : Encoder b} {c : Rat → Bool → Rat}

def bill (E : Encoder b) (out : Report b) (c : Rat → Bool → Rat) :=
  addRat 4 (ticks 4 E out c [] 15) +
  addRat (8^4) (fun i => (weight48 4 [] (digits 8 4 i):Rat)*post E out c (digits 8 4 i))

theorem add_pre {x y z : Rat} (a : 0≤x) (c : z≤2*y) : z≤2*(x+y) := by
  grind

theorem bill_floor (l : b≤12) (a : Admissible 8 E) (out : Report b) (s : Separating c) :
    (↑((1871424*36^11):Nat) : Rat) ≤ 2*bill E out c := by
  have pre := (below_sum 4 (ticks 4 E out c [] 15) (fun i _ => positive_ticks _ _ _ s _ _ i)).1
  have one (i : Nat) (_ : i<8^4) :
      (↑((hit (¬Light 4 E out c (digits 8 4 i))*weight48 4 [] (digits 8 4 i)*36^11):Nat) : Rat) ≤
        2*((weight48 4 [] (digits 8 4 i):Rat)*post E out c (digits 8 4 i)) := by
    rw [Nat.mul_comm (hit _),Nat.mul_assoc,Rat.natCast_mul,
      ←Rat.mul_assoc (2:Rat),Rat.mul_comm (2:Rat),Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (heavy_pay E out s _) Rat.natCast_nonneg
  have p := pay_sum _ _ _ one
  rw [sum_right] at p
  have f := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right (36^11) (heavy_mass l a out s))
  have t := Rat.le_trans f p
  exact add_pre pre t

theorem thresholds {x y : Rat}
    (s : (↑((1871424*36^11):Nat) : Rat)≤2*x) (t : (↑((1871424*36^11):Nat) : Rat)≤2*y) :
    (↑((16*4*48^15):Nat) : Rat) < 20480*x ∧ (↑((16*32*48^15):Nat) : Rat) < 655360*y := by
  grind

theorem legacy_endpoints (l : b≤12) (a : Admissible 8 E) (out : Report b) :
    (↑((16*4*48^15):Nat) : Rat) < 20480 * bill E out penaltyA ∧
    (↑((16*32*48^15):Nat) : Rat) < 655360 * bill E out penaltyB := by
  have x := bill_floor l a out penaltyA_sep
  have y := bill_floor l a out penaltyB_sep
  exact thresholds x y

end Window

#print axioms Window.add_pre
#print axioms Window.bill_floor
#print axioms Window.thresholds
#print axioms Window.legacy_endpoints
