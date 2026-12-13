import Mathlib.Data.Nat.Sqrt
import CoinBinomial

noncomputable section
namespace Needle

variable {T h g A i j : ℕ}

def Near (p : Bool) (T A k : ℕ) :=
  4*k < center p*T + A ∧ center p*T < 4*k + A

/-- The two typical count windows are disjoint even after reduction modulo g. -/
theorem disjoint_residues (l : T ≤ g*(2*h+1)) (u : g*(2*h+1) ≤ T+(2*h+1))
    (b : A+(2*h+1) ≤ g) (y : Near false T A i) (z : Near true T A j) :
    i % g ≠ j % g := by
  norm_num [Near,center] at y z
  intro e
  have ci := Nat.mod_add_div i g
  have cj := Nat.mod_add_div j g
  by_cases k : j/g ≤ i/g + h
  · have q := Nat.mul_le_mul_left g k
    rw [Nat.mul_add] at q
    rw [show g*(2*h+1) = 2*(g*h)+g by ring] at u
    omega
  have q := Nat.mul_le_mul_left g (show i/g + (h+1) ≤ j/g by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at q
  rw [show g*(2*h+1) = 2*(g*h)+g by ring] at l
  omega

theorem far_cost {p : Bool} (a : ¬Near p T A i) :
    (A:ℝ)^2 ≤ dev p T i ^ 2 := by
  unfold Near at a
  unfold dev
  rcases le_total (4*i + A) (center p*T) with v|v
  · have q : 4*(i:ℝ)+A ≤ (center p:ℝ)*T := by exact_mod_cast v
    have f : (0:ℝ) ≤ A := by positivity
    nlinarith
  by_cases e : center p*T = 4*i+A
  · have q : (center p:ℝ)*T = 4*(i:ℝ)+A := by exact_mod_cast e
    rw [q]
    exact le_of_eq (by ring)
  have q : (center p:ℝ)*T+A ≤ 4*(i:ℝ) := by
    exact_mod_cast (show center p*T+A ≤ 4*i by omega)
  have f : (0:ℝ) ≤ A := by positivity
  nlinarith

def scale (T : ℕ) := Nat.sqrt T + 1

theorem scale_bounds (T : ℕ) : (scale T - 1)^2 ≤ T ∧ T < (scale T)^2 := by
  simp only [scale,Nat.add_sub_cancel]
  exact ⟨Nat.sqrt_le' T,Nat.lt_succ_sqrt' T⟩

theorem modulus (T : ℕ) (a : 20 ≤ scale T) :
    ∃ g : ℕ, 0 < g ∧ g ≤ 20*scale T ∧
      ∀ i j, Near false T (5*scale T) i → Near true T (5*scale T) j → i % g ≠ j % g := by
  let u := scale T
  let h := u/20
  let r := 2*h+1
  let g := T/r+1
  have k : 0 < r := by unfold r;omega
  have b := Nat.mod_add_div T r
  have e := Nat.mod_lt T k
  have l : T ≤ g*r := by unfold g;rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (T/r)];omega
  have y : g*r ≤ T+r := by unfold g;rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (T/r)];omega
  have i : 20 ≤ u := a
  have ns : 20*r ≤ 3*u := by unfold r h;omega
  have nl : u ≤ 20*r := by unfold r h;omega
  have c : T < u^2 := (scale_bounds T).2
  have m : (u-1)^2 ≤ T := (scale_bounds T).1
  have p : (5*u+r)*r ≤ T := by
    have j := Nat.mul_le_mul ns ns
    have w := Nat.mul_le_mul_left u ns
    have q : u-1+1 = u := by omega
    have d : 20 ≤ u-1+1 := by omega
    have f := Nat.mul_le_mul_left (u-1) d
    nlinarith [show (u-1+1)^2 = u^2 by rw [q]]
  have t : 5*u+r ≤ g := le_of_mul_le_mul_right (p.trans l) k
  have j : g ≤ 20*u := by
    have q : (g-1)*r ≤ T := by unfold g;rw [Nat.add_sub_cancel,Nat.mul_comm];omega
    have nn := Nat.mul_le_mul_left u nl
    have f : 0 < g := Nat.succ_pos _
    by_contra! n
    have v := Nat.mul_le_mul_right r (show 20*u ≤ g-1 by omega)
    nlinarith
  exact ⟨g,Nat.succ_pos _,j,fun _ _ => disjoint_residues (h := h) l y t⟩

end Needle

#print axioms Needle.disjoint_residues
#print axioms Needle.far_cost
#print axioms Needle.scale_bounds
#print axioms Needle.modulus
