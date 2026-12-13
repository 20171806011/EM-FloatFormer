import CarryHeadroom

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n G : ℕ} {κ e t d g w : ℝ}

structure Lattice (n G : ℕ) (κ e t d g w : ℝ) : Prop where
  pos : 0 < g
  cap : g ≤ G
  side : w*(1+n*d) ≤ 1+n*e-κ*(g-1)
  fit : ∀ h i : ℕ, (i:ℝ) ≤ n → (i:ℝ) ≤ h+n*t+1 → (i:ℝ) ≤ h+g

theorem lattice_of (p : Paid n κ e G) (a : 0 ≤ κ) (v : w ≤ 1)
    (b : 0 ≤ t) (s : 0 ≤ d) (c : 0 < w)
    (h : κ*t+w*d ≤ e) :
    Lattice n G κ e t d (min (G:ℝ) (n*t+1)) w := by
  have q := Nat.cast_pos (α := ℝ) |>.mpr p.pos
  have z := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have x := min_le_right (G:ℝ) (n*t+1)
  refine ⟨lt_min q (by positivity),min_le_left _ _,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left x a]
  intro i j u r
  rw [add_comm (i:ℝ),← sub_le_iff_le_add,le_min_iff]
  refine ⟨?_,by linarith⟩
  rcases p.cap.eq_or_lt with k|k
  · rw [k]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  by_contra! f
  have g : G+i < j := by
    exact_mod_cast (show (G:ℝ)+i < j by linarith)
  have e₁ : (G:ℝ)+i+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt g)
  have e₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg c.le s)
  linarith [mul_le_mul_of_nonneg_left (by linarith : (G:ℝ) ≤ n*t) a,p.last k]

def overrun (n G : ℕ) (g : ℝ) := (n:ℝ)/g - n/(G:ℝ)

theorem overrun_nonneg (u : Lattice n G κ e t d g w) : 0 ≤ overrun n G g :=
  sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) u.pos u.cap)

theorem compare_split [NeZero n] (p : Paid n κ e G) (a : 0 ≤ κ)
    (u : Lattice n G κ e t d g w) :
    G*w*(1+n*d) ≤ g*cushion n κ e G*(1+overrun n G g) := by
  have v := n_real n
  have q := Nat.cast_pos (α := ℝ) |>.mpr p.pos
  have x := u.pos
  have y : (G:ℝ) ≤ n := Nat.cast_le.mpr p.cap
  let L := 1+(n*e-κ*((G:ℝ)-1))
  have m : 0 ≤ L := by unfold L;linarith [p.buy]
  have k : 0 ≤ g*(1+overrun n G g)-G := by
    have z : g*(1+overrun n G g)-G = ((G:ℝ)-g)*(n-G)/(G:ℝ) := by
      unfold overrun
      field_simp
      ring
    rw [z]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr u.cap) (sub_nonneg.mpr y)) q.le
  have f : 0 ≤ κ*g*G*G/n := by positivity
  have h : g*cushion n κ e G*(1+overrun n G g) =
      G*(1+n*e-κ*(g-1)) + L*(g*(1+overrun n G g)-G) + κ*g*G*G/n := by
    unfold cushion overrun L
    field_simp
    ring
  rw [h]
  linarith [mul_nonneg m k,mul_le_mul_of_nonneg_left u.side q.le]

end Carry

#print axioms Carry.lattice_of
#print axioms Carry.overrun_nonneg
#print axioms Carry.compare_split
