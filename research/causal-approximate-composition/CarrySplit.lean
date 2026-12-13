import CarryHeadroom

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n g G : ℕ} {κ e t d : ℝ}

def pickGap (n G : ℕ) := G-⌊(G:ℝ)*G/(2*n)⌋₊
def mainFee (n g : ℕ) := ((g:ℝ)-1)/n
def sideFee (κ e t : ℝ) := (e-κ*t)/2

structure Split (n G : ℕ) (κ e : ℝ) (g : ℕ) (t d : ℝ) : Prop where
  positive : 0 < g
  cap : g ≤ G
  extra : (n:ℝ)/g ≤ n/(G:ℝ)+1
  main : 0 ≤ t
  side : 0 ≤ d
  step : (g:ℝ) = n*t+1
  cost : κ*t+2*d ≤ e
  radius : cushion n κ e G ≤ 6*(1+n*d)

theorem split_budget [NeZero n] (p : Paid n κ e G) (a : 0 ≤ κ) (b : κ ≤ 1) :
    let g := pickGap n G
    let t := mainFee n g
    Split n G κ e g t (sideFee κ e t) := by
  intro g t
  have v := n_real n
  have w : (0:ℝ) < G := Nat.cast_pos.mpr p.pos
  have m : (G:ℝ) ≤ n := Nat.cast_le.mpr p.cap
  let y := ⌊(G:ℝ)*G/(2*n)⌋₊
  have f : (y:ℝ) ≤ (G:ℝ)*G/(2*n) := Nat.floor_le (by positivity)
  have u : (G:ℝ)*G/(2*n) < (y:ℝ)+1 := Nat.lt_floor_add_one _
  have f' := (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp f
  have h : 2*(y:ℝ) ≤ G := le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_left m w.le]) v
  have z : y < G := Nat.cast_lt (α := ℝ) |>.mp (by linarith)
  have r : 0 < g := Nat.sub_pos_of_lt z
  have j : (g:ℝ) = G-(y:ℝ) := Nat.cast_sub z.le
  have c : g ≤ G := Nat.sub_le _ _
  have o : (0:ℝ) < g := Nat.cast_pos.mpr r
  have e₁ : (g:ℝ) = n*t+1 := by
    unfold t mainFee
    field_simp
    ring
  have e₂ : 0 ≤ e-κ*t := by
    have u' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr c) a
    apply nonneg_of_mul_nonneg_right _ v
    linarith [p.buy,congrArg (κ * ·) e₁]
  refine ⟨r,c,?_,?_,div_nonneg e₂ (by norm_num),e₁,by unfold sideFee;linarith,?_⟩
  · have k : (G:ℝ) ≤ 2*g := by linarith
    have u' := mul_le_mul_of_nonneg_left k w.le
    field_simp
    linarith [congrArg ((n:ℝ) * ·) j]
  · apply nonneg_of_mul_nonneg_right _ v
    linarith [show (1:ℝ) ≤ g by exact_mod_cast r]
  · have g' : κ*G*G/n = 2*κ*((G:ℝ)*G/(2*n)) := by field_simp
    have k := mul_le_mul_of_nonneg_left u.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) a)
    have r' := mul_le_mul_of_nonneg_left e₂ v.le
    rw [cushion,g',sideFee]
    linarith [p.buy,congrArg (κ * ·) e₁,congrArg (κ * ·) j]

theorem split_offset {w u : ℝ} {s : ℕ} (a : 0 ≤ u) (b : u < 1) (c : w ≤ 1)
    (z : Offset u w s) (h : 0 < cushion n κ e G) (r : Split n G κ e g t d) :
    2*u^(shrinking u G (cushion n κ e G)+s)*g ≤ (1-u)*(1+n*d) := by
  have j : (0:ℝ) < G := Nat.cast_pos.mpr (r.positive.trans_le r.cap)
  have k := (shrink_min j h b).1
  have l := offset_upper a b c z
  have e' := Nat.cast_le (α := ℝ) |>.mpr r.cap
  have y := mul_le_mul_of_nonneg_left e' (pow_nonneg a (shrinking u G (cushion n κ e G)))
  have m := mul_le_mul_of_nonneg_right ((y.trans k).trans r.radius) (pow_nonneg a s)
  have v := mul_le_mul_of_nonneg_right l (show 0 ≤ 1+n*d from
    add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) r.side))
  rw [pow_add]
  linarith

end Carry

#print axioms Carry.split_budget
#print axioms Carry.split_offset
