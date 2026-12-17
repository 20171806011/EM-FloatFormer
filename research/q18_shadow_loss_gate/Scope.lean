import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Q18Loss

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def sqGap (alo ahi blo bhi : R) : R := max 0 (max (blo-ahi) (alo-bhi))

omit [IsStrictOrderedRing R] in
theorem gap_symm (alo ahi blo bhi : R) :
    sqGap alo ahi blo bhi=sqGap blo bhi alo ahi := by
  simp [sqGap,max_comm]

theorem positive_gap_overlap_iff (alo ahi blo bhi eta : R)
    (ha : alo≤ahi) (hb : blo≤bhi) (he : 0≤eta) :
    (∃ q : R, alo-eta≤q ∧ q≤ahi+eta ∧ blo-eta≤q ∧ q≤bhi+eta) ↔
      sqGap alo ahi blo bhi≤2*eta := by
  constructor
  · rintro ⟨q,a,b,c,d⟩
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · intro g
    unfold sqGap at g
    have h1 := le_trans (le_max_left (blo-ahi) (alo-bhi)) (le_trans (le_max_right _ _) g)
    have h2 := le_trans (le_max_right (blo-ahi) (alo-bhi)) (le_trans (le_max_right _ _) g)
    refine ⟨max (alo-eta) (blo-eta),le_max_left _ _,max_le (by linarith) (by linarith),
      le_max_right _ _,max_le (by linarith) (by linarith)⟩

theorem convex_square_endpoint (l u d x : R) (hl : l≤x) (hu : x≤u) :
    (x-d)^2≤max ((l-d)^2) ((u-d)^2) := by
  by_cases h : x≤d
  · apply le_trans _ (le_max_left _ _)
    nlinarith [mul_nonneg (show 0≤x-l by linarith) (show 0≤2*d-x-l by linarith)]
  · apply le_trans _ (le_max_right _ _)
    nlinarith [mul_nonneg (show 0≤u-x by linarith) (show 0≤u+x-2*d by linarith)]

def clamp (l u d : R) : R := min u (max l d)

omit [Field R] [IsStrictOrderedRing R] in
theorem clamp_inside (l u d : R) (h : l≤u) : l≤clamp l u d ∧ clamp l u d≤u := by
  exact ⟨le_min h (le_max_left _ _),min_le_left _ _⟩

theorem square_nearest (l u d x : R) (hl : l≤x) (hu : x≤u) :
    (clamp l u d-d)^2≤(x-d)^2 := by
  by_cases h0 : d≤l
  · rw [clamp,max_eq_left h0,min_eq_right (le_trans hl hu)]
    nlinarith [mul_nonneg (show 0≤x-l by linarith) (show 0≤x+l-2*d by linarith)]
  · by_cases h1 : u≤d
    · have hld : l≤d := le_of_not_ge h0
      rw [clamp,max_eq_right hld,min_eq_left h1]
      nlinarith [mul_nonneg (show 0≤u-x by linarith) (show 0≤2*d-x-u by linarith)]
    · rw [clamp,max_eq_right (le_of_not_ge h0),min_eq_right (le_of_not_ge h1),sub_self]
      simpa using (sq_nonneg (x-d))

/-- The signed residual scores behind the unsigned report, with isolated shadow offset d. -/
def bLo (l u d : R) : R := (clamp l u d-d)^2
def bHi (l u d : R) : R := max ((l-d)^2) ((u-d)^2)
def tLo (l d : R) : R := (l+d)^2
def tHi (u d : R) : R := (u+d)^2

theorem bandD_ordered (l u d : R) (h : l≤u) : bLo l u d ≤ bHi l u d := by
  exact le_trans (square_nearest l u d l le_rfl h) (le_max_left _ _)

theorem bandT_ordered (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    tLo l d≤tHi u d := by
  unfold tLo tHi
  nlinarith [mul_nonneg (show 0≤u-l by linarith) (show 0≤u+l+2*d by linarith)]

theorem ordered_zero_transfer_gap (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    sqGap (d^2) (d^2) (tLo l d) (tHi u d) = l^2+2*d*l := by
  have h0 : 0 ≤ tLo l d - d^2 := by
    unfold tLo
    nlinarith [mul_nonneg hl hd]
  have h1 := bandT_ordered l u d hl hd h
  unfold sqGap
  rw [max_eq_left (show d^2-tHi u d≤tLo l d-d^2 by linarith),max_eq_right h0]
  unfold tLo
  ring

theorem lower_device_at_most_low_transfer (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    bLo l u d≤tLo l d := by
  apply le_trans (square_nearest l u d l le_rfl h)
  unfold tLo
  nlinarith [mul_nonneg hl hd]

theorem sub_max_to_min (a b c : R) : a-max b c=min (a-b) (a-c) := by
  rcases le_total b c with h|h
  · rw [max_eq_right h,min_eq_right (by linarith)]
  · rw [max_eq_left h,min_eq_left (by linarith)]

theorem transfer_device_gap (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    sqGap (bLo l u d) (bHi l u d) (tLo l d) (tHi u d) =
      max 0 (min (4*d*l) ((l+u)*(2*d+l-u))) := by
  have a := lower_device_at_most_low_transfer l u d hl hd h
  have b := bandT_ordered l u d hl hd h
  have q : bLo l u d-tHi u d≤0 := by linarith
  have e : max 0 (max (tLo l d-bHi l u d) (bLo l u d-tHi u d))=
      max 0 (tLo l d-bHi l u d) := by
    apply le_antisymm
    · exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (q.trans (le_max_left _ _)))
    · exact max_le_max le_rfl (le_max_left _ _)
  rw [sqGap,e]
  have hv : tLo l d-bHi l u d=min (4*d*l) ((l+u)*(2*d+l-u)) := by
    unfold tLo bHi
    rw [sub_max_to_min]
    congr 1 <;> ring
  rw [hv]

def gain (t p : R) : R := 2*t*p-p*p

theorem transfer_odd_write (l a k : R) (hl : 0≤l) (ha : l≤a) :
    l^2*k^2≤gain (a*k) (l*k) := by
  unfold gain
  have h := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr ha)) (sq_nonneg k)
  nlinarith

theorem zero_residual_blocks_shared_patch (p : R) (hp : p≠0) : gain (0:R) p<0 := by
  unfold gain
  have h := sq_pos_of_ne_zero hp
  nlinarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem old_center_unchanged (p center : R) : center-p*0=center := by ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem old_curvature_unchanged (p x y z : R) :
    (x-p*(-1))-2*(y-p*0)+(z-p*1)=x-2*y+z := by ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem fresh_negative_scope_rows (a : R) :
    ((0:R),a,(-1:R)*a)=((0:R),a,-a) := by simp

#print axioms gap_symm
#print axioms positive_gap_overlap_iff
#print axioms convex_square_endpoint
#print axioms clamp_inside
#print axioms square_nearest
#print axioms bandD_ordered
#print axioms bandT_ordered
#print axioms ordered_zero_transfer_gap
#print axioms lower_device_at_most_low_transfer
#print axioms sub_max_to_min
#print axioms transfer_device_gap
#print axioms transfer_odd_write
#print axioms zero_residual_blocks_shared_patch
#print axioms old_center_unchanged
#print axioms old_curvature_unchanged
#print axioms fresh_negative_scope_rows
end Q18Loss
