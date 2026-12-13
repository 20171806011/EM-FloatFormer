import CarryTwoAlways

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- Public tag in a mathematical test pair, with no added observation
or permission in a physical decoder. -/
def fairUnion (p : Law I) (q : Law J) : Law (I ⊕ J) where
  p := Sum.elim (fun i => (1/2)*p.p i) (fun j => (1/2)*q.p j)
  nn i := by
    cases i with
    | inl i => exact mul_nonneg (by norm_num) (p.nn i)
    | inr j => exact mul_nonneg (by norm_num) (q.nn j)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← mul_sum,p.total,q.total]
    norm_num

def fairTest (A : Pair I) (B : Pair J) : Pair (I ⊕ J) :=
  ⟨fairUnion A.left B.left,fairUnion A.right B.right⟩

theorem union_shared {A : Pair I} {B : Pair J} (v : Shared A) (w : Shared B) :
    Shared (fairTest A B) := by
  intro i h
  cases i with
  | inl i =>
    change 0 < 1/2*A.left.p i at h
    exact mul_pos (by norm_num) (v _ (by linarith))
  | inr j =>
    change 0 < 1/2*B.left.p j at h
    exact mul_pos (by norm_num) (w _ (by linarith))

theorem union_tail (A : Pair I) (B : Pair J) (x y : ℝ) :
    tail (fairTest A B) x y = (1/2)*tail A x y + (1/2)*tail B x y := by
  rw [tail,Fintype.sum_sum_type]
  simp only [fairTest,fairUnion,Sum.elim_inl,Sum.elim_inr,tail,mul_sum,
    mul_left_comm x (1/2),mul_left_comm y (1/2),← mul_sub,
    pp_mul (by norm_num : (0:ℝ) ≤ 1/2)]

theorem union_fixed (A : Pair I) (B : Pair J) (C : Pair K) :
    fixed (fairTest A B) C = (1/2)*fixed A C + (1/2)*fixed B C := by
  rw [fixed_swap,fixed_swap A,fixed_swap B]
  simp only [fixed,union_tail,sum_add_distrib,← mul_sum]

def advantage (A : Pair I) (C : Pair K) := fixed A C-fixed halfMirror C

theorem union_ceiling {A : Pair I} {B : Pair J} {C : Pair K}
    (v : Shared A) (w : Shared B) (s : Shared C) {d : ℝ} (n : 0 ≤ d)
    (x : deficit A (1/2)+deficit B (1/2) ≤ d)
    (y : deficit (flipPair A) (1/2)+deficit (flipPair B) (1/2) ≤ d)
    (z : deficit A (1/2)+deficit B (1/2)+deficit (flipPair A) (1/2)+
      deficit (flipPair B) (1/2) ≤ (3/2)*d) :
    advantage A C + advantage B C ≤ d := by
  let D := fairTest A B
  have r : ContextBound (fun _ : Unit => D) halfMirror (d/2) := by
    apply (mirror_margin _ (show (0:ℝ)<1/2 by norm_num) (by norm_num)
      (union_shared v w) (by linarith : 0 ≤ d/2)).mpr
    have ax : deficit D (1/2) = (1/2)*deficit A (1/2)+(1/2)*deficit B (1/2) :=
      union_tail (flipPair A) (flipPair B) _ _
    have ay : deficit (flipPair D) (1/2) =
        (1/2)*deficit (flipPair A) (1/2)+(1/2)*deficit (flipPair B) (1/2) :=
      union_tail A B _ _
    unfold D at ax ay
    rw [ax,ay]
    constructor
    · linarith only [x]
    constructor
    · linarith only [y]
    linarith only [z]
  have h : fixed C D ≤ fixed C halfMirror + d/2 := by
    simpa only [limit,end_step,fixed] using
      r K Bool C s (fun _ => ()) (fun _ => .stop) (fun _ => trivial)
  unfold D at h
  rw [fixed_swap,fixed_swap C halfMirror,union_fixed] at h
  unfold advantage
  linarith only [h]

end Carry

#print axioms Carry.union_shared
#print axioms Carry.union_tail
#print axioms Carry.union_fixed
#print axioms Carry.union_ceiling
