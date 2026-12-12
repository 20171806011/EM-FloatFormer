import CarryAtomLine

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] {c ρ d : ℝ} {a : Atomic c ρ} {A : Pair I}

theorem no_far_atom (g : ThreeBounds a A d) (h : d < deficit (flipPair A) c)
    (C : Pair J) (s : Shared C)
    (l : ∀ j, 0 < C.right.p j → C.left.p j/C.right.p j ≤ farPrice c ρ) :
    fixed A C ≤ fixed (mirror a.pos) C + d := by
  obtain ⟨k,b,e,m⟩ := three_line g h
  have bound (j : J) :
      localDiff A (mirror a.pos) C j ≤ k*C.left.p j + b*C.right.p j := by
    unfold localDiff
    rcases (C.right.nn j).eq_or_lt with y|y
    · have r := le_antisymm (le_of_not_gt fun v => (s j v).ne y) (C.left.nn j)
      rw [← y,r,null_difference,mul_zero,mul_zero,add_zero]
    rw [gap_scale _ _ y]
    have z := mul_le_mul_of_nonneg_left (m _ (l _ y)) y.le
    rw [mul_add,mul_left_comm _ k,mul_div_cancel₀ _ y.ne',mul_comm _ b] at z
    exact z
  have u := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [sum_diffs,sum_add_distrib,← mul_sum,← mul_sum,C.left.total,C.right.total,
    mul_one,mul_one,e] at u
  exact sub_le_iff_le_add'.mp u

theorem one_far_atom (g : ThreeBounds a A d) (h : d < deficit (flipPair A) c)
    (C : Pair J) (s : FloorProbe ρ C) (j : J) (v : 0 < C.right.p j)
    (l : farPrice c ρ ≤ C.left.p j/C.right.p j) :
    fixed A C ≤ fixed (mirror a.pos) C + d := by
  let Y := deficit (flipPair A) c
  let f := testGap A (mirror a.pos) (farPrice c ρ)
  have m := ceiling_gap A a.pos a.small.le (level_compare g h)
  have bound (i : J) : localDiff A (mirror a.pos) C i ≤ C.right.p i*Y := by
    unfold localDiff
    rcases (C.right.nn i).eq_or_lt with y|y
    · have r := le_antisymm (le_of_not_gt fun u => (s.1 i u).ne y) (C.left.nn i)
      rw [← y,r,null_difference,zero_mul]
    rw [gap_scale _ _ y]
    exact mul_le_mul_of_nonneg_left (m _) y.le
  have r : localDiff A (mirror a.pos) C j + ρ*(Y-f) ≤ C.right.p j*Y := by
    have u : f ≤ Y := m _
    have b : testGap A (mirror a.pos) (C.left.p j/C.right.p j) ≤ f :=
      gap_decreases A a.pos a.small.le (atom_bounds a).2.2.2.2 l
    rw [localDiff,gap_scale _ _ v]
    linarith only [mul_le_mul_of_nonneg_left b v.le,
      mul_le_mul_of_nonneg_right (s.2 j v) (sub_nonneg.mpr u)]
  have z := single_reserve _ _ j _ bound r
  rw [sum_diffs,← sum_mul,C.right.total,one_mul] at z
  have w : (1-ρ)*Y + ρ*f ≤ d := g.2.2
  linarith only [z,w]

theorem atomic_suffices (g : ThreeBounds a A d) (h : Shared A)
    (C : Pair J) (s : FloorProbe ρ C) :
    fixed A C ≤ fixed (mirror a.pos) C + d := by
  rcases lt_or_ge d (deficit (flipPair A) c) with y|y
  · by_cases e : ∃ j, 0 < C.right.p j ∧ farPrice c ρ ≤ C.left.p j/C.right.p j
    · obtain ⟨j,v,l⟩ := e
      exact one_far_atom g y C s j v l
    apply no_far_atom g y C s.1
    exact fun j v => le_of_not_ge fun u => e ⟨j,v,u⟩
  have b := (mirror_margin A a.pos a.small h ((deficit_nonneg _ _).trans g.1)).mpr
    ⟨g.1,y,g.2.1⟩
  rw [fixed_swap A C,fixed_swap (mirror _) C]
  simpa only [limit,end_step,fixed] using
    b J Bool C s.1 (fun _ => ()) (fun _ => .stop) (fun _ => trivial)

/-- Three binary experiments chosen before the source, fees, resource
allowance, and the program are known. Exact for any supported pair. -/
theorem atomic_iff (a : Atomic c ρ) (A : Pair I) (h : Shared A) (d : ℝ) :
    (∀ (J : Type) [Fintype J] (C : Pair J), FloorProbe ρ C →
      fixed A C ≤ fixed (mirror a.pos) C + d) ↔
    (∀ C, sampleThree a C → fixed A C ≤ fixed (mirror a.pos) C + d) := by
  constructor
  · exact fun u C g => u Bool C (probes_ready a C g)
  exact fun g _ _ C s => atomic_suffices ((price_three a A).mp g) h C s

end Carry

#print axioms Carry.no_far_atom
#print axioms Carry.one_far_atom
#print axioms Carry.atomic_suffices
#print axioms Carry.atomic_iff
