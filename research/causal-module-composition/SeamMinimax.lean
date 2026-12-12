import SeamDual
import Mathlib.Analysis.Convex.StdSimplex

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {J : Type} [Fintype J]

def excess (v : J → ℝ) := ∑ j, (max (v j) 0)^2

theorem excess_continuous : Continuous (excess (J := J)) := by
  unfold excess
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).max continuous_const).pow _

theorem hinge_upper (x y t : ℝ) :
    (max (x + t*(y-x)) 0)^2 ≤
      (max x 0)^2 + 2*t*(max x 0 * (y-x)) + t^2*(y-x)^2 := by
  rw [show (max x 0)^2 + 2*t*(max x 0 * (y-x)) + t^2*(y-x)^2 =
    (max x 0 + t*(y-x))^2 by ring]
  rcases le_total (x+t*(y-x)) 0 with h|h
  · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_left h]
  exact pow_le_pow_left₀ h (add_le_add_left (le_max_left _ _) _) _

theorem quadratic_step {d q : ℝ} (nn : 0 ≤ q)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2*t*d + t^2*q) : 0 ≤ d := by
  by_contra! neg
  have up : 0 < q+1 := by linarith
  let t := min 1 (-d/(q+1))
  have pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr neg) up)
  have b : t*(q+1) ≤ -d := (le_div_iff₀ up).mp (min_le_right _ _)
  have down : 2*d+t*q < 0 := by linarith
  have bad := mul_neg_of_pos_of_neg pos down
  linarith [h t pos.le (min_le_left _ _)]

theorem tangent_sign (v u : J → ℝ)
    (minim : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → excess v ≤ excess (fun j => v j + t*(u j-v j))) :
    0 ≤ ∑ j, max (v j) 0 * (u j-v j) := by
  apply quadratic_step (q := ∑ j, (u j-v j)^2) (sum_nonneg fun _ _ => sq_nonneg _)
  intro t lo hi
  have le := (minim t lo hi).trans
    (sum_le_sum (s := univ) (fun j _ => hinge_upper (v j) (u j) t))
  simp only [sum_add_distrib,← mul_sum,excess] at le
  linarith

/-- One nonnegative weighting tests an entire finite list of inequalities.
Only the continuous law of ONE terminal action is mixed. -/
theorem one_weight (C : Set (J → ℝ)) (compact : IsCompact C)
    (closed : ∀ v ∈ C, ∀ u ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun j => v j+t*(u j-v j)) ∈ C) :
    (∃ v ∈ C, ∀ j, v j ≤ 0) ↔
      ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → ∃ u ∈ C, ∑ j, w j * u j ≤ 0 := by
  constructor
  · rintro ⟨v,hv,all⟩ w nn
    exact ⟨v,hv,sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (nn j) (all j)⟩
  intro tests
  obtain ⟨y,hy,_⟩ := tests (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨v,hv,mini⟩ := compact.exists_isMinOn ⟨y,hy⟩ excess_continuous.continuousOn
  let w := fun j => max (v j) 0
  obtain ⟨u,hu,bound⟩ := tests w (fun _ => le_max_right _ _)
  have sign := tangent_sign v u (fun t lo hi => mini (closed v hv u hu t lo hi))
  simp only [mul_sub,sum_sub_distrib] at sign
  have le : ∑ j, w j * v j ≤ 0 := (sub_nonneg.mp sign).trans bound
  have nn (j : J) : 0 ≤ w j * v j := by
    rcases le_total (v j) 0 with g|g
    · simp [w,max_eq_right g]
    exact mul_nonneg (le_max_right _ _) g
  refine ⟨v,hv,?_⟩
  intro j
  by_contra! pos
  have nonpos := (single_le_sum (fun k _ => nn k) (mem_univ j)).trans le
  exact not_le.mpr (mul_pos (pos.trans_le (le_max_left _ _)) pos) nonpos

variable {I X R M D : Type} [Fintype X] [Fintype R] [Fintype M]

def simplexRows (R : Type) [Fintype R] := {x : R → ℝ | (∀ s, 0 ≤ x s) ∧ ∑ s, x s = 1}

theorem compact_rows (R : Type) [Fintype R] : IsCompact (simplexRows R) := by
  have compact : IsCompact (Set.Icc (fun _ : R => (0:ℝ)) (fun _ => 1)) :=
    isCompact_Icc
  have closed : IsClosed {x : R → ℝ | ∑ s, x s = 1} :=
    isClosed_eq (continuous_finsetSum univ (fun s _ => continuous_apply s)) continuous_const
  have he : simplexRows R = Set.Icc (fun _ : R => (0:ℝ)) (fun _ => 1) ∩
      {x : R → ℝ | ∑ s, x s = 1} := by
    ext x
    constructor
    · rintro ⟨h,z⟩
      exact ⟨⟨h,fun s => (single_le_sum (fun i _ => h i) (mem_univ s)).trans z.le⟩,z⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [he]
  exact compact.inter_right closed

def selector (A : Kernel I (X × R) D) (F : Channel R M) : Set (M → R → ℝ) :=
  {g | (∀ m, g m ∈ simplexRows R) ∧ ∀ m s, ¬Eligible A F m s → g m s = 0}

theorem selector_compact (A : Kernel I (X × R) D) (F : Channel R M) :
    IsCompact (selector A F) := by
  have c : IsCompact {g : M → R → ℝ | ∀ m, g m ∈ simplexRows R} :=
    isCompact_pi_infinite fun _ => compact_rows _
  have eq : {g : M → R → ℝ | ∀ m s, ¬Eligible A F m s → g m s = 0} =
      ⋂ (m : M) (s : R) (_ : ¬Eligible A F m s), {g : M → R → ℝ | g m s = 0} := by
    ext g
    simp
  have h : IsClosed {g : M → R → ℝ | ∀ m s, ¬Eligible A F m s → g m s = 0} := by
    rw [eq]
    exact isClosed_iInter fun m => isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply s).comp (continuous_apply m)) continuous_const
  exact c.inter_right h

theorem selector_iff (A : Kernel I (X × R) D) (F : Channel R M) (g : M → R → ℝ) :
    g ∈ selector A F ↔ ∃ G : Channel M R, LedgerSafe A F G ∧ G.p = g := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨⟨g,fun m => (q m).1,fun m => (q m).2⟩,?_,rfl⟩
    intro m s pos
    by_contra bad
    exact (show 0 < g m s from pos).ne' (h m s bad)
  rintro ⟨G,h,rfl⟩
  exact ⟨fun m => ⟨G.nn m,G.rows m⟩,fun m s out =>
    le_antisymm (le_of_not_gt fun pos => out (h m s pos)) (G.nn _ _)⟩

theorem selector_line (A : Kernel I (X × R) D) (F : Channel R M)
    {g h : M → R → ℝ} (hg : g ∈ selector A F) (hh : h ∈ selector A F)
    (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (fun m s => g m s + t*(h m s-g m s)) ∈ selector A F := by
  constructor
  · intro m
    constructor
    · intro s
      have u := mul_nonneg (sub_nonneg.mpr hi) ((hg.1 m).1 s)
      have v := mul_nonneg lo ((hh.1 m).1 s)
      linarith
    · simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,(hg.1 m).2,(hh.1 m).2]
      ring
  intro m s bad
  simp [hg.2 m s bad,hh.2 m s bad]

abbrev Ask (I X R : Type) := I × Finset (X × R)

def difference (A : Kernel I (X × R) D) (F : Channel R M) (e : ℝ) (g : M → R → ℝ)
    (j : Ask I X R) :=
  event (delivered A F g j.1) j.2 - event (A.p j.1) j.2 - e

theorem difference_continuous (A : Kernel I (X × R) D) (F : Channel R M) (e : ℝ) :
    Continuous (difference A F e) := by
  apply continuous_pi
  intro j
  unfold difference event delivered
  apply Continuous.sub _ continuous_const
  apply Continuous.sub _ continuous_const
  exact continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun m _ =>
    continuous_const.mul ((continuous_apply z.2).comp (continuous_apply m))

theorem difference_line (A : Kernel I (X × R) D) (F : Channel R M) (e : ℝ)
    (g h : M → R → ℝ) (t : ℝ) (j : Ask I X R) :
    difference A F e (fun m s => g m s + t*(h m s - g m s)) j =
      difference A F e g j + t*(difference A F e h j - difference A F e g j) := by
  have eq (z : X × R) :
      delivered A F (fun m s => g m s + t*(h m s - g m s)) j.1 z =
      delivered A F g j.1 z + t*(delivered A F h j.1 z - delivered A F g j.1 z) := by
    unfold delivered
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [difference,event,eq,sum_add_distrib,← mul_sum,sum_sub_distrib]
  ring

variable [Fintype I]

theorem minimax_decoder (A : Kernel I (X × R) D) (F : Channel R M) (e : ℝ) :
    (∃ G : Channel M R, LedgerSafe A F G ∧ ∀ i, variation (redraw A F G i) (A.p i) ≤ e) ↔
    ∀ w : Ask I X R → ℝ, (∀ j, 0 ≤ w j) →
      ∃ G : Channel M R, LedgerSafe A F G ∧ ∑ j, w j * difference A F e G.p j ≤ 0 := by
  let C := (difference A F e) '' (selector A F)
  have comp : IsCompact C := (selector_compact A F).image (difference_continuous A F e)
  have seg (v) (hv : v ∈ C) (u) (hu : u ∈ C) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
      (fun j => v j+t*(u j-v j)) ∈ C := by
    obtain ⟨g,hg,rfl⟩ := hv
    obtain ⟨h,hh,rfl⟩ := hu
    exact ⟨_,selector_line A F hg hh t lo hi,funext (difference_line A F e g h t)⟩
  have eq : (∃ G : Channel M R, LedgerSafe A F G ∧ ∀ i, variation (redraw A F G i) (A.p i) ≤ e) ↔
      ∃ v ∈ C, ∀ j, v j ≤ 0 := by
    constructor
    · rintro ⟨G,hg,g⟩
      refine ⟨_,⟨G.p,(selector_iff _ _ _).mpr ⟨G,hg,rfl⟩,rfl⟩,?_⟩
      intro j
      rw [difference,delivered_redraw]
      exact sub_nonpos.mpr ((event_le_variation _ _ _).trans (g _))
    · rintro ⟨_,⟨v,hv,rfl⟩,h⟩
      obtain ⟨G,hg,rfl⟩ := (selector_iff _ _ _).mp hv
      refine ⟨G,hg,?_⟩
      intro i
      rw [variation_event]
      have z := h (i,plusSet (redraw A F G i) (A.p i))
      rw [difference,delivered_redraw] at z
      exact sub_nonpos.mp z
  rw [eq,one_weight C comp seg]
  constructor
  · intro h w nn
    obtain ⟨_,⟨v,hv,rfl⟩,g⟩ := h w nn
    obtain ⟨G,hg,rfl⟩ := (selector_iff _ _ _).mp hv
    exact ⟨G,hg,g⟩
  intro h w nn
  obtain ⟨G,hg,g⟩ := h w nn
  exact ⟨_,⟨G.p,(selector_iff _ _ _).mpr ⟨G,hg,rfl⟩,rfl⟩,g⟩

end Seam

#print axioms Seam.excess_continuous
#print axioms Seam.hinge_upper
#print axioms Seam.quadratic_step
#print axioms Seam.tangent_sign
#print axioms Seam.one_weight
#print axioms Seam.compact_rows
#print axioms Seam.selector_compact
#print axioms Seam.selector_iff
#print axioms Seam.selector_line
#print axioms Seam.difference_continuous
#print axioms Seam.difference_line
#print axioms Seam.minimax_decoder
