import SeamSlopes
import SeamSelector

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X M D : Type} [Fintype X] [Fintype M]

abbrev Panel (I X : Type) := I × Option X

def badSet (A : Kernel I (X × Bool) D) (j : Panel I X) : Finset (X × Bool) :=
  univ.filter fun z => z.2 = if markFlag A j.1 j.2 z.1 then true else false

def flagAsk (A : Kernel I (X × Bool) D) (j : Panel I X) : Ask I X Bool :=
  (j.1,badSet A j)

def flagGap (A : Kernel I (X × Bool) D) (F : Channel Bool M) (e : ℝ) (g : M → Bool → ℝ)
    (j : Panel I X) :=
  difference A F e g (flagAsk A j)

theorem flag_diff (A : Kernel I (X × Bool) D) (F : Channel Bool M)
    (G : Channel M Bool) (e : ℝ) (j : Panel I X) :
    flagGap A F e G.p j = bitLines A F (probOne G) j - e := by
  simp only [flagGap,difference,flagAsk,event,delivered_redraw,badSet,← sum_sub_distrib,
    sum_filter,Fintype.sum_prod_type,bitLines,signedLine]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  by_cases g : markFlag A j.1 j.2 x
  · simp [g,redraw_delta]
  · simp [g,redraw_delta]

theorem flag_all (A : Kernel I (X × Bool) D) (F : Channel Bool M)
    (G : Channel M Bool) (h : LedgerSafe A F G) (e : ℝ) :
    (∀ i, variation (redraw A F G i) (A.p i) ≤ e) ↔ ∀ j, flagGap A F e G.p j ≤ 0 := by
  simp only [binary_variation,flag_diff,sub_nonpos]
  exact lines_exact _ _ _ ((bit_box A F G).mp h) e

theorem flag_closed (A : Kernel I (X × Bool) D) (F : Channel Bool M) (e : ℝ) :
    Continuous (flagGap A F e) := by
  apply continuous_pi
  intro j
  exact (continuous_apply (flagAsk A j)).comp (difference_continuous A F e)

variable [Fintype I]

theorem panel_exact (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i) (F : Channel Bool M)
    (e : ℝ) :
    ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔
    ∀ w : Panel I X → ℝ, (∀ j, 0 ≤ w j) → ∃ G : Channel M Bool, LedgerSafe A F G ∧
      ∑ j, w j * flagGap A F e G.p j ≤ 0 := by
  rw [price_iff A ok]
  let C := (flagGap A F e) '' (selector A F)
  have comp : IsCompact C := (selector_compact A F).image (flag_closed A F e)
  have seg (v) (hv : v ∈ C) (u) (hu : u ∈ C) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
      (fun j => v j+t*(u j-v j)) ∈ C := by
    obtain ⟨g,hg,rfl⟩ := hv
    obtain ⟨h,hh,rfl⟩ := hu
    exact ⟨_,selector_line A F hg hh t lo hi,funext fun j =>
      difference_line A F e g h t (flagAsk A j)⟩
  have eq : (∃ G : Channel M Bool, LedgerSafe A F G ∧ ∀ i, variation (redraw A F G i) (A.p i) ≤ e) ↔
      ∃ v ∈ C, ∀ j, v j ≤ 0 := by
    constructor
    · rintro ⟨G,hg,g⟩
      exact ⟨_,⟨G.p,(selector_iff _ _ _).mpr ⟨G,hg,rfl⟩,rfl⟩,(flag_all _ _ _ hg e).mp g⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,h⟩
      obtain ⟨G,hg,rfl⟩ := (selector_iff _ _ _).mp hv
      exact ⟨G,hg,(flag_all _ _ _ hg e).mpr h⟩
  rw [eq,one_weight C comp seg]
  constructor
  · intro h w nn
    obtain ⟨_,⟨v,hv,rfl⟩,g⟩ := h w nn
    obtain ⟨G,hg,rfl⟩ := (selector_iff _ _ _).mp hv
    exact ⟨G,hg,g⟩
  intro h w nn
  obtain ⟨G,hg,g⟩ := h w nn
  exact ⟨_,⟨G.p,(selector_iff _ _ _).mpr ⟨G,hg,rfl⟩,rfl⟩,g⟩

def flagWeights (A : Kernel I (X × Bool) D) (w : Panel I X → ℝ) (q : Ask I X Bool) :=
  ∑ j, if flagAsk A j = q then w j else 0

theorem flag_nonneg (A : Kernel I (X × Bool) D) (w : Panel I X → ℝ) (h : ∀ j, 0 ≤ w j) :
    ∀ q, 0 ≤ flagWeights A w q := by
  intro q
  apply sum_nonneg
  intro j _
  split
  · exact h _
  · exact le_rfl

theorem flag_total (A : Kernel I (X × Bool) D) (w : Panel I X → ℝ) :
    ∑ q, flagWeights A w q = ∑ j, w j := by
  unfold flagWeights
  rw [sum_comm]
  simp

theorem flag_sum (A : Kernel I (X × Bool) D) (w : Panel I X → ℝ) (P : I → X × Bool → ℝ) :
    weightedLoss (flagWeights A w) P = ∑ j, w j * event (P j.1) (badSet A j) := by
  unfold weightedLoss flagWeights
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (flagAsk A j)]
  · simp [flagAsk]
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

theorem flag_excess (A : Kernel I (X × Bool) D) (w : Panel I X → ℝ)
    (F : Channel Bool M) (G : Channel M Bool) (e : ℝ) :
    ∑ j, w j * flagGap A F e G.p j =
      weightedLoss (flagWeights A w) (redraw A F G) - weightedLoss (flagWeights A w) A.p -
        (∑ j, w j)*e := by
  simp only [flagGap,difference,flagAsk,delivered_redraw,flag_sum,mul_sub,sum_sub_distrib,
    ← sum_mul]

end Seam

#print axioms Seam.flag_diff
#print axioms Seam.flag_all
#print axioms Seam.flag_closed
#print axioms Seam.panel_exact
#print axioms Seam.flag_nonneg
#print axioms Seam.flag_total
#print axioms Seam.flag_sum
#print axioms Seam.flag_excess
