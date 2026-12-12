import CarrySharpList

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ} [NeZero n] {M : Type} [Fintype M] (A : WindowList)

def reviewRate (C : Pair Bool) := (1/3)/(1/3+max (A.fee C) 0)

theorem review_chance (C : Pair Bool) :
    0 < reviewRate A C ∧ reviewRate A C ≤ 1 := by
  have p : (0:ℝ) < 1/3+max (A.fee C) 0 := by linarith [le_max_right (A.fee C) 0]
  exact ⟨div_pos (by norm_num) p,(div_le_iff₀ p).mpr (by linarith [le_max_right (A.fee C) 0])⟩

/-- Independently score after both actions, with no feedback. -/
def reviewed (C : Pair Bool) (L : ℝ) :=
  value (toss (reviewRate A C) (review_chance A C).1.le (review_chance A C).2)
    (fun score => if score then L else 0)

theorem review_value (C : Pair Bool) (L : ℝ) :
    reviewed A C L = reviewRate A C*L := by
  simp [reviewed,value,toss_true]

theorem review_iff (C : Pair Bool) (k : A.accepts C) (u v : ℝ) :
    reviewed A C u - reviewed A C v ≤ 1/3 ↔ u-v ≤ target A C := by
  have p : 0 < target A C := by unfold target;linarith [A.funded C k]
  have w : reviewRate A C*target A C = 1/3 := by
    rw [reviewRate,max_eq_left (A.funded C k)]
    exact div_mul_cancel₀ _ p.ne'
  rw [review_value,review_value,← mul_sub,← w,mul_le_mul_iff_right₀ (review_chance A C).1]

def Reviewed (n : ℕ) [NeZero n] (menu : Pair Bool → Prop) (M : Type) [Fintype M] :=
  ∃ (F : Channel (Fin n) M) (G : Channel M (Fin n)) (w : Fin n → ℝ),
    Safe fare 0 F G ∧ ∀ (C : Pair Bool), menu C → Shared C →
      erasedOK (outputLaw (geometricRow n) F G) C w ∧
      ∀ f, UpperTest C f → ∀ K t, informedOK fare C K t →
        reviewed A C (erasedRisk (outputLaw (geometricRow n) F G) C w f) -
        reviewed A C (informedRisk (geometricRow n) C K t f) ≤ 1/3

theorem reviewed_iff (menu : Pair Bool → Prop) (sub : ∀ C, menu C → A.accepts C) :
    Reviewed A n menu M ↔ ReportBudget (geometricRow n) fare 0 menu (target A) M := by
  constructor
  · rintro ⟨F,G,w,h,r⟩
    refine ⟨F,G,w,h,fun C k u => ⟨(r C k u).1,?_⟩⟩
    exact fun f t K b y => (review_iff A C (sub C k) _ _).mp ((r C k u).2 f t K b y)
  rintro ⟨F,G,w,h,r⟩
  refine ⟨F,G,w,h,fun C k u => ⟨(r C k u).1,?_⟩⟩
  exact fun f t K b y => (review_iff A C (sub C k) _ _).mpr ((r C k u).2 f t K b y)

theorem reviewed_width : Reviewed A n A.accepts M ↔ listWidth A n ≤ Fintype.card M :=
  (reviewed_iff A A.accepts (fun _ => id)).trans (joint_width A)

theorem reviewed_single (C : Pair Bool) (h : A.accepts C) :
    Reviewed A n (fun D => D = C) M ↔ offerWidth A n C ≤ Fintype.card M :=
  (reviewed_iff A _ (fun D k => (show D = C from k).symm ▸ h)).trans (single_width A h)

theorem reviewed_ratio (all : ∀ C, A.accepts C → Reviewed A n (fun D => D = C) M) :
    2*listWidth A n < 3*Fintype.card M :=
  common_ratio A _ (fun C h => (reviewed_single A C h).mp (all C h))

/-- One common absolute threshold. For each k at least two the
integer bound is attained with just two hidden binary laws. -/
theorem sharp_reviewed (k : ℕ) [NeZero (2*k)] (a : 2 ≤ k) (M : Type) [Fintype M] :
    let A := sharpList (2*k) k
    (∀ C, A.accepts C → (Reviewed A (2*k) (fun D => D = C) M ↔ k ≤ Fintype.card M)) ∧
      (Reviewed A (2*k) A.accepts M ↔ (3*k-1)/2 ≤ Fintype.card M) := by
  intro A
  constructor
  · intro C h
    rw [reviewed_single A C h,sharp_single k a C h]
  rw [reviewed_width,sharp_common k a]


end Carry

#print axioms Carry.review_chance
#print axioms Carry.review_value
#print axioms Carry.review_iff
#print axioms Carry.reviewed_iff
#print axioms Carry.reviewed_width
#print axioms Carry.reviewed_single
#print axioms Carry.reviewed_ratio
#print axioms Carry.sharp_reviewed
