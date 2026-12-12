import SeamMinimax

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X R M D : Type} [Fintype I] [Fintype X] [Fintype R] [Fintype M]

/-- Select service s by seeing either r or one transmitted symbol m.
Conditional permissions and tariffs are measured by the environment. -/
def Offered (A : Kernel I (X × R) D) (B : Channel R R) :=
  ∀ r s, 0 < B.p r s → ∀ i x, 0 < A.p i (x,r) →
    0 < A.p i (x,s) ∧ ∀ d, A.peak i (x,r) d ≤ A.peak i (x,s) d

def BidOK (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) :=
  ∀ i x r m s, 0 < A.p i (x,r) → 0 < F.p r m → 0 < G.p m s →
    0 < A.p i (x,s) ∧
    ∀ d, A.peak i (x,r) d + (ceiling A d - A.peak i (x,s) d) ≤ ceiling A d

theorem bid_safe (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) :
    BidOK A F G ↔ LedgerSafe A F G := by
  constructor
  · intro b m s hs r hr i x hx
    obtain ⟨p,h⟩ := b i x r m s hx hr hs
    refine ⟨p,?_⟩
    intro d
    have hd := h d
    have le := ceiling_leaves_room A i (x,s) d
    omega
  · intro h i x r m s hx hr hs
    obtain ⟨p,g⟩ := h m s hs r hr i x hx
    refine ⟨p,?_⟩
    intro d
    have le := ceiling_leaves_room A i (x,s) d
    have hd := g d
    omega

omit [Fintype I] in
theorem legal_mix (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R)
    (B : Channel R R) (hg : LedgerSafe A F G) (hb : Offered A B) :
    LedgerSafe A F (mix G B) := by
  intro m s hs r hr i x hp
  obtain ⟨t,ht,hb'⟩ := (mix_pos G B m s).mp hs
  obtain ⟨p,le⟩ := hg m t ht r hr i x hp
  obtain ⟨q,ge⟩ := hb t s hb' i x p
  exact ⟨q,fun d => (le d).trans (ge d)⟩

omit [Fintype I] in
theorem service_after (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R)
    (B : Channel R R) (i : I) :
    redraw A F (mix G B) i =
      ((A ⋄ rowOnly X D (mix F G)) ⋄ rowOnly X D B).p i := by
  rw [← redraw_eq]
  simp only [← row_mix,serial_assoc]

def weightedLoss (w : Ask I X R → ℝ) (P : I → X × R → ℝ) :=
  ∑ j, w j * event (P j.1) j.2

def BayesTests (A : Kernel I (X × R) D) (F : Channel R M) (e : ℝ) :=
  ∀ w : Ask I X R → ℝ, (∀ j, 0 ≤ w j) →
    ∀ B : Channel R R, Offered A B → ∃ G : Channel M R, BidOK A F G ∧
      weightedLoss w (redraw A F G) ≤
        weightedLoss w (A ⋄ rowOnly X D B).p + (∑ j, w j)*e

theorem weighted_test (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R)
    (e : ℝ) (w : Ask I X R → ℝ) :
    ∑ j, w j * difference A F e G.p j =
      weightedLoss w (redraw A F G) - weightedLoss w A.p - (∑ j, w j)*e := by
  simp only [difference,delivered_redraw,weightedLoss,mul_sub,sum_sub_distrib,← sum_mul]

theorem weighted_upper (w : Ask I X R → ℝ) (nn : ∀ j, 0 ≤ w j)
    (P Q : I → X × R → ℝ) (e : ℝ) (h : ∀ i, variation (P i) (Q i) ≤ e) :
    weightedLoss w P ≤ weightedLoss w Q + (∑ j, w j)*e := by
  unfold weightedLoss
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (nn j)
  exact sub_le_iff_le_add'.mp ((event_le_variation _ _ _).trans (h _))

/-- A single scalar hidden assessment per problem. The query can change the
strategy, while the private writer F and the physical tariff table remain fixed. -/
theorem bayes_complete (A : Kernel I (X × R) D) (ok : ∀ i, A.ok i)
    (F : Channel R M) (e : ℝ) :
    BayesTests A F e ↔
      ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} e := by
  rw [price_iff A ok]
  constructor
  · intro tests
    apply (minimax_decoder A F e).mpr
    intro w nn
    have identity : Offered A (deterministic id) := by
      intro r s hs i x p
      have eq : r = s := (deterministic_pos _ _ _).mp hs
      subst s
      exact ⟨p,fun _ => le_rfl⟩
    obtain ⟨G,hg,le⟩ := tests w nn _ identity
    refine ⟨G,(bid_safe _ _ _).mp hg,?_⟩
    rw [row_wire,after_wire] at le
    rw [weighted_test]
    linarith
  · rintro ⟨G,hg,hv⟩ w nn B hb
    refine ⟨mix G B,(bid_safe _ _ _).mpr (legal_mix _ _ _ _ hg hb),?_⟩
    apply weighted_upper _ nn
    intro i
    rw [service_after]
    apply le_trans (variation_contract _ _ _ _)
    rw [redraw_eq]
    exact hv i

end Seam

#print axioms Seam.bid_safe
#print axioms Seam.legal_mix
#print axioms Seam.service_after
#print axioms Seam.weighted_test
#print axioms Seam.weighted_upper
#print axioms Seam.bayes_complete
