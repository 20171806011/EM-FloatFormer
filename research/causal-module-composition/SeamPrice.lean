import SeamBridge
import SeamVariation

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I X R M D : Type} [Fintype X] [Fintype R] [Fintype M]

theorem row_wire (X R D : Type) [Fintype X] [Fintype R] :
    rowOnly X D (deterministic (id : R → R)) = wire (X × R) D := by
  apply kernel_ext
  · rintro ⟨x,r⟩ ⟨y,s⟩
    by_cases h : x = y <;> simp [rowOnly,wire,deterministic,h]
  · exact fun _ => Iff.rfl
  · exact fun _ => rfl
  · exact fun _ _ _ _ => rfl

/-- Free first-row stochastic recoding. No output of this operation may modify X. -/
def freeGate (X R D : Type) [Fintype X] [Fintype R] : Gate (X × R) D where
  allow := Set.range (rowOnly X D : Channel R R → Kernel (X × R) (X × R) D)
  unit := ⟨_,row_wire X R D⟩
  compose := by
    rintro _ ⟨F,rfl⟩ _ ⟨G,rfl⟩
    exact ⟨mix F G,(row_mix _ _ _ _).symm⟩

theorem free_noloss : ∀ U ∈ (freeGate X R D).allow, NoLoss U := by
  rintro _ ⟨F,rfl⟩ _
  rfl

theorem can_copy_code (A : Kernel I (X × R) D) (F : Channel R M) :
    Replaces (freeGate X R D) {A} (decoded A F Set.univ) := by
  rintro _ ⟨G,_,rfl⟩
  refine ⟨A,rfl,_,⟨mix F G,rfl⟩,?_⟩
  rw [serial_assoc,row_mix]
  exact refines_refl _

theorem decode_closed (A : Kernel I (X × R) D) (F : Channel R M)
    (P : Kernel I (X × R) D) (hp : P ∈ decoded A F Set.univ)
    (U : Kernel (X × R) (X × R) D) (hu : U ∈ (freeGate X R D).allow) :
    P ⋄ U ∈ decoded A F Set.univ := by
  obtain ⟨G,_,rfl⟩ := hp
  obtain ⟨T,rfl⟩ := hu
  exact ⟨mix G T,Set.mem_univ _,by rw [serial_assoc (A ⋄ rowOnly X D F),row_mix]⟩

/-- The condition can be checked separately for each possible decoder output. -/
def Eligible (A : Kernel I (X × R) D) (F : Channel R M) (m : M) (s : R) : Prop :=
  ∀ r, 0 < F.p r m → ∀ i x, 0 < A.p i (x,r) →
    0 < A.p i (x,s) ∧ ∀ d, A.peak i (x,r) d ≤ A.peak i (x,s) d

def LedgerSafe (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) : Prop :=
  ∀ m s, 0 < G.p m s → Eligible A F m s

def redraw (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) (i : I) (z : X × R) : ℝ :=
  ∑ r, A.p i (z.1,r) * ∑ m, F.p r m * G.p m z.2

theorem redraw_eq (A : Kernel I (X × R) D) (F : Channel R M) (G : Channel M R) (i : I) :
    (A ⋄ rowOnly X D (mix F G)).p i = redraw A F G i := by
  funext z
  exact row_action A (mix F G) _ z.1 z.2

theorem margin_decoder (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i)
    (F : Channel R M) (G : Channel M R) (e : ℝ) :
    Margin (A ⋄ rowOnly X D (mix F G)) A e ↔
      LedgerSafe A F G ∧ ∀ i, variation (redraw A F G i) (A.p i) ≤ e := by
  have hz (i) : (A ⋄ rowOnly X D (mix F G)).loss i = A.loss i := by
    simp [serial,rowOnly]
  constructor
  · intro h
    constructor
    · intro m s hs r hr i x h₀
      have h₁ := (mix_pos F G r s).mpr ⟨m,hr,hs⟩
      have ht : 0 < (A ⋄ rowOnly X D (mix F G)).p i (x,s) :=
        (serial_pos _ _ _ _).mpr ⟨(x,r),h₀,(row_pos _ _ _).mpr ⟨rfl,h₁⟩⟩
      obtain ⟨p,c⟩ := (h i (ha i)).2.2 (x,s) ht
      exact ⟨p,fun d => (row_bounds A _ i x s d _).mp (c d) r h₀ h₁⟩
    · intro i
      have g := (h i (ha i)).2.1
      rw [hz,redraw_eq] at g
      exact le_of_add_le_add_left g
  · rintro ⟨hc,hv⟩ i hi
    refine ⟨⟨hi,fun _ _ => trivial⟩,?_,?_⟩
    · rw [hz,redraw_eq]
      exact add_le_add le_rfl (hv i)
    · rintro ⟨x,s⟩ hs
      have step (r : R) (h₀ : 0 < A.p i (x,r)) (h₁ : 0 < (mix F G).p r s) :
          0 < A.p i (x,s) ∧ ∀ d, A.peak i (x,r) d ≤ A.peak i (x,s) d := by
        obtain ⟨m,hr,hm⟩ := (mix_pos _ _ _ _).mp h₁
        exact hc m s hm r hr i x h₀
      obtain ⟨⟨y,r⟩,hr,ht⟩ := (serial_pos _ _ _ _).mp hs
      obtain ⟨he,hq⟩ := (row_pos _ _ _).mp ht
      change y = x at he
      subst y
      exact ⟨(step r hr hq).1,fun d =>
        (row_bounds _ _ _ _ _ _ _).mpr (fun a b c => (step a b c).2 d)⟩

variable [Fintype I]

def EquivalentAtCut (A : Kernel I (X × R) D) (F : Channel R M) : Prop :=
  ∀ (Z : Type) [Fintype Z] (U : Set (Kernel (X × R) Z D)), Accepts (freeGate X R D) U →
    ∀ u : Audit I Z D, Feasible (splice (decoded A F Set.univ) U) u ↔ Feasible (splice {A} U) u

theorem free_equivalent (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (F : Channel R M) (b : R) : EquivalentAtCut A F ↔ PureCells (marks A h) F := by
  rw [EquivalentAtCut,cut_exact,← causal_cells A ha h F b,Preserves,contextual_iff,strict_iff]
  constructor
  · rintro ⟨g,_⟩ t ht
    obtain ⟨s,hs,k,hk,r⟩ := g t ht
    exact ⟨_,decode_closed A F s hs k hk,r⟩
  · intro g
    refine ⟨?_,can_copy_code A F⟩
    intro t ht
    obtain ⟨s,hs,r⟩ := g t ht
    exact ⟨s,hs,_,(freeGate X R D).unit,by rw [after_wire];exact r⟩

theorem price_iff (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (F : Channel R M) (e : ℝ) :
    ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} e ↔
      ∃ G : Channel M R, LedgerSafe A F G ∧ ∀ i, variation (redraw A F G i) (A.p i) ≤ e := by
  rw [margin_iff _ free_noloss]
  constructor
  · intro h
    obtain ⟨s,hs,k,hk,r⟩ := h A rfl
    obtain ⟨G,_,hG⟩ := decode_closed A F s hs k hk
    rw [← hG,serial_assoc,row_mix] at r
    exact ⟨G,(margin_decoder A ha F G e).mp r⟩
  · rintro ⟨G,g⟩ t ht
    change t = A at ht
    refine ⟨_,⟨G,Set.mem_univ _,rfl⟩,_,(freeGate X R D).unit,?_⟩
    rw [ht,after_wire,serial_assoc,row_mix]
    exact (margin_decoder A ha F G e).mpr g

end Seam

#print axioms Seam.row_wire
#print axioms Seam.free_noloss
#print axioms Seam.can_copy_code
#print axioms Seam.decode_closed
#print axioms Seam.redraw_eq
#print axioms Seam.margin_decoder
#print axioms Seam.free_equivalent
#print axioms Seam.price_iff
