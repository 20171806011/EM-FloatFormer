import SeamCompression
import SeamContext

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I X R M S D : Type} [Fintype X] [Fintype R] [Fintype M] [Fintype S]

/-- A row-only operation never reads or changes the latent physical mark. -/
def rowOnly (X D : Type) [Fintype X] (F : Channel R M) : Kernel (X × R) (X × M) D where
  p a b := if a.1 = b.1 then F.p a.2 b.2 else 0
  nn a b := by
    split
    · exact F.nn _ _
    · exact le_rfl
  norm a := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [F.rows]
  ok _ := True
  loss _ := 0
  peak _ _ _ := 0
  empty _ _ _ _ := rfl

omit [Fintype R] in
theorem row_pos (F : Channel R M) (a : X × R) (b : X × M) :
    0 < (rowOnly X D F).p a b ↔ a.1 = b.1 ∧ 0 < F.p a.2 b.2 := by
  by_cases h : a.1 = b.1 <;> simp [rowOnly,h]

omit [Fintype R] in
theorem row_mix (X D : Type) [Fintype X] (F : Channel R M) (G : Channel M S) :
    rowOnly X D F ⋄ rowOnly X D G = rowOnly X D (mix F G) := by
  apply kernel_ext
  · rintro ⟨x,r⟩ ⟨y,s⟩
    simp only [serial,rowOnly,Fintype.sum_prod_type,ite_mul,zero_mul,mul_ite,mul_zero]
    rw [sum_comm]
    by_cases h : x = y <;> simp [h,mix]
  · intro i
    simp [serial,rowOnly]
  · intro i
    simp [serial,rowOnly]
  · intro i j d h
    obtain ⟨m,_,_,e⟩ := peak_witness (rowOnly X D F) (rowOnly X D G) d h
    rw [e]
    rfl

theorem row_action (A : Kernel I (X × R) D) (F : Channel R M) (i : I) (x : X) (m : M) :
    (A ⋄ rowOnly X D F).p i (x,m) = ∑ r, A.p i (x,r) * F.p r m := by
  simp only [serial,rowOnly,Fintype.sum_prod_type,mul_ite,mul_zero]
  rw [sum_comm]
  simp

theorem row_bounds (A : Kernel I (X × R) D) (F : Channel R M)
    (i : I) (x : X) (m : M) (d : D) (b : ℕ) :
    (A ⋄ rowOnly X D F).peak i (x,m) d ≤ b ↔
      ∀ r, 0 < A.p i (x,r) → 0 < F.p r m → A.peak i (x,r) d ≤ b := by
  rw [peak_bound]
  constructor
  · intro h r hr hm
    exact h (x,r) hr ((row_pos F _ _).mpr ⟨rfl,hm⟩)
  · rintro h ⟨y,r⟩ hr hm
    obtain ⟨e,hf⟩ := (row_pos F _ _).mp hm
    change y = x at e
    subst y
    exact h r hr hf

def strictGate (R D : Type) [Fintype R] : Gate R D where
  allow := {wire R D}
  unit := rfl
  compose := by
    intro f hf g hg
    change f = wire R D at hf
    change g = wire R D at hg
    rw [hf,hg,after_wire]
    exact rfl

theorem strict_accepts (U : Set (Kernel R S D)) : Accepts (strictGate R D) U := by
  intro f hf u hu
  change f = wire R D at hf
  rw [hf,before_wire]
  exact hu

theorem strict_iff (S T : Set (Kernel I R D)) :
    Replaces (strictGate R D) S T ↔ Covers S T := by
  constructor
  · intro h t ht
    obtain ⟨s,hs,f,hf,g⟩ := h t ht
    change f = wire R D at hf
    rw [hf,after_wire] at g
    exact ⟨s,hs,g⟩
  · intro h t ht
    obtain ⟨s,hs,g⟩ := h t ht
    exact ⟨s,hs,_,(strictGate R D).unit,by rw [after_wire];exact g⟩

variable [Fintype I]

def Live (A : Kernel I (X × R) D) : Prop :=
  ∀ r, 0 < ∑ v : I × X, A.p v.1 (v.2,r)

def marks (A : Kernel I (X × R) D) (h : Live A) : Plate (I × X) R D where
  k v r := A.p v.1 (v.2,r)
  nn _ _ := A.nn _ _
  live := h
  c v r d := A.peak v.1 (v.2,r) d
  empty _ _ d := A.empty _ _ d

theorem row_refines (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (T : Channel R R) : Refines (A ⋄ rowOnly X D T) A ↔ Recovers (marks A h) T := by
  constructor
  · intro g
    constructor
    · rintro ⟨i,x⟩ s
      exact (row_action A T i x s).symm.trans ((g i (ha i)).2.2.1 (x,s))
    · rintro ⟨i,x⟩ r s hr ht d
      exact (row_bounds A T i x s d _).mp ((g i (ha i)).2.2.2 (x,s) d) r hr ht
  · rintro ⟨hp,hc⟩ i hi
    refine ⟨⟨hi,fun _ _ => trivial⟩,?_,?_,?_⟩
    · simp [serial,rowOnly]
    · rintro ⟨x,s⟩
      rw [row_action]
      exact hp (i,x) s
    · rintro ⟨x,s⟩ d
      exact (row_bounds A T i x s d _).mpr (fun r hr hs => hc (i,x) r s hr hs d)

/-- Exactly one code symbol crosses the cut. G acts on that symbol alone.
The restored symbol is an argument to the next operation, never an extra persistent wire. -/
def decoded (A : Kernel I (X × R) D) (F : Channel R M) (dec : Set (Channel M R)) :
    Set (Kernel I (X × R) D) :=
  {P | ∃ G ∈ dec, (A ⋄ rowOnly X D F) ⋄ rowOnly X D G = P}

def Preserves (A : Kernel I (X × R) D) (F : Channel R M) (dec : Set (Channel M R)) : Prop :=
  Contextual (strictGate (X × R) D) (decoded A F dec) {A}

theorem preserves_iff (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (F : Channel R M) (dec : Set (Channel M R)) :
    Preserves A F dec ↔ ∃ G ∈ dec, Recovers (marks A h) (mix F G) := by
  rw [Preserves,contextual_iff,strict_iff]
  constructor
  · intro g
    obtain ⟨_,⟨G,hG,rfl⟩,e⟩ := g A rfl
    rw [serial_assoc,row_mix] at e
    exact ⟨G,hG,(row_refines A ha h _).mp e⟩
  · rintro ⟨G,hG,e⟩ t ht
    change t = A at ht
    refine ⟨_,⟨G,hG,rfl⟩,?_⟩
    rw [ht,serial_assoc,row_mix]
    exact (row_refines A ha h _).mpr e

theorem causal_cells (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (F : Channel R M) (b : R) :
    Preserves A F Set.univ ↔ PureCells (marks A h) F := by
  rw [preserves_iff A ha h]
  simpa only [Set.mem_univ,true_and] using compression_iff (marks A h) F b

theorem causal_width (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (M : Type) [Fintype M] (b : R) :
    (∃ F : Channel R M, Preserves A F Set.univ) ↔ width (marks A h) ≤ Fintype.card M := by
  rw [← width_iff (marks A h) M b]
  exact exists_congr fun F => by rw [preserves_iff A ha h F]; simp

theorem causal_permissions (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (E : R → M → Prop) (b : R) :
    (∃ F : Channel R M, Permitted E F ∧ Preserves A F Set.univ) ↔
      ∃ f : R → M, (∀ r, E r (f r)) ∧ Separates (marks A h) f := by
  rw [← permitted_iff (marks A h) E b]
  exact exists_congr fun F => by rw [preserves_iff A ha h F]; simp

theorem causal_deterministic (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (M : Type) [Fintype M] (b : R) :
    (∃ F : Channel R M, Preserves A F (Set.range deterministic)) ↔
      Fintype.card R ≤ Fintype.card M := by
  rw [← deterministic_decoder_width (marks A h) M b]
  apply exists_congr
  intro F
  rw [preserves_iff A ha h]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,e⟩
    exact ⟨g,e⟩
  · rintro ⟨g,e⟩
    exact ⟨_,⟨g,rfl⟩,e⟩

end Seam

#print axioms Seam.row_pos
#print axioms Seam.row_mix
#print axioms Seam.row_action
#print axioms Seam.row_bounds
#print axioms Seam.strict_accepts
#print axioms Seam.strict_iff
#print axioms Seam.row_refines
#print axioms Seam.preserves_iff
#print axioms Seam.causal_cells
#print axioms Seam.causal_width
#print axioms Seam.causal_permissions
#print axioms Seam.causal_deterministic
