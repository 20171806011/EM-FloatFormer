import SeamKernel

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I J K L D : Type} [Fintype J] [Fintype K] [Fintype L]

/-- The same marked law wherever the reference is safe, with smaller bills. -/
def Refines (A B : Kernel I J D) : Prop :=
  ∀ i, B.ok i → A.ok i ∧ A.loss i ≤ B.loss i ∧
    (∀ j, A.p i j = B.p i j) ∧ ∀ j d, A.peak i j d ≤ B.peak i j d

theorem refines_refl (A : Kernel I J D) : Refines A A :=
  fun _ h => ⟨h,le_rfl,fun _ => rfl,fun _ _ => le_rfl⟩

theorem refines_trans {A B C : Kernel I J D} (hab : Refines A B) (hbc : Refines B C) :
    Refines A C := by
  intro i hi
  obtain ⟨hb,e,p,c⟩ := hbc i hi
  obtain ⟨ha,f,q,d⟩ := hab i hb
  exact ⟨ha,f.trans e,fun j => (q j).trans (p j),fun j k => (d j k).trans (c j k)⟩

theorem refines_serial {A B : Kernel I J D} {C E : Kernel J K D}
    (h : Refines A B) (g : Refines C E) : Refines (A ⋄ C) (B ⋄ E) := by
  rintro i ⟨hb,he⟩
  obtain ⟨ha,hl,hp,hc⟩ := h i hb
  have after (j : J) (hj : 0 < B.p i j) := g j (he j hj)
  refine ⟨⟨ha,fun j hj => (after j ((hp j) ▸ hj)).1⟩, add_le_add hl ?_,?_,?_⟩
  · apply sum_le_sum
    intro j _
    rw [hp j]
    rcases (B.nn i j).eq_or_lt with hz | hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (after j hz).2.1 hz.le
  · intro k
    apply sum_congr rfl
    intro j _
    rw [hp j]
    rcases (B.nn i j).eq_or_lt with hz | hz
    · simp [← hz]
    rw [(after j hz).2.2.1 k]
  · intro k d
    apply (peak_bound A C i k d _).mpr
    intro j hj hk
    rw [hp j] at hj
    have hj' := after j hj
    rw [hj'.2.2.1 k] at hk
    exact (Nat.add_le_add (hc j d) (hj'.2.2.2 k d)).trans (peak_via B E d hj hk)

def splice (S : Set (Kernel I J D)) (T : Set (Kernel J K D)) : Set (Kernel I K D) :=
  {v | ∃ s ∈ S, ∃ t ∈ T, s ⋄ t = v}

def Covers (S T : Set (Kernel I J D)) : Prop :=
  ∀ t ∈ T, ∃ s ∈ S, Refines s t

theorem covers_trans {S T U : Set (Kernel I J D)} (h : Covers S T) (g : Covers T U) :
    Covers S U := by
  intro u hu
  obtain ⟨t,ht,h₀⟩ := g u hu
  obtain ⟨s,hs,h₁⟩ := h t ht
  exact ⟨s,hs,refines_trans h₁ h₀⟩

theorem covers_splice {S T : Set (Kernel I J D)} {U V : Set (Kernel J K D)}
    (h : Covers S T) (g : Covers U V) : Covers (splice S U) (splice T V) := by
  rintro _ ⟨t,ht,v,hv,rfl⟩
  obtain ⟨s,hs,hst⟩ := h t ht
  obtain ⟨u,hu,huv⟩ := g v hv
  exact ⟨s ⋄ u,⟨s,hs,u,hu,rfl⟩,refines_serial hst huv⟩

theorem splice_assoc (S : Set (Kernel I J D)) (T : Set (Kernel J K D)) (U : Set (Kernel K L D)) :
    splice (splice S T) U = splice S (splice T U) := by
  ext v
  constructor
  · rintro ⟨_,⟨s,hs,t,ht,rfl⟩,u,hu,rfl⟩
    exact ⟨s,hs,t ⋄ u,⟨t,ht,u,hu,rfl⟩,(serial_assoc s t u).symm⟩
  · rintro ⟨s,hs,_,⟨t,ht,u,hu,rfl⟩,rfl⟩
    exact ⟨s ⋄ t,⟨s,hs,t,ht,rfl⟩,u,hu,serial_assoc s t u⟩

/-- Legal boundary adapters, with an explicit closure requirement. -/
structure Gate (J D : Type) [Fintype J] where
  allow : Set (Kernel J J D)
  unit : wire J D ∈ allow
  compose : ∀ g ∈ allow, ∀ h ∈ allow, g ⋄ h ∈ allow

def Accepts (H : Gate J D) (T : Set (Kernel J K D)) : Prop :=
  ∀ g ∈ H.allow, ∀ t ∈ T, g ⋄ t ∈ T

def Replaces (H : Gate J D) (S T : Set (Kernel I J D)) : Prop :=
  ∀ t ∈ T, ∃ s ∈ S, ∃ h ∈ H.allow, Refines (s ⋄ h) t

theorem replaces_refl (H : Gate J D) (S : Set (Kernel I J D)) : Replaces H S S := by
  intro s hs
  exact ⟨s,hs,wire J D,H.unit,by rw [after_wire]; exact refines_refl _⟩

theorem replaces_trans {H : Gate J D} {S T U : Set (Kernel I J D)}
    (h : Replaces H S T) (g : Replaces H T U) : Replaces H S U := by
  intro u hu
  obtain ⟨t,ht,b,hb,h₀⟩ := g u hu
  obtain ⟨s,hs,a,ha,h₁⟩ := h t ht
  refine ⟨s,hs,a ⋄ b,H.compose a ha b hb,?_⟩
  rw [← serial_assoc]
  exact refines_trans (refines_serial h₁ (refines_refl b)) h₀

theorem accepts_own (H : Gate J D) : Accepts H H.allow := H.compose

theorem replace_tail {H : Gate J D} {S T : Set (Kernel I J D)} {U : Set (Kernel J K D)}
    (h : Replaces H S T) (g : Accepts H U) : Covers (splice S U) (splice T U) := by
  rintro _ ⟨t,ht,u,hu,rfl⟩
  obtain ⟨s,hs,a,ha,h₀⟩ := h t ht
  refine ⟨s ⋄ (a ⋄ u),⟨s,hs,_,g a ha u hu,rfl⟩,?_⟩
  rw [← serial_assoc]
  exact refines_serial h₀ (refines_refl u)

theorem replace_chain {H : Gate J D} {F : Gate K D} {S T : Set (Kernel I J D)}
    {U V : Set (Kernel J K D)} (h : Replaces H S T) (g : Replaces F U V)
    (a : Accepts H U) : Replaces F (splice S U) (splice T V) := by
  rintro _ ⟨t,ht,v,hv,rfl⟩
  obtain ⟨s,hs,b,hb,h₀⟩ := h t ht
  obtain ⟨u,hu,c,hc,h₁⟩ := g v hv
  refine ⟨s ⋄ (b ⋄ u),⟨s,hs,_,a b hb u hu,rfl⟩,c,hc,?_⟩
  rw [← serial_assoc s b u,serial_assoc]
  exact refines_serial h₀ h₁

end Seam

#print axioms Seam.refines_refl
#print axioms Seam.refines_trans
#print axioms Seam.refines_serial
#print axioms Seam.covers_trans
#print axioms Seam.covers_splice
#print axioms Seam.splice_assoc
#print axioms Seam.replaces_refl
#print axioms Seam.replaces_trans
#print axioms Seam.accepts_own
#print axioms Seam.replace_tail
#print axioms Seam.replace_chain
