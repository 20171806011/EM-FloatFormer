import CarryProxy

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M T : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {q p : T → Law I} {c : T → I → ℝ} {b : T → ℝ} {C : T → Law I → Prop}

def LateReader (q : T → Law I) (c : T → I → ℝ) (b : T → ℝ)
    (C : T → Law I → Prop) (M : Type) [Fintype M] :=
  ∃ (F : Channel I M) (G : T → Channel M I),
    ∀ t, Safe (c t) (b t) F (G t) ∧ C t (outputLaw (q t) F (G t))

def LateExact (q p : T → Law I) (c : T → I → ℝ) (b : T → ℝ)
    (M : Type) [Fintype M] :=
  ∃ (f : I → M) (G : T → Channel M I),
    ∀ t, Safe (c t) (b t) (pureLaw ∘ f) (G t) ∧
      outputLaw (q t) (pureLaw ∘ f) (G t) = p t

theorem late_needed [Nonempty T] (o : ∀ t, Monotone (c t))
    (floor : ∀ t, FloorLaw (C t) (q t) (p t)) (a : LateReader q c b C M) :
    ∃ h : M → I, ∀ t, Hits (q t) (p t) (c t) (b t) h := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  obtain ⟨F,G,g⟩ := a
  obtain ⟨h,u⟩ := threshold_names F (q t₀)
  refine ⟨h,fun t i d => ?_⟩
  have r := (floor t).least _ (g t).2 i
  obtain ⟨x,k,y,v,w⟩ := last_sender (q t) (follow F (G t)) i (d.trans_le r)
  obtain ⟨m,l,z⟩ := (mix_pos _ _ _).mp w
  obtain ⟨e,f⟩ := u x m l
  exact ⟨m,((g t).1 _ _ _ f z).trans (add_le_add (o t v) (le_refl _)),
    r.trans (k.trans (cdf_mono _ e))⟩

theorem late_create [Nonempty T] (o : ∀ t, Monotone (c t))
    (full : ∀ t i, 0 < (q t).p i) {h : M → I}
    (a : ∀ t, Hits (q t) (p t) (c t) (b t) h) : LateExact q p c b M := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  obtain ⟨f,w⟩ := choose_ceiling (full t₀) (a t₀)
  choose G k using fun t => ceiling_reader (o t) (full t) (a t) w
  exact ⟨f,G,k⟩

omit [LinearOrder I] in
theorem late_accept (good : ∀ t, C t (p t)) (g : LateExact q p c b M) :
    LateReader q c b C M := by
  obtain ⟨f,G,k⟩ := g
  exact ⟨pureLaw ∘ f,G,fun t => ⟨(k t).1,(k t).2.symm ▸ good t⟩⟩

theorem late_iff [Nonempty T] (o : ∀ t, Monotone (c t))
    (full : ∀ t i, 0 < (q t).p i)
    (floor : ∀ t, FloorLaw (C t) (q t) (p t)) :
    LateReader q c b C M ↔ ∃ h : M → I, ∀ t, Hits (q t) (p t) (c t) (b t) h :=
  ⟨late_needed o floor,fun ⟨_,a⟩ =>
    late_accept (fun t => (floor t).meets) (late_create o full a)⟩

def Collection (q p : T → Law I) (c : T → I → ℝ) (b : T → ℝ) :=
  (univ : Finset (Finset I)).filter
    (fun B => ∃ (t : T) (i : I), 0 < cdf (p t) i ∧ band (q t) (p t) (c t) (b t) i = B)

def Stabs (U : Finset (Finset I)) (h : M → I) :=
  ∀ B ∈ U, ∃ m, h m ∈ B

omit [Fintype M] in
theorem stabs_iff {h : M → I} :
    Stabs (Collection q p c b) h ↔ ∀ t, Hits (q t) (p t) (c t) (b t) h := by
  constructor
  · intro g t i w
    obtain ⟨m,u⟩ := g _ (mem_filter.mpr ⟨mem_univ _,t,i,w,rfl⟩)
    exact ⟨m,in_band.mp u⟩
  · intro k B v
    obtain ⟨t,i,w,rfl⟩ := (mem_filter.mp v).2
    obtain ⟨m,u⟩ := k t i w
    exact ⟨m,in_band.mpr u⟩

end Carry

#print axioms Carry.late_needed
#print axioms Carry.late_create
#print axioms Carry.late_accept
#print axioms Carry.late_iff
#print axioms Carry.stabs_iff
