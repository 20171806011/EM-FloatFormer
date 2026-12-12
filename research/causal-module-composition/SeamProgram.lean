import SeamBridge
import SeamPath

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {X Y A G Ω D : Type} [Fintype X] [Fintype A] [Fintype Ω]

/-- A setting is common to all rows. The menu can impose additional sharing restrictions.
Each command can include a contingent map from a fresh receipt to a writable cell. -/
structure Stage (X Y A G Ω D : Type) [Fintype A] [Fintype Ω] where
  view : X → Y
  menu : G → Channel Y A → Prop
  world : G → A → Paths X X D Ω

abbrev Choice (Y A G : Type) [Fintype A] := G × Channel Y A

def takeStep (t : Stage X Y A G Ω D) (c : Choice Y A G) :
    Paths X X D (A × Ω) where
  w x z := c.2.p (t.view x) z.1 * (t.world c.1 z.1).w x z.2
  nn x z := mul_nonneg (c.2.nn _ _) ((t.world c.1 z.1).nn _ _)
  norm x := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Paths.norm,mul_one,Channel.rows]
  out x z := (t.world c.1 z.1).out x z.2
  legal x z := (t.world c.1 z.1).legal x z.2
  pay x z := (t.world c.1 z.1).pay x z.2
  use x z := (t.world c.1 z.1).use x z.2

omit [Fintype X] in
theorem action_support (t : Stage X Y A G Ω D) (c : Choice Y A G) (x : X) (a : A) (o : Ω) :
    0 < (takeStep t c).w x (a,o) ↔
      0 < c.2.p (t.view x) a ∧ 0 < (t.world c.1 a).w x o :=
  nonneg_product (c.2.nn _ _) ((t.world c.1 a).nn _ _)

theorem step_safe (t : Stage X Y A G Ω D) (c : Choice Y A G) (x : X) :
    (summarize (takeStep t c)).ok x ↔
      ∀ a, 0 < c.2.p (t.view x) a → (summarize (t.world c.1 a)).ok x := by
  constructor
  · intro h a ha o ho
    exact h (a,o) ((action_support t c _ _ _).mpr ⟨ha,ho⟩)
  · rintro h ⟨a,o⟩ g
    obtain ⟨ha,ho⟩ := (action_support t c _ _ _).mp g
    exact h a ha o ho

theorem step_probability (t : Stage X Y A G Ω D) (c : Choice Y A G) (x x' : X) :
    (summarize (takeStep t c)).p x x' =
      ∑ a, c.2.p (t.view x) a * (summarize (t.world c.1 a)).p x x' := by
  simp only [summarize,marked,takeStep,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]

theorem step_loss (t : Stage X Y A G Ω D) (c : Choice Y A G) (x : X) :
    (summarize (takeStep t c)).loss x =
      ∑ a, c.2.p (t.view x) a * (summarize (t.world c.1 a)).loss x := by
  simp only [summarize,takeStep,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem step_peak (t : Stage X Y A G Ω D) (c : Choice Y A G) (x x' : X) (d : D) (b : ℕ) :
    (summarize (takeStep t c)).peak x x' d ≤ b ↔
      ∀ a, 0 < c.2.p (t.view x) a → (summarize (t.world c.1 a)).peak x x' d ≤ b := by
  simp only [summarize,Finset.sup_le_iff,fibre_mem]
  constructor
  · intro h a ha o ho
    exact h (a,o) ⟨(action_support t c _ _ _).mpr ⟨ha,ho.1⟩,ho.2⟩
  · rintro h ⟨a,o⟩ ⟨hs,e⟩
    obtain ⟨ha,ho⟩ := (action_support t c _ _ _).mp hs
    exact h a ha o ⟨ho,e⟩

def halt (X D : Type) : Paths X X D Unit where
  w _ _ := 1
  nn _ _ := by norm_num
  norm _ := by simp
  out x _ := x
  legal _ _ := True
  pay _ _ := 0
  use _ _ _ := 0

theorem halt_wire (X D : Type) [Fintype X] : summarize (halt X D) = wire X D := by
  apply kernel_ext
  · intro i j
    simp [halt,summarize,marked,wire]
  · intro i
    simp [halt,summarize,wire]
  · intro i
    simp [halt,summarize,wire]
  · intro i j d h
    obtain ⟨u,_,_,e⟩ := path_witness (halt X D) d h
    rw [e]
    rfl

abbrev Run (Y A G : Type) [Fintype A] := ℕ → Choice Y A G
abbrev Trials (A Ω : Type) : ℕ → Type := Nat.rec Unit (fun _ T => (A × Ω) × T)

instance trialsFinite (A Ω : Type) [Fintype A] [Fintype Ω] (n : ℕ) : Fintype (Trials A Ω n) :=
  Nat.rec (motive := fun n => Fintype (Trials A Ω n)) (inferInstanceAs (Fintype Unit))
    (fun _ v => @instFintypeProd _ _ inferInstance v) n

def permittedRun : List (Stage X Y A G Ω D) → Run Y A G → Prop
  | [], _ => True
  | t :: ts, f => t.menu (f 0).1 (f 0).2 ∧ permittedRun ts (fun n => f (n+1))

def unroll : (ts : List (Stage X Y A G Ω D)) → Run Y A G →
    Paths X X D (Trials A Ω ts.length)
  | [], _ => halt X D
  | t :: ts, f => execute (takeStep t (f 0)) (unroll ts (fun n => f (n+1)))

def realizable (ts : List (Stage X Y A G Ω D)) : Set (Kernel X X D) :=
  {a | ∃ f, permittedRun ts f ∧ summarize (unroll ts f) = a}

def localSet (t : Stage X Y A G Ω D) : Set (Kernel X X D) :=
  {a | ∃ c : Choice Y A G, t.menu c.1 c.2 ∧ summarize (takeStep t c) = a}

def prependChoice (c : Choice Y A G) (f : Run Y A G) : Run Y A G
  | 0 => c
  | n+1 => f n

theorem head_tail (t : Stage X Y A G Ω D) (ts : List (Stage X Y A G Ω D)) :
    realizable (t :: ts) = splice (localSet t) (realizable ts) := by
  ext a
  constructor
  · rintro ⟨f,h,rfl⟩
    rw [permittedRun] at h
    refine ⟨_,⟨f 0,h.1,rfl⟩,_,⟨fun n => f (n+1),h.2,rfl⟩,?_⟩
    rw [unroll,summarize_execute]
  · rintro ⟨_,⟨c,hc,rfl⟩,_,⟨f,hf,rfl⟩,rfl⟩
    refine ⟨prependChoice c f,?_,?_⟩
    · exact ⟨hc,hf⟩
    · rw [unroll,summarize_execute]
      rfl

theorem no_steps (dummy : Choice Y A G) :
    realizable ([] : List (Stage X Y A G Ω D)) = {wire X D} := by
  ext a
  constructor
  · rintro ⟨f,_,rfl⟩
    change summarize (halt X D) = _
    exact halt_wire _ _
  · intro ha
    change a = wire X D at ha
    exact ⟨fun _ => dummy, trivial,(halt_wire _ _).trans ha.symm⟩

def frontier (trim : Set (Kernel X X D) → Set (Kernel X X D)) :
    List (Stage X Y A G Ω D) → Set (Kernel X X D)
  | [] => {wire X D}
  | t :: ts => trim (splice (localSet t) (frontier trim ts))

theorem full_program (dummy : Choice Y A G) (ts : List (Stage X Y A G Ω D)) :
    frontier id ts = realizable ts := by
  induction ts with
  | nil => exact (no_steps dummy).symm
  | cons t ts ih => rw [frontier,head_tail,ih]; rfl

def CorrectTrim (trim : Set (Kernel X X D) → Set (Kernel X X D)) : Prop :=
  ∀ S, trim S ⊆ S ∧ Covers (trim S) S

theorem cover_refl (S : Set (Kernel X X D)) : Covers S S :=
  fun s hs => ⟨s,hs,refines_refl s⟩

theorem reduced_program (dummy : Choice Y A G)
    {trim : Set (Kernel X X D) → Set (Kernel X X D)} (h : CorrectTrim trim)
    (ts : List (Stage X Y A G Ω D)) :
    frontier trim ts ⊆ realizable ts ∧ Covers (frontier trim ts) (realizable ts) := by
  induction ts with
  | nil =>
    rw [frontier,no_steps dummy]
    exact ⟨Set.Subset.rfl,cover_refl _⟩
  | cons t ts ih =>
    rw [frontier,head_tail]
    obtain ⟨sub,cov⟩ := h (splice (localSet t) (frontier trim ts))
    refine ⟨?_,covers_trans cov (covers_splice (cover_refl _) ih.2)⟩
    intro a ha
    obtain ⟨x,hx,y,hy,rfl⟩ := sub ha
    exact ⟨x,hx,y,ih.1 hy,rfl⟩

/-- Exact threshold region after safe pruning. The witness is a legal sequence of common
row policies, evaluated on its full product of physical branches. -/
theorem exact_program (dummy : Choice Y A G)
    {trim : Set (Kernel X X D) → Set (Kernel X X D)} (h : CorrectTrim trim)
    (ts : List (Stage X Y A G Ω D)) (u : Audit X X D) :
    Feasible (frontier trim ts) u ↔
      ∃ f, permittedRun ts f ∧ Passes (summarize (unroll ts f)) u := by
  obtain ⟨sub,cov⟩ := reduced_program dummy h ts
  constructor
  · rintro ⟨a,ha,hu⟩
    obtain ⟨f,hf,rfl⟩ := sub ha
    exact ⟨f,hf,hu⟩
  · rintro ⟨f,hf,hu⟩
    exact cover_pass cov ⟨_,⟨f,hf,rfl⟩,hu⟩

theorem discard_one {a b : Kernel X X D} {S : Set (Kernel X X D)}
    (ha : a ∈ S) (ne : a ≠ b) (h : Refines a b) :
    (S \ {b}) ⊆ S ∧ Covers (S \ {b}) S := by
  refine ⟨fun _ h' => h'.1,?_⟩
  intro t ht
  by_cases e : t = b
  · subst t
    exact ⟨a,⟨ha,ne⟩,h⟩
  exact ⟨t,⟨ht,e⟩,refines_refl _⟩

theorem discard_adapted {H : Gate X D} {a b : Kernel X X D} {S : Set (Kernel X X D)}
    {g : Kernel X X D} (ha : a ∈ S) (ne : a ≠ b) (hg : g ∈ H.allow)
    (h : Refines (a ⋄ g) b) : Replaces H (S \ {b}) S := by
  intro t ht
  by_cases e : t = b
  · subst t
    exact ⟨a,⟨ha,ne⟩,g,hg,h⟩
  exact ⟨t,⟨ht,e⟩,_,H.unit,by rw [after_wire];exact refines_refl _⟩

end Seam

#print axioms Seam.action_support
#print axioms Seam.step_safe
#print axioms Seam.step_probability
#print axioms Seam.step_loss
#print axioms Seam.step_peak
#print axioms Seam.halt_wire
#print axioms Seam.head_tail
#print axioms Seam.no_steps
#print axioms Seam.full_program
#print axioms Seam.cover_refl
#print axioms Seam.reduced_program
#print axioms Seam.exact_program
#print axioms Seam.discard_one
#print axioms Seam.discard_adapted
