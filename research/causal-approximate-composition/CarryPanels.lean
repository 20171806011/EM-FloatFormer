import CarryPublic

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M T : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {q p : T → Law I} {c : T → I → ℝ} {b : T → ℝ} {C : T → Law I → Prop}

def Piercing (U : Finset (Finset I)) (S : Finset I) :=
  ∀ B ∈ U, ∃ x ∈ S, x ∈ B

def Separate (U D : Finset (Finset I)) :=
  D ⊆ U ∧ ∀ B ∈ D, ∀ A ∈ D, ∀ x ∈ B, x ∈ A → B = A

def Segment (B : Finset I) :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z, x ≤ z → z ≤ y → z ∈ B

omit [Fintype I] in
theorem pierce_finite (U : Finset (Finset I)) (e : ∀ B ∈ U, Segment B) :
    ∃ (S : Finset I) (D : Finset (Finset I)),
      Piercing U S ∧ Separate U D ∧ S.card ≤ D.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases u : U.Nonempty
    · let last (B : Finset I) := if h : B ∈ U then B.max' (e B h).1 else
        (u.choose).max' (e _ u.choose_spec).1
      have val (B : Finset I) (p : B ∈ U) : last B = B.max' (e B p).1 := by
        simp [last,p]
      obtain ⟨B,h,t⟩ := exists_min_image U last u
      let x := last B
      have w : x ∈ B := by rw [show x = _ from val B h]; exact max'_mem _ _
      let V := U.filter (fun A => x ∉ A)
      have r : V ⊆ U := filter_subset _ _
      have f : B ∉ V := fun k => (mem_filter.mp k).2 w
      have l : V ⊂ U := (ssubset_iff_of_subset r).mpr ⟨B,h,f⟩
      obtain ⟨S,D,a,g,k⟩ := ih V l (fun _ y => e _ (r y))
      have z (A : Finset I) (d : A ∈ D) (v : I) (m : v ∈ B) (n : v ∈ A) : False := by
        obtain ⟨jU,nn⟩ := mem_filter.mp (g.1 d)
        have vx : v ≤ x := by rw [show x = _ from val B h]; exact le_max' _ _ m
        have yA : last A ∈ A := by rw [val A jU]; exact max'_mem _ _
        exact nn ((e A jU).2 v n _ yA _ vx (t A jU))
      refine ⟨insert x S,insert B D,?_,⟨?_,?_⟩,?_⟩
      · intro A y
        by_cases v : x ∈ A
        · exact ⟨x,mem_insert_self _ _,v⟩
        obtain ⟨m,u',t'⟩ := a A (mem_filter.mpr ⟨y,v⟩)
        exact ⟨m,mem_insert_of_mem u',t'⟩
      · intro A y
        rcases mem_insert.mp y with rfl|d
        · exact h
        · exact r (g.1 d)
      · intro A y A' y' v m n
        rcases mem_insert.mp y with eq|d <;> rcases mem_insert.mp y' with eq'|d'
        · exact eq.trans eq'.symm
        · exact False.elim (z A' d' v (eq ▸ m) n)
        · exact False.elim (z A d v (eq' ▸ n) m)
        · exact g.2 A d A' d' v m n
      · rw [card_insert_of_notMem (show B ∉ D from fun d => f (g.1 d))]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right k 1)
    · rw [not_nonempty_iff_eq_empty.mp u]
      exact ⟨∅,∅,fun _ a => False.elim (notMem_empty _ a),
        ⟨Subset.rfl,fun _ a => False.elim (notMem_empty _ a)⟩,le_rfl⟩

omit [Fintype I] [LinearOrder I] in
theorem separate_lower {U D : Finset (Finset I)} {h : M → I}
    (a : Stabs U h) (g : Separate U D) : D.card ≤ Fintype.card M := by
  have e (B : D) : ∃ m, h m ∈ B.1 := a _ (g.1 B.2)
  choose f u using e
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro i j v
  exact Subtype.ext (g.2 i.1 i.2 j.1 j.2 _ (u i) (v.symm ▸ u j))

theorem band_segments (o : ∀ t, Monotone (c t)) (nn : ∀ t, 0 ≤ b t)
    (floor : ∀ t, FloorLaw (C t) (q t) (p t)) :
    ∀ B ∈ Collection q p c b, Segment B := by
  intro B w
  obtain ⟨t,i,_,rfl⟩ := (mem_filter.mp w).2
  refine ⟨⟨i,in_band.mpr ⟨le_add_of_nonneg_right (nn t),(floor t).least _ (floor t).kept i⟩⟩,?_⟩
  intro x a y u z r v
  exact in_band.mpr ⟨(o t v).trans (in_band.mp u).1,
    (in_band.mp a).2.trans (cdf_mono _ r)⟩

/-- The task index is public to the decoder, never to the writer.
A single sorted list works even when the old law depends on the task. -/
theorem late_memory [Nonempty T] (o : ∀ t, Monotone (c t))
    (full : ∀ t i, 0 < (q t).p i) (nn : ∀ t, 0 ≤ b t)
    (floor : ∀ t, FloorLaw (C t) (q t) (p t)) :
    ∃ (S : Finset I) (D : Finset (Finset I)),
      Piercing (Collection q p c b) S ∧ Separate (Collection q p c b) D ∧
      S.card = D.card ∧
      ∀ (M : Type) [Fintype M],
        (LateReader q c b C M ↔ S.card ≤ Fintype.card M) ∧
        (S.card ≤ Fintype.card M → LateExact q p c b M) := by
  let U := Collection q p c b
  obtain ⟨S,D,a,g,k⟩ := pierce_finite U (band_segments o nn floor)
  have s : Stabs U (fun x : S => x.1) := by
    intro B u
    obtain ⟨x,v,w⟩ := a B u
    exact ⟨⟨x,v⟩,w⟩
  have l := separate_lower s g
  rw [Fintype.card_coe] at l
  refine ⟨S,D,a,g,le_antisymm k l,?_⟩
  intro M _
  have lower (r : LateReader q c b C M) : S.card ≤ Fintype.card M := by
    obtain ⟨h,z⟩ := late_needed o floor r
    exact k.trans (separate_lower (stabs_iff.mpr z) g)
  have upper (v : S.card ≤ Fintype.card M) : LateExact q p c b M := by
    rw [← Fintype.card_coe] at v
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le v
    obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
    let h := Function.extend e (fun x : S => x.1) (fun _ => topI (q t₀))
    apply late_create o full (h := h)
    apply stabs_iff.mp
    intro B u
    obtain ⟨y,w⟩ := s _ u
    exact ⟨e y,by rw [show h (e y) = y.1 from e.injective.extend_apply _ _ y]; exact w⟩
  exact ⟨⟨lower,fun v => late_accept (fun t => (floor t).meets) (upper v)⟩,upper⟩

end Carry

#print axioms Carry.pierce_finite
#print axioms Carry.separate_lower
#print axioms Carry.band_segments
#print axioms Carry.late_memory
