import CarryPackets

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J]
variable {q p : Law I} {B : Pair J} {d : ℝ}

abbrev KnotIndex (B : Pair J) := {x // x ∈ knots B}
abbrev ProbeIndex (B : Pair J) := KnotIndex B ⊕ (KnotIndex B × KnotIndex B)

def PointRule (q : Law I) (B : Pair J) (d x : ℝ) (C : Pair Bool) :=
  Shared C ∧ ∀ p : Law I, profile (⟨p,q⟩ : Pair I) x ∈ ticks q x →
    fixed (⟨p,q⟩ : Pair I) C ≤ fixed B C+d →
    (x ≤ 1 → gapAt (⟨p,q⟩ : Pair I) B x ≤ d) ∧
    (1 < x → gapAt (⟨p,q⟩ : Pair I) B x ≤ d*x)

theorem point_rule (q : Law I) (B : Pair J) (n : 0 ≤ d) (x : KnotIndex B) :
    ∃ C : Pair Bool, PointRule q B d x.val C := by
  rcases le_or_gt x.val 1 with h|h
  · obtain ⟨C,s,u⟩ := single_low (I := I) B n (knot_nonneg x.property) h
    refine ⟨C,s,fun p _ k => ⟨fun _ => u (⟨p,q⟩ : Pair I) ?_,fun v => (h.not_gt v).elim⟩⟩
    rwa [fixed_swap C,fixed_swap C]
  obtain ⟨C,s,u⟩ := single_high (I := I) B (ticks q x.val) n h
  refine ⟨C,s,fun p r k => ⟨fun v => (h.not_ge v).elim,fun _ => u (⟨p,q⟩ : Pair I) r ?_⟩⟩
  rwa [fixed_swap C,fixed_swap C]

def CrossRule (I : Type) [Fintype I] (B : Pair J) (d x y : ℝ) (C : Pair Bool) :=
  Shared C ∧ ∀ A : Pair I, fixed A C ≤ fixed B C+d → 0 < x → x < 1 → 1 < y →
    (y-1)*gapAt A B x + (1-x)*gapAt A B y ≤ (y-x)*d

theorem cross_rule (I : Type) [Fintype I] (B : Pair J) (d x y : ℝ) :
    ∃ C : Pair Bool, CrossRule I B d x y C := by
  by_cases k : 0 < x ∧ x < 1 ∧ 1 < y
  · obtain ⟨C,s,u⟩ := single_cross (I := I) B d k.1 k.2.1 k.2.2
    refine ⟨C,s,fun A w _ _ _ => u A ?_⟩
    rwa [fixed_swap C,fixed_swap C]
  exact ⟨sameMark,same_shared,fun _ _ a b c => (k ⟨a,b,c⟩).elim⟩

omit [LinearOrder I] in
theorem one_context (n : 0 ≤ d) (a : Shared (⟨p,q⟩ : Pair I)) (b : Shared B) :
    ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d ↔
      ∀ C : Pair Bool, Shared C → fixed (⟨p,q⟩ : Pair I) C ≤ fixed B C+d := by
  rw [binary_suffix_margin n a b,all_margins n (fun _ => a) b]
  simp only [forall_const]

/-- The menu depends on the source law, reference and tolerance, before
the charge vector, width, encoder or decoder has been chosen. -/
def CompleteList (q : Law I) (B : Pair J) (d : ℝ) (H : ProbeIndex B → Pair Bool) :=
  (∀ r, Shared (H r)) ∧ ∀ (p : Law I),
    (∀ z ∈ knots B, profile (⟨p,q⟩ : Pair I) z ∈ ticks q z) →
    (∀ r, fixed (⟨p,q⟩ : Pair I) (H r) ≤ fixed B (H r)+d) →
    ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d

theorem build_list (full : ∀ i, 0 < q.p i) (b : Shared B) (n : 0 ≤ d) :
    ∃ H : ProbeIndex B → Pair Bool, CompleteList q B d H := by
  let P := fun x : KnotIndex B => (point_rule q B n x).choose
  let R := fun t : KnotIndex B × KnotIndex B =>
    (cross_rule I B d t.1.val t.2.val).choose
  have k (x : KnotIndex B) : PointRule q B d x.val (P x) := (point_rule q B n x).choose_spec
  have l (t : KnotIndex B × KnotIndex B) :
      CrossRule I B d t.1.val t.2.val (R t) :=
    (cross_rule I B d t.1.val t.2.val).choose_spec
  refine ⟨Sum.elim P R,?_,?_⟩
  · rintro (x|t)
    · exact (k x).1
    · exact (l t).1
  intro p w g
  let A : Pair I := ⟨p,q⟩
  have h (x : ℝ) (e : x ∈ knots B) :
      (x ≤ 1 → gapAt A B x ≤ d) ∧ (1 < x → gapAt A B x ≤ d*x) :=
    (k ⟨x,e⟩).2 p (w x e) (g (.inl ⟨x,e⟩))
  have s : Shared A := fun i _ => full i
  apply (margin_prices n (fun _ => s) b).mpr
  refine ⟨fun _ x e => (h x e).1,?_,?_⟩
  · intro _ y e a
    exact (div_le_iff₀ (zero_lt_one.trans a)).mpr ((h y e).2 a)
  intro _ _ x y i j u v
  apply (div_le_iff₀ (sub_pos.mpr (u.trans v))).mpr
  rw [mul_comm d]
  rcases (knot_nonneg i).eq_or_lt with z|z
  · change (y-1)*gapAt A B x+(1-x)*gapAt A B y ≤ (y-x)*d
    rw [← z,gapAt,profile_zero,profile_zero]
    linarith only [(h y j).2 v]
  exact (l (⟨x,i⟩,⟨y,j⟩)).2 A (g (.inr (⟨x,i⟩,⟨y,j⟩))) z u v

theorem probe_count (B : Pair J) :
    Fintype.card (ProbeIndex B) = (knots B).card + (knots B).card^2 := by
  simp [ProbeIndex,KnotIndex,pow_two]

end Carry

#print axioms Carry.point_rule
#print axioms Carry.cross_rule
#print axioms Carry.one_context
#print axioms Carry.build_list
#print axioms Carry.probe_count
