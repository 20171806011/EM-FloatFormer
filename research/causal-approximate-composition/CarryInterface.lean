import CarryChannel
import CarryLedger

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Hidden start e, immutable mark x, old readable record r, early view o,
and charged retained name m. The analyst may read e and x. The writer and
reader cannot use them. Charges are indexed by physical coordinates d. -/
structure Seam (E X R O M D : Type) [Fintype X] [Fintype R] where
  law : E → Law (X × R)
  old : E → X → R → D → ℝ
  old_nn : ∀ e x r d, 0 ≤ old e x r d
  view : R → O
  write : O → M → Prop
  read : M → R → Prop
  extra : O → M → R → D → ℝ
  extra_nn : ∀ o m r d, 0 ≤ extra o m r d

variable {E X R O M D J I : Type}
variable [Fintype X] [Fintype R] [Fintype M] [Fintype J] [Fintype I]

def AllowedWrite (S : Seam E X R O M D) (F : Channel O M) : Prop :=
  ∀ o m, 0 < (F o).p m → S.write o m

def Expand (S : Seam E X R O M D) (F : Channel O M) (G : Channel M R) :
    Channel (X × R) (X × R) :=
  fun z => push (follow F G (S.view z.2)) fun r => (z.1,r)

def repaired (S : Seam E X R O M D) (F : Channel O M) (G : Channel M R) (e : E) :
    Pair (X × R) := ⟨mix (S.law e) (Expand S F G),S.law e⟩

def incurred (S : Seam E X R O M D) (e : E) (x : X) (r : R) (m : M) (s : R) (d : D) :=
  S.old e x r d + S.extra (S.view r) m s d

def EdgeOK (S : Seam E X R O M D) (F : Channel O M)
    (U : E → X → R → D → ℝ) (m : M) (s : R) : Prop :=
  S.read m s ∧ ∀ e x r, 0 < (S.law e).p (x,r) → 0 < (F (S.view r)).p m →
    0 < (S.law e).p (x,s) ∧ ∀ d, incurred S e x r m s d ≤ U e x s d

def Hard (S : Seam E X R O M D) (F : Channel O M) (G : Channel M R)
    (U : E → X → R → D → ℝ) : Prop :=
  AllowedWrite S F ∧ ∀ m s, 0 < (G m).p s → EdgeOK S F U m s

theorem actual_support (S : Seam E X R O M D) (F : Channel O M)
    (G : Channel M R) (e : E) (x : X) (s : R) :
    0 < (repaired S F G e).left.p (x,s) ↔
      ∃ r m, 0 < (S.law e).p (x,r) ∧ 0 < (F (S.view r)).p m ∧ 0 < (G m).p s := by
  change 0 < (mix (S.law e) (Expand S F G)).p (x,s) ↔ _
  rw [mix_pos]
  constructor
  · rintro ⟨⟨y,r⟩,a,b⟩
    obtain ⟨u,h,c⟩ := (push_pos _ _ _).mp b
    change (y,u) = (x,s) at c
    cases c
    obtain ⟨m,h₁,h₂⟩ := (mix_pos _ _ _).mp h
    exact ⟨r,m,a,h₁,h₂⟩
  · rintro ⟨r,m,a,b,c⟩
    exact ⟨(x,r),a,(push_pos _ _ _).mpr ⟨s,(mix_pos _ _ _).mpr ⟨m,b,c⟩,rfl⟩⟩

theorem operational_value (S : Seam E X R O M D) (F : Channel O M)
    (G : Channel M R) (e : E) (f : X × R → ℝ) :
    value (repaired S F G e).left f = value (S.law e) (fun z =>
      value (F (S.view z.2)) fun m => value (G m) fun s => f (z.1,s)) := by
  simp only [repaired,Expand,mix_test,push_test,follow]

variable {S : Seam E X R O M D} {F : Channel O M} {G : Channel M R}
variable {U : E → X → R → D → ℝ}

theorem hard_shared (h : Hard S F G U) (e : E) : Shared (repaired S F G e) := by
  rintro ⟨x,s⟩ p
  obtain ⟨r,m,z,a,b⟩ := (actual_support _ _ _ _ _ _).mp p
  exact ((h.2 m s b).2 e x r z a).1

theorem charged (h : Hard S F G U) {e : E} {x : X} {r s : R} {m : M}
    (a : 0 < (S.law e).p (x,r)) (b : 0 < (F (S.view r)).p m) (c : 0 < (G m).p s) :
    S.write (S.view r) m ∧ S.read m s ∧ 0 < (S.law e).p (x,s) ∧
      ∀ d, incurred S e x r m s d ≤ U e x s d :=
  ⟨h.1 _ _ b,(h.2 _ _ c).1,(h.2 _ _ c).2 e x r a b⟩

def meterAt (S : Seam E X R O M D) (U : E → X → R → D → ℝ) (e : E) :
    Meter (X × R) D where
  bill k z d := if k then max (U e z.1 z.2 d) 0 else S.old e z.1 z.2 d
  nn _ _ _ := by split; exact le_max_right _ _; exact S.old_nn _ _ _ _

theorem cap_exact_on_support (h : Hard S F G U) {e : E} {x : X} {s : R}
    (p : 0 < (repaired S F G e).left.p (x,s)) (d : D) :
    (meterAt S U e).bill true (x,s) d = U e x s d := by
  obtain ⟨r,m,z,a,b⟩ := (actual_support _ _ _ _ _ _).mp p
  have non : 0 ≤ incurred S e x r m s d :=
    add_nonneg (S.old_nn _ _ _ _) (S.extra_nn _ _ _ _)
  exact max_eq_left (non.trans ((charged h z a b).2.2.2 d))

def FitsBox (S : Seam E X R O M D) (F : Channel O M) (G : Channel M R)
    (U : E → X → R → D → ℝ) (B : Pair J) : Prop :=
  Hard S F G U ∧ ∀ e, Weaker (repaired S F G e) B

/-- One common decoder. The box, allowed writes, and conditional cost upper
bounds are given. Probability inequalities are checked at fixed knots. -/
theorem local_knots (B : Pair J) (s : Shared B) :
    (∃ G, FitsBox S F G U B) ↔
      AllowedWrite S F ∧ ∃ G : Channel M R,
        (∀ m t, ¬ EdgeOK S F U m t → (G m).p t = 0) ∧
        ∀ e, ∀ z ∈ knots B, profile (repaired S F G e) z ≤ profile B z := by
  constructor
  · rintro ⟨G,g,h⟩
    refine ⟨g.1,G,?_,fun e => (finite_profile (hard_shared g e) s).mp (h e)⟩
    intro m t k
    exact le_antisymm (le_of_not_gt fun p => k (g.2 m t p)) ((G m).nn t)
  · rintro ⟨w,G,g,h⟩
    have a : Hard S F G U := ⟨w,fun m t p => by
      by_contra c
      exact p.ne (g m t c).symm⟩
    exact ⟨G,a,fun e => (finite_profile (hard_shared a e) s).mpr (h e)⟩

theorem compile_local {B : Pair J} (h : FitsBox S F G U B) (e : E) (k : Channel (X × R) I) :
    Certified (post (repaired S F G e) k) B :=
  compile_after ⟨hard_shared h.1 e,h.2 e⟩ _

theorem use_reserve (h : Hard S F G U) (e : E) (f : X × R → Route (X × R) D)
    (b : D → ℝ) (c : X × R → D → ℝ)
    (g : ∀ x s, 0 < (repaired S F G e).left.p (x,s) → Reserve (f (x,s)) (c (x,s)))
    (k : ∀ x s, 0 < (repaired S F G e).left.p (x,s) →
      ∀ d, U e x s d + c (x,s) d ≤ S.old e x s d + b d) :
    Reserve (.turn (repaired S F G e) (meterAt S U e) f) b := by
  apply local_reserve.mpr
  rintro ⟨x,s⟩ p
  refine ⟨hard_shared h e _ p,c (x,s),g x s p,?_⟩
  intro d
  rw [cap_exact_on_support h p]
  exact k x s p d

end Carry

#print axioms Carry.actual_support
#print axioms Carry.operational_value
#print axioms Carry.hard_shared
#print axioms Carry.charged
#print axioms Carry.cap_exact_on_support
#print axioms Carry.local_knots
#print axioms Carry.compile_local
#print axioms Carry.use_reserve
