import CarryInterface

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Only l is a public instruction address. e and x cannot be used by
the decoder. The next task can depend on (x,a); any deliberate signal
to the continuation has to be an authorized, charged action. -/
inductive Task (L E X A : Type) where
  | done (loss : ℝ)
  | call (l : L) (e : E) (next : X → A → Task L E X A)

structure Plant (L E X R O M D A J : Type)
    [Fintype X] [Fintype R] [Fintype M] [Fintype J] where
  site : L → Seam E X R O M D
  writer : L → Channel O M
  decoder : L → Channel M R
  upper : L → E → X → R → D → ℝ
  box : L → Pair J
  oldMenu : L → R → A → Prop
  menu : L → M → A → Prop
  toll : L → E → X → A → D → ℝ
  toll_nn : ∀ l e x a d, 0 ≤ toll l e x a d

variable {L E X R O M D A J : Type}
variable [Fintype X] [Fintype R] [Fintype M] [Fintype J] [Fintype A]

def Approved (P : Plant L E X R O M D A J) : Prop :=
  (∀ l, FitsBox (P.site l) (P.writer l) (P.decoder l) (P.upper l) (P.box l)) ∧
  (∀ l m s a, (P.site l).read m s → P.oldMenu l s a → P.menu l m a)

def OnMenu (P : Plant L E X R O M D A J) (π : L → Channel R A) :=
  ∀ l s a, 0 < (π l s).p a → P.oldMenu l s a

def Authorized (P : Plant L E X R O M D A J) (ψ : L → Channel M (R × A)) :=
  ∀ l m s a, 0 < (ψ l m).p (s,a) → (P.site l).read m s ∧ P.menu l m a

def install (P : Plant L E X R O M D A J) (π : L → Channel R A) :
    L → Channel M (R × A) :=
  fun l m => mix (P.decoder l m) fun s => push (π l s) fun a => (s,a)

variable {P : Plant L E X R O M D A J} {π : L → Channel R A}

theorem installation {l : L} {m : M} {s : R} {a : A} :
    0 < (install P π l m).p (s,a) ↔ 0 < (P.decoder l m).p s ∧ 0 < (π l s).p a := by
  rw [install,mix_pos]
  constructor
  · rintro ⟨t,p,k⟩
    obtain ⟨u,g,e⟩ := (push_pos _ _ _).mp k
    change (t,u) = (s,a) at e
    cases e
    exact ⟨p,g⟩
  · rintro ⟨p,g⟩
    exact ⟨s,p,(push_pos _ _ _).mpr ⟨a,g,rfl⟩⟩

theorem hard_menu
    (p : ∀ l, Hard (P.site l) (P.writer l) (P.decoder l) (P.upper l))
    (t : ∀ l m s a, (P.site l).read m s → P.oldMenu l s a → P.menu l m a)
    (g : OnMenu P π) : Authorized P (install P π) := by
  intro l m s a h
  obtain ⟨b,c⟩ := installation.mp h
  have r := ((p l).2 m s b).1
  exact ⟨r,t _ _ _ _ r (g _ _ _ c)⟩

theorem installed_menu (p : Approved P) (g : OnMenu P π) : Authorized P (install P π) :=
  hard_menu (fun l => (p.1 l).1) p.2 g

def original (P : Plant L E X R O M D A J) (π : L → Channel R A) : Task L E X A → ℝ
  | .done r => r
  | .call l e k => value ((P.site l).law e) fun z =>
      value (π l z.2) fun a => original P π (k z.1 a)

def executed (P : Plant L E X R O M D A J) (ψ : L → Channel M (R × A)) : Task L E X A → ℝ
  | .done r => r
  | .call l e k => value ((P.site l).law e) fun z =>
      value (P.writer l ((P.site l).view z.2)) fun m =>
        value (ψ l m) fun w => executed P ψ (k z.1 w.2)

def stamp (π : L → Channel R A) (l : L) : Channel (X × R) ((X × R) × A) :=
  fun z => push (π l z.2) fun a => (z,a)

def analysisRow (P : Plant L E X R O M D A J) (π : L → Channel R A) (l : L) (e : E) :=
  post (repaired (P.site l) (P.writer l) (P.decoder l) e) (stamp π l)

def viewTree (P : Plant L E X R O M D A J) (π : L → Channel R A) :
    Task L E X A → Play ((X × R) × A)
  | .done r => .stop r
  | .call l e k => .see (analysisRow P π l e) fun z => viewTree P π (k z.1.1 z.2)

def Schedules (P : Plant L E X R O M D A J) : Plan J → Task L E X A → Prop
  | .stop, .done r => 0 ≤ r ∧ r ≤ 1
  | .stop, .call _ _ _ => False
  | .take _ _, .done _ => False
  | .take B t, .call l _ k => P.box l = B ∧ ∀ x a, Schedules P t (k x a)
  | .fork l r, T => Schedules P l T ∨ Schedules P r T

theorem run_identity (P : Plant L E X R O M D A J) (π : L → Channel R A)
    (T : Task L E X A) :
    leftLoss (viewTree P π T) = executed P (install P π) T ∧
    rightLoss (viewTree P π T) = original P π T := by
  induction T with
  | done _ => exact ⟨rfl,rfl⟩
  | call l e k ih =>
    constructor
    · simp only [viewTree,leftLoss,analysisRow,post,mix_test,stamp,push_test,
        operational_value,executed,install,(ih _ _).1]
    · simp only [viewTree,rightLoss,analysisRow,post,mix_test,stamp,push_test,
        original,(ih _ _).2]
      rfl

theorem admitted_tree (p : Approved P) (π : L → Channel R A) {t : Plan J} {T : Task L E X A}
    (h : Schedules P t T) : Valid Certified t (viewTree P π T) := by
  induction t generalizing T with
  | stop => cases T; exact h; exact False.elim h
  | take B t ih =>
    cases T with
    | done => exact False.elim h
    | call l e k =>
      change P.box l = B ∧ ∀ x a, Schedules P t (k x a) at h
      obtain ⟨rfl,f⟩ := h
      exact ⟨compile_local (p.1 l) e (stamp π l),fun z => ih (f z.1.1 z.2)⟩
  | fork l r i j => rcases h with h|h; exact Or.inl (i h); exact Or.inr (j h)

theorem run_bound (p : Approved P) (π : L → Channel R A) {t : Plan J} {T : Task L E X A}
    (r : Ready t) (h : Schedules P t T) :
    executed P (install P π) T - original P π T ≤ limit t 1 1 := by
  obtain ⟨f,g⟩ := run_identity P π T
  simpa only [price,one_mul,f,g] using plan_bound r (admitted_tree p π h) zero_le_one zero_le_one

end Carry

#print axioms Carry.installation
#print axioms Carry.hard_menu
#print axioms Carry.installed_menu
#print axioms Carry.run_identity
#print axioms Carry.admitted_tree
#print axioms Carry.run_bound
