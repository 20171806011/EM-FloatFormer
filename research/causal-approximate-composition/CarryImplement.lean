import CarryControl

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {L E X R O M D A J : Type}
variable [Fintype X] [Fintype R] [Fintype M] [Fintype J] [Fintype A]

def BudgetOld (P : Plant L E X R O M D A J) (π : L → Channel R A) :
    Task L E X A → (D → ℝ) → Prop
  | .done _, cap => ∀ d, 0 ≤ cap d
  | .call l e k, cap =>
    ∀ x s a, 0 < ((P.site l).law e).p (x,s) → 0 < (π l s).p a →
      BudgetOld P π (k x a) (fun d => cap d - ((P.site l).old e x s d + P.toll l e x a d))

def BudgetNew (P : Plant L E X R O M D A J) (ψ : L → Channel M (R × A)) :
    Task L E X A → (D → ℝ) → Prop
  | .done _, cap => ∀ d, 0 ≤ cap d
  | .call l e k, cap =>
    ∀ x r m s a, 0 < ((P.site l).law e).p (x,r) →
      0 < (P.writer l ((P.site l).view r)).p m → 0 < (ψ l m).p (s,a) →
      BudgetNew P ψ (k x a) (fun d =>
        cap d - (incurred (P.site l) e x r m s d + P.toll l e x a d))

/-- This local reserve may use the *analysis* mark. It need never be
written into the machine. The installed policy cannot inspect it. -/
def Funded (P : Plant L E X R O M D A J) (π : L → Channel R A) :
    Task L E X A → (D → ℝ) → Prop
  | .done _, b => ∀ d, 0 ≤ b d
  | .call l e k, b =>
    ∀ x s a, 0 < (repaired (P.site l) (P.writer l) (P.decoder l) e).left.p (x,s) →
      0 < (π l s).p a → ∃ u, Funded P π (k x a) u ∧
        ∀ d, P.upper l e x s d + u d ≤ (P.site l).old e x s d + b d

variable {P : Plant L E X R O M D A J} {π : L → Channel R A}
variable {T : Task L E X A} {cap new b : D → ℝ}

theorem hard_funds (p : ∀ l, Hard (P.site l) (P.writer l) (P.decoder l) (P.upper l))
    (a : BudgetOld P π T cap) (g : Funded P π T b)
    (e : ∀ d, cap d + b d ≤ new d) : BudgetNew P (install P π) T new := by
  induction T generalizing cap new b with
  | done _ =>
    intro d
    exact (add_nonneg (a d) (g d)).trans (e d)
  | call l z k ih =>
    intro x r m s y h i j
    obtain ⟨v,w⟩ := installation.mp j
    have u := charged (p l) h i v
    have t := (actual_support (P.site l) (P.writer l) (P.decoder l) z x s).mpr ⟨r,m,h,i,v⟩
    obtain ⟨c,t',d'⟩ := g x s y t w
    refine ih x y (a x s y u.2.2.1 w) t' (fun d => ?_)
    linarith [d' d,e d,u.2.2.2 d]

theorem transfer_funds (p : Approved P) (a : BudgetOld P π T cap) (g : Funded P π T b)
    (e : ∀ d, cap d + b d ≤ new d) : BudgetNew P (install P π) T new :=
  hard_funds (fun l => (p.1 l).1) a g e

theorem no_extra (π : L → Channel R A)
    (h : ∀ l e x s d, P.upper l e x s d ≤ (P.site l).old e x s d)
    (T : Task L E X A) : Funded P π T (fun _ => 0) := by
  induction T with
  | done _ => exact fun _ => le_rfl
  | call l e k ih =>
    intro x s a _ _
    exact ⟨_,ih x a,fun d => add_le_add (h l e x s d) le_rfl⟩

/-- One compiled table works across all hidden starts, task trees,
schedules, and physical budgets to which the certificates apply. -/
theorem common_implementation (p : Approved P) (m : OnMenu P π) :
    ∃ ψ : L → Channel M (R × A), Authorized P ψ ∧
      ∀ (T : Task L E X A) (t : Plan J) (cap b : D → ℝ),
        Ready t → Schedules P t T → BudgetOld P π T cap → Funded P π T b →
        BudgetNew P ψ T (fun d => cap d+b d) ∧
        executed P ψ T - original P π T ≤ limit t 1 1 :=
  ⟨install P π,installed_menu p m,fun _ _ _ _ r h a g =>
    ⟨transfer_funds p a g (fun _ => le_rfl),run_bound p π r h⟩⟩

/-- Uniform transfer of hard feasibility and regret thresholds.
The benchmark may depend on the hidden task. No minimizer, distribution
on tasks, random seed shared across calls, or convexification is needed. -/
theorem worst_regret (p : Approved P) (m : OnMenu P π)
    (domain : Task L E X A → Prop) (bench : Task L E X A → ℝ) (r δ : ℝ)
    (spec : ∀ t, domain t → ∃ plan : Plan J, Ready plan ∧ Schedules P plan t ∧
      limit plan 1 1 ≤ δ)
    (feas : ∀ t, domain t → BudgetOld P π t cap ∧ Funded P π t b ∧
      original P π t - bench t ≤ r) :
    ∃ ψ : L → Channel M (R × A), Authorized P ψ ∧
      ∀ t, domain t → BudgetNew P ψ t (fun d => cap d + b d) ∧
        executed P ψ t - bench t ≤ r + δ := by
  obtain ⟨ψ,z,w⟩ := common_implementation p m
  refine ⟨ψ,z,fun t h => ?_⟩
  obtain ⟨plan,a,g,u⟩ := spec t h
  obtain ⟨f,r',l⟩ := feas t h
  obtain ⟨k,v⟩ := w t plan cap b a g f r'
  exact ⟨k,by linarith⟩

end Carry

#print axioms Carry.hard_funds
#print axioms Carry.transfer_funds
#print axioms Carry.no_extra
#print axioms Carry.common_implementation
#print axioms Carry.worst_regret
