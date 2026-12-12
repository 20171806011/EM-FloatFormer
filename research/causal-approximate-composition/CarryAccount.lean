import CarrySlopes
import CarryImplement

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {L E X R O M D A J : Type}
variable [Fintype X] [Fintype R] [Fintype M] [Fintype J] [Fintype A]

/-- A common decoder, physical safety on every positive path and
two statistical allowances. Rates may vary by address and hidden input.
They are accounting quantities, never inputs to the policy. -/
structure Tolerated (P : Plant L E X R O M D A J) (a b : L → E → ℝ) : Prop where
  safe : ∀ l, Hard (P.site l) (P.writer l) (P.decoder l) (P.upper l)
  menu : ∀ l m s y, (P.site l).read m s → P.oldMenu l s y → P.menu l m y
  good : ∀ l, Shared (P.box l)
  pos : ∀ l e, 0 ≤ a l e ∧ 0 ≤ b l e
  tests : ∀ l e, AtKnots (repaired (P.site l) (P.writer l) (P.decoder l) e)
    (P.box l) (a l e) (b l e)

def book (P : Plant L E X R O M D A J) (π : L → Channel R A)
    (side : Pair ((X × R) × A) → Law ((X × R) × A)) (a : L → E → ℝ) :
    Task L E X A → ℝ
  | .done _ => 0
  | .call l e k => a l e + value (side (analysisRow P π l e))
      fun z => book P π side a (k z.1.1 z.2)

variable {P : Plant L E X R O M D A J} {a b : L → E → ℝ}
variable {π : L → Channel R A}

theorem tolerance_row (p : Tolerated P a b) (π : L → Channel R A) (l : L) (e : E) :
    Afford (analysisRow P π l e) (P.box l) (a l e) (b l e) := by
  have r := (finite_allowance (hard_shared (p.safe l) e) (p.good l)
    (p.pos l e).2).mpr (p.tests l e)
  exact fun z k => (post_weaker _ (stamp π l) z k).trans (r z k)

theorem tolerance_total (p : Tolerated P a b) (π : L → Channel R A)
    {t : Plan J} {T : Task L E X A} (r : Ready t) (h : Schedules P t T)
    {u v : ℝ} (nu : 0 ≤ u) (nv : 0 ≤ v) :
    price (viewTree P π T) u v ≤
      limit t u v + u * book P π Pair.left a T + v * book P π Pair.right b T := by
  induction t generalizing T u v with
  | stop =>
    cases T with
    | done y =>
      simp only [viewTree,price,book,leftLoss,rightLoss,mul_zero,add_zero]
      exact terminal_le h.1 h.2 u v
    | call => exact False.elim h
  | take B t ih =>
    cases T with
    | done => exact False.elim h
    | call l e k =>
      change P.box l = B ∧ ∀ x y, Schedules P t (k x y) at h
      obtain ⟨rfl,w⟩ := h
      let D := analysisRow P π l e
      have s := allowance_step (p.pos l e).2 (tolerance_row p π l e) r.2 nu nv
      have m := sum_le_sum (s := univ) fun z _ => ih r.2 (w z.1.1 z.2)
        (mul_nonneg nu (D.left.nn z)) (mul_nonneg nv (D.right.nn z))
      rw [viewTree,price_roll,book,book,limit]
      apply m.trans
      unfold D
      simp only [sum_add_distrib,mul_assoc,← mul_sum,value,step] at s ⊢
      linarith only [s]
  | fork l q f g =>
    rw [limit,pointmax]
    rcases h with h|h
    · exact (f r.1 h nu nv).trans (add_le_add_left (add_le_add_left (le_max_left _ _) _) _)
    · exact (g r.2 h nu nv).trans (add_le_add_left (add_le_add_left (le_max_right _ _) _) _)

/-- One compiled policy. Statistical allowances add in two separate
expectations. Hard costs still have to satisfy the original path test. -/
theorem tolerable_regret (p : Tolerated P a b) (m : OnMenu P π)
    (domain : Task L E X A → Prop) (bench : Task L E X A → ℝ) (r δ : ℝ)
    (cap extra : D → ℝ)
    (spec : ∀ T, domain T → ∃ t : Plan J, Ready t ∧ Schedules P t T ∧
      limit t 1 1 + book P π Pair.left a T + book P π Pair.right b T ≤ δ)
    (feas : ∀ T, domain T → BudgetOld P π T cap ∧ Funded P π T extra ∧
      original P π T - bench T ≤ r) :
    ∃ ψ : L → Channel M (R × A), Authorized P ψ ∧
      ∀ T, domain T → BudgetNew P ψ T (fun d => cap d + extra d) ∧
        executed P ψ T - bench T ≤ r + δ := by
  refine ⟨install P π,hard_menu p.safe p.menu m,fun T h => ?_⟩
  obtain ⟨t,k,w,lt⟩ := spec T h
  obtain ⟨f,g,y⟩ := feas T h
  refine ⟨hard_funds p.safe f g (fun _ => le_rfl),?_⟩
  have z := tolerance_total p π k w zero_le_one zero_le_one
  obtain ⟨u,v⟩ := run_identity P π T
  rw [price,u,v] at z
  linarith only [z,lt,y]

omit [Fintype A] in
/-- A local bound valid for arbitrary incoming experiments gives a single
mode-independent split per address. No new observation is required. -/
theorem from_contexts [Fintype E] (δ : L → ℝ) (n : ∀ l, 0 ≤ δ l)
    (w : ∀ l, Hard (P.site l) (P.writer l) (P.decoder l) (P.upper l))
    (m : ∀ l z s y, (P.site l).read z s → P.oldMenu l s y → P.menu l z y)
    (u : ∀ l, Shared (P.box l))
    (h : ∀ l, ContextBound (repaired (P.site l) (P.writer l) (P.decoder l))
      (P.box l) (δ l)) :
    ∃ x y : L → ℝ, (∀ l, x l + y l = δ l) ∧
      Tolerated P (fun l _ => x l) (fun l _ => y l) := by
  have ex := fun l => (all_margins (n l) (hard_shared (w l)) (u l)).mp (h l)
  let y := fun l => (ex l).choose
  have k (l) : 0 ≤ y l ∧ y l ≤ δ l ∧
      ∀ e, AtKnots (repaired (P.site l) (P.writer l) (P.decoder l) e)
        (P.box l) (δ l-y l) (y l) := (ex l).choose_spec
  exact ⟨fun l => δ l-y l,y,fun _ => sub_add_cancel _ _,w,m,u,
    fun l _ => ⟨sub_nonneg.mpr (k l).2.1,(k l).1⟩,fun l => (k l).2.2⟩

end Carry

#print axioms Carry.tolerance_row
#print axioms Carry.tolerance_total
#print axioms Carry.tolerable_regret
#print axioms Carry.from_contexts
