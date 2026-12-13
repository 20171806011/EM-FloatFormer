import ErasureLaw
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical
variable {D : Type} {k f R t : ℕ} {M : Sensorium D k}
variable {v : Family D k} {x y : Scene D k f}

theorem ignore_global (h : same (process M f v true) t x y) :
    same (process M f v false) t x y := by
  intro j le
  change receipt M j x (strategy M f v false x j)=receipt M j y (strategy M f v false y j)
  by_cases eq : j=C M
  · subst j
    simp [strategy,receipt,Nat.not_lt.mpr (show k≤C M from close_time _)]
  have p := h j le
  change receipt M j x (strategy M f v true x j)=receipt M j y (strategy M f v true y j) at p
  simpa [strategy,eq] using p

theorem redundant_global (ok : ∀ i, admissible M (v i))
    (hit : ∀ i, protects M f i (v i)) (pay : ∀ i,k+count M (v i)+2≤R) :
    Works M R 0 (strategy M f v true) := by
  have clean := clean_plan ok hit (R:=R) (by intro i;have := pay i;omega)
  refine ⟨strategy_legit f ok pay (Nat.le_succ _),?_⟩
  exact transport (P:=process M f v false) id (fun _ => rfl)
    (fun _ _ _ h => ignore_global h) clean.2

theorem redundant_gates (f : ℕ) (ok : ∀ i, admissible M (v i))
    (pay : ∀ i,k+count M (v i)+2≤R) (long : 3≤M.length) :
    Works M R 1 (strategy M f v true) := by
  refine ⟨strategy_legit f ok pay (Nat.le_succ _),?_⟩
  exact transport Prod.fst (fun _ => rfl)
    (fun _ _ _ h => simulate (by simp) h)
    (plan_repair (clock M) (proxy M true) long le_rfl)

theorem disjoint_cost {u : Tape D} {a b : Addr k}
    (different : ∀ d, a∈M.mask d → b∉M.mask d)
    (x : protects M f a u) (y : protects M f b u) :
    (f+1)+(f+1)≤count M u := by
  let A := domains M a u M.length
  let B := domains M b u M.length
  have direct : Disjoint A B := by
    apply disjoint_left.mpr
    intro d m n
    exact different d ((belongs_domain _ _ _ _ _).mp m).2 ((belongs_domain _ _ _ _ _).mp n).2
  have sub : A ∪ B ⊆ ((range M.length).biUnion fun j => (u j).toFinset) := by
    intro d m
    rcases mem_union.mp m with m|m
    · exact (mem_filter.mp m).1
    exact (mem_filter.mp m).1
  apply (Nat.add_le_add x y).trans
  change A.card+B.card≤_
  rw [←card_union_of_disjoint direct]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  cases u j <;> simp [charge]

#print axioms ignore_global
#print axioms redundant_global
#print axioms redundant_gates
#print axioms disjoint_cost
end Reveal.Acquire.Outage
