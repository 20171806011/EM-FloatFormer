import Structure
import RiskBridge
import Blocks

/-!
For the actual grid observation process, a decoder sees the stored message,
late query and single selected scalar read. Its risk includes both sheet
mistakes and squared residual errors. These theorems give recognition and
allocation criteria directly for this risk, at every alphabet size.
-/
namespace M5.StructuredRisk

variable {H G : Type} [DecidableEq H]

def requiredGap (h : Nat) : Nat := if h = 0 then 1 else 2

/-- Complete row lists identify pointwise encoder functions with the
encoders whose domains are the listed rows, including unused message slots. -/
theorem rows_iff_tuples (t : OneBit.Table H) (g : Nat) (rows : List H)
    (complete : ∀ x, x ∈ rows) (K : Nat) :
    Structure.Arbitrary (Structure.scalarBad t g) rows K ↔
      Blocks.Feasible (OneBit.conflict t g) K := by
  constructor
  · rintro ⟨menu,enc,ok⟩
    refine ⟨menu,fun x => enc ⟨x,complete x⟩,?_⟩
    intro x y same clash
    obtain ⟨diff,q,bad⟩ := clash
    have h := ok ⟨x,complete x⟩ ⟨y,complete y⟩ same q
    exact (of_decide_eq_false h) ⟨diff,bad⟩
  · rintro ⟨menu,c,safe⟩
    refine ⟨menu, fun x => c x.val,?_⟩
    intro x y same q
    apply decide_eq_false
    rintro ⟨diff,bad⟩
    exact safe x.val y.val same ⟨diff,q,bad⟩

variable [Inhabited H]

/-- Relate the original squared-risk target to the same tuple semantics at
h=0 and h>0. The grid result assumes 2h<N, which implies N>0. -/
theorem budget_iff_tuples (t : OneBit.Table H) (K N h : Nat) (small : 2*h < N) :
    Dec08.Budget t N h K ↔ Blocks.Feasible (OneBit.conflict t (requiredGap h)) K := by
  rw [Blocks.feasible_gap]
  by_cases zero : h = 0
  · subst h
    have pos : 0 < N := by omega
    simp only [Dec08.Budget, Dec08.zero_iff_safe _ _ _ pos,
      Obstructions.safe_iff_gaps, requiredGap, if_pos rfl, if_true, OneBit.Apart]
  · have pos : 0 < h := by omega
    simp only [Dec08.Budget, Dec08.achieves_iff_safe _ _ _ pos small,
      Obstructions.safe_iff_gaps, requiredGap, if_neg zero, OneBit.Apart]

/-- Under the transitivity test on each plan, the original risk is
achievable iff some four palette counts of total K pass the explicit
projection-cardinality inequalities for every subset of the input rows. -/
theorem budget_iff_four_capacity (t : OneBit.Table H) (K N h : Nat) (small : 2*h < N)
    (rows : List H) (nd : rows.Nodup) (complete : ∀ x, x ∈ rows)
    (hc : ∀ p, Structure.closed (Structure.scalarBad t (requiredGap h)) p) :
    Dec08.Budget t N h K ↔ ∃ k, Blocks.total k = K ∧
      ∀ xs : List H, xs.Nodup → xs ⊆ rows →
        xs.length ≤ (Structure.palette.map (fun p => k p * Hall.returnCount
          (Structure.signature rows (Structure.scalarBad t (requiredGap h)))
          (fun u => Structure.distinct (rows.map
            (Structure.signature rows (Structure.scalarBad t (requiredGap h)) u))) xs p)).sum :=
  (budget_iff_tuples t K N h small).trans
    ((rows_iff_tuples t _ rows complete K).symm.trans
      (Structure.scalar_budget_iff t _ rows nd K hc))

/-- On separated blocks each local encoder may differ while the four
counts and their action meanings remain common to the entire experiment. -/
theorem budget_iff_component_counts (t : OneBit.Table H) (K N h : Nat) (small : 2*h < N)
    (block : H → G) (apart : Blocks.Separated (OneBit.conflict t (requiredGap h)) block) :
    Dec08.Budget t N h K ↔ ∃ n : Blocks.Counts, Blocks.total n = K ∧
      ∀ g, Blocks.Local (OneBit.conflict t (requiredGap h))
        (fun s : Blocks.Slot n => s.1) block g :=
  (budget_iff_tuples t K N h small).trans (Blocks.multiplicities_iff _ block apart K)

theorem budget_trim (t : OneBit.Table H) (K N h : Nat) (small : 2*h < N)
    (block : H → G) (apart : Blocks.Separated (OneBit.conflict t (requiredGap h)) block)
    {b : Nat} (index : H → Fin b)
    (numbered : ∀ x y, block x = block y → index x = index y → x = y) :
    Dec08.Budget t N h K ↔ Dec08.Budget t N h (min b K) := by
  simp only [budget_iff_tuples _ _ _ _ small]
  exact Blocks.trim_to_block_size _ block apart (fun _ _ h => h.1 rfl) index numbered

#print axioms rows_iff_tuples
#print axioms budget_iff_tuples
#print axioms budget_iff_four_capacity
#print axioms budget_iff_component_counts
#print axioms budget_trim
end M5.StructuredRisk
