import Scale
namespace Flush
open Finset
open scoped Classical

/-- One destructive probe per service tick, comparing the R38 summary
only. No R38 restoration or information assumptions enter Feasible. -/
def rank : List ℕ → ℕ
  | [] => 0
  | c::cs => min (c+cs.sum) (1+rank cs)

def EqualRanks (cs ds : List ℕ) :=
  ∀ i : ℕ, rank (cs.drop i)=rank (ds.drop i)

theorem prepend {cs ds : List ℕ} (equal : cs.sum=ds.sum) (same : EqualRanks cs ds)
    (front : List ℕ) : EqualRanks (front++cs) (front++ds) := by
  induction front with
  | nil => exact same
  | cons x xs ih =>
    intro i
    cases i with
    | zero =>
      have b : rank (xs++cs)=rank (xs++ds) := ih 0
      simp only [List.cons_append,List.drop_zero,rank,List.sum_append,equal,b]
    | succ i => exact ih i

theorem moved (front : List ℕ) (r l : ℕ) (last : 0<l) :
    EqualRanks (front++[r,l]) (front++[0,r+l]) := by
  apply prepend (by simp)
  intro i
  rcases i with _|_|i
  · simp only [List.drop_zero,rank,List.sum_cons,List.sum_nil]
    omega
  · simp only [List.drop_succ_cons,List.drop_zero,rank,List.sum_nil]
    omega
  simp [rank]

variable {L : Type} [DecidableEq L] {U : Finset L} {m : ℕ}

theorem gap (size : U.card=2*m) (large : 3≤m) :
    EqualRanks (List.replicate (2*m-1) 0++[m-2,2]) (List.replicate (2*m-1) 0++[0,m]) ∧
    Feasible (U.powersetCard m) ∅ (m-2) 2 (m+3) ∧
    ∀ M,Feasible (U.powersetCard m) ∅ 0 m M → 2^m≤M := by
  refine ⟨?_,(center_exact size large).mpr le_rfl,fun _ ok => late_lower size ok⟩
  have h := moved (List.replicate (2*m-1) 0) (m-2) 2 (by decide)
  rwa [Nat.sub_add_cancel (by omega : 2≤m)] at h

#print axioms prepend
#print axioms moved
#print axioms gap
end Flush
