import Evidence
import GraphFacts
import Margins
import Widths
namespace Patch
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]
variable {N : Graph} {T : ℕ}

theorem implementation (reg : Regular N) (K : Type) [Fintype K] [DecidableEq K]
    {c : ℕ} (bound : Narrow N c) (budget : price (Twin K) c≤T) :
    Nonempty (Plan 1 T (jobs (Twin K) N)) := by
  apply build (support reg).sourced
  obtain ⟨p,ok⟩ := reverse_schedule (Twin K) bound
  exact ⟨p,fun k h => (ok k h).trans (Nat.succ_le_succ budget)⟩

theorem proof_only (reg : Regular N) (K : Type) [Fintype K] [DecidableEq K] :
    Nonempty (Identify 1 T (mixed N : Target (Row K) (Row K))) ↔
    3 * Fintype.card (Row K) ≤ T := by
  rw [identify_price (support reg),need,Nat.mul_comm]

theorem uniform_rows (reg : Regular N) (x : Row K) :
    (jobs (Twin K) N x).card=5*Fintype.card (Twin K)+1 ∧
    (univ.filter fun y : Row K => x∈jobs (Twin K) N y).card=5*Fintype.card (Twin K)+1 := by
  have eq : (univ.filter fun y : Row K => x∈jobs (Twin K) N y)=jobs (Twin K) N x := by
    ext y
    rw [mem_filter,job_symm reg y x]
    simp
  rw [eq,graph_weight reg]
  exact ⟨rfl,rfl⟩

variable [Nonempty K]

theorem ring_exact (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] :
    (∃ P, Works 1 T (mixed ring32 : Target (Row K) (Row K)) P) ↔ price (Twin K) 5 ≤ T := by
  constructor
  · intro feasible
    exact first_bound ring32_regular ((exact_deadline (support ring32_regular)).mp feasible)
  · intro h
    obtain ⟨D⟩ := implementation ring32_regular K ring32_narrow h
    exact ⟨_,sufficient (support ring32_regular) D⟩

theorem cube_exact (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] :
    (∃ P, Works 1 T (mixed cube32 : Target (Row K) (Row K)) P) ↔ price (Twin K) 6 ≤ T := by
  constructor
  · intro feasible
    exact second_bound cube32_regular cube32_dilates
      ((exact_deadline (support cube32_regular)).mp feasible)
  · intro h
    obtain ⟨D⟩ := implementation cube32_regular K cube32_narrow h
    exact ⟨_,sufficient (support cube32_regular) D⟩

theorem gap (K : Type) [Fintype K] :
    price (Twin K) 6 = price (Twin K) 5 + 2 * Fintype.card K := by
  simp only [price,Twin,Fintype.card_prod,Fintype.card_bool]
  omega

theorem concrete :
    (Nonempty (Identify 1 T (mixed ring32 : Target (Row Unit) (Row Unit))) ↔ 192≤T) ∧
    (Nonempty (Identify 1 T (mixed cube32 : Target (Row Unit) (Row Unit))) ↔ 192≤T) ∧
    ((∃ P, Works 1 T (mixed ring32 : Target (Row Unit) (Row Unit)) P) ↔ 202≤T) ∧
    ((∃ P, Works 1 T (mixed cube32 : Target (Row Unit) (Row Unit)) P) ↔ 204≤T) := by
  rw [proof_only ring32_regular,proof_only cube32_regular,ring_exact,cube_exact]
  simp [price,Row,Twin,Node,G]

#print axioms implementation
#print axioms proof_only
#print axioms uniform_rows
#print axioms ring_exact
#print axioms cube_exact
#print axioms gap
#print axioms concrete
end Patch
