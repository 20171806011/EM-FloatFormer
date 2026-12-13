import Deadline
namespace Patch
open Finset

abbrev G := Fin 32
abbrev Graph := G → Finset G
abbrev Node (K : Type) := G × K

structure Regular (N : Graph) : Prop where
  no : ∀ i, i∉N i
  sym : ∀ i j, i∈N j ↔ j∈N i
  degree : ∀ i, (N i).card=5

variable {K : Type} [Fintype K] [DecidableEq K] {N : Graph}

def expand (K : Type) [Fintype K] (S : Finset G) : Finset (Node K) := S ×ˢ univ
def jobs (K : Type) [Fintype K] [DecidableEq K] (N : Graph) (x : Node K) :=
  insert x (expand K (N x.1))

omit [DecidableEq K] in
theorem expanded (K : Type) [Fintype K] (S : Finset G) :
    (expand K S).card=S.card * Fintype.card K := by simp [expand]

omit [DecidableEq K] in
theorem node_count (K : Type) [Fintype K] :
    Fintype.card (Node K)=32*Fintype.card K := by simp [Node,G]

theorem mem_jobs (i j : Node K) :
    j∈jobs K N i ↔ j=i ∨ j.1∈N i.1 := by simp [jobs,expand]

theorem graph_weight (reg : Regular N) (i : Node K) :
    (jobs K N i).card=5*Fintype.card K+1 := by
  have out : i∉expand K (N i.1) := by simp [expand,reg.no]
  rw [jobs,card_insert_of_notMem out,expanded,reg.degree]

theorem job_symm (reg : Regular N) (i j : Node K) :
    j∈jobs K N i ↔ i∈jobs K N j := by
  rw [mem_jobs,mem_jobs,eq_comm,reg.sym]

theorem collect (N : Graph) (U : Finset (Node K)) :
    U.biUnion (jobs K N) = U ∪ expand K ((U.image Prod.fst).biUnion N) := by
  ext j
  simp only [mem_biUnion,mem_jobs,mem_union,expand,mem_product,mem_image,mem_univ,and_true]
  constructor
  · rintro ⟨i,m,eq|inN⟩
    · exact Or.inl (eq ▸ m)
    · exact Or.inr ⟨i.1,⟨i,m,rfl⟩,inN⟩
  · rintro (m|⟨x,⟨i,a,rfl⟩,b⟩)
    · exact ⟨j,m,Or.inl rfl⟩
    · exact ⟨i,a,Or.inr b⟩

/-- Excess groups beyond those already fully present below index m. -/
def spill (N : Graph) (m : G) :=
  ((univ.filter (fun x => x.val≤m.val)).biUnion N) \
    (univ.filter fun x : G => x.val<m.val)

def Narrow (N : Graph) (c : ℕ) := ∀ m, (spill N m).card ≤ c+2*m.val

def Dilates (N : Graph) :=
  ∀ x y, x ≠ y → 8 ≤ (N x ∪ N y).card ∧ (x∈N y → 10 ≤ (N x ∪ N y).card)

#print axioms expanded
#print axioms node_count
#print axioms mem_jobs
#print axioms graph_weight
#print axioms job_symm
#print axioms collect
end Patch
