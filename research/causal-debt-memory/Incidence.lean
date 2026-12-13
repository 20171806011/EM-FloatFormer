import Tangent
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U N : Finset L} {F : Family L} {v : L}

def neighbors (U : Finset L) (F : Family L) (v : L) :=
  U.filter fun j => j≠v ∧ ({v,j} : Finset L)∈F

def closed (U : Finset L) (F : Family L) (v : L) := insert v (neighbors U F v)

def internal (F : Family L) (U : Finset L) := F.filter fun D => D⊆U

theorem block_sub (F : Family L) (m : v∈U) : closed U F v ⊆ U :=
  insert_subset m (filter_subset _ _)

theorem block_size (U : Finset L) (F : Family L) (v : L) :
    (closed U F v).card=(neighbors U F v).card+1 := by
  rw [closed,card_insert_of_notMem]
  simp [neighbors]

theorem charge (U : Finset L) (F : Family L) (v : L) (N : Finset L) (m : v∈N) :
    (neighbors U F v).card≤((F \ internal F (U \ N)).filter fun D => v∈D).card := by
  let e := fun j => ({v,j} : Finset L)
  have inj : Set.InjOn e ↑(neighbors U F v) := by
    intro i h j _ a
    have ne := (mem_filter.mp h).2.1
    have u : i∈e j := by rw [←a];simp [e]
    simpa [e,ne] using u
  have sub : (neighbors U F v).image e⊆
      (F \ internal F (U \ N)).filter fun D => v∈D := by
    intro D h
    obtain ⟨j,n,rfl⟩ := mem_image.mp h
    have hit : v∈e j := mem_insert_self _ _
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp n).2.2,?_⟩,hit⟩
    intro p
    exact (mem_sdiff.mp ((mem_filter.mp p).2 hit)).2 m
  have h := card_le_card sub
  rwa [card_image_iff.mpr inj] at h

theorem count_twice (N : Finset L) (F : Family L) (uniform : Uniform F 2) :
    (∑ i∈N,(F.filter fun D => i∈D).card)≤2*F.card := by
  calc
    _ = ∑ i∈N,∑ D∈F,if i∈D then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro i _
      rw [card_eq_sum_ones,sum_filter]
    _ = ∑ D∈F,∑ i∈N,if i∈D then 1 else (0:ℕ) := sum_comm
    _ ≤ ∑ _D∈F,2 := by
      apply sum_le_sum
      intro D m
      have sub : N.filter (fun i => i∈D)⊆D := fun _ g => (mem_filter.mp g).2
      have h := card_le_card sub
      rw [uniform D m,card_eq_sum_ones,sum_filter] at h
      exact h
    _ = _ := by simp [Nat.mul_comm]

/-- Include the least-degree vertex and all of its neighbors. On deleting
that block, the pairs removed number at least one full block's pair count. -/
theorem delete_count (u : Uniform F 2) (m : v∈U)
    (low : ∀ i∈U,(neighbors U F v).card≤(neighbors U F i).card) :
    (closed U F v).card.choose 2+(internal F (U \ closed U F v)).card≤F.card := by
  let N := closed U F v
  let G := internal F (U \ N)
  let d := (neighbors U F v).card
  have sub : G⊆F := filter_subset _ _
  have h : N.card*d≤2*(F \ G).card := by
    calc
      _ = ∑ _i∈N,d := by simp
      _ ≤ ∑ i∈N,((F \ G).filter fun D => i∈D).card := by
        apply sum_le_sum
        intro i a
        exact (low i (block_sub F m a)).trans (charge U F i N a)
      _ ≤ _ := count_twice _ _ (fun _ a => u _ (mem_sdiff.mp a).1)
  have e : N.card=d+1 := block_size _ _ _
  have p := card_le_card sub
  rw [e,←twice_pairs,card_sdiff_of_subset sub] at h
  change N.card.choose 2+G.card≤F.card
  rw [e]
  omega

#print axioms block_sub
#print axioms block_size
#print axioms charge
#print axioms count_twice
#print axioms delete_count
end Flush
