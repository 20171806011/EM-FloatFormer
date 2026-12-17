import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Maps.Proper.Basic

/-! Product compactness for finite-valued rows on arbitrary alphabets.
Each test has a finite footprint; no topology on the alphabet L is used.
A failed hard constraint may have an empty acceptance set. -/

namespace FiniteTests

open Set

variable {L B I : Type} [Finite B] [TopologicalSpace B] [DiscreteTopology B]
variable (s : I → Finset L) (C : I → (L → B) → Set ℝ)

def localTests : Prop :=
  ∀ i f g, (∀ l ∈ s i, f l = g l) → C i f = C i g

def feasible : Set ℝ :=
  {e | ∃ f, ∀ i, e ∈ C i f}

variable (hl : localTests s C) (hc : ∀ i f, IsClosed (C i f))
include hl hc

omit [Finite B] in
theorem one_closed (i : I) :
    IsClosed {p : ℝ × (L → B) | p.1 ∈ C i p.2} := by
  classical
  apply IsClosed.mk
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  refine ⟨(Prod.fst ⁻¹' (C i p.2)ᶜ) ∩
    (⋂ l ∈ s i, {q : ℝ × (L → B) | q.2 l = p.2 l}), ?_, ?_, ?_⟩
  · rintro q ⟨hq,hq'⟩
    change q.1 ∉ C i q.2
    rw [hl i q.2 p.2 (fun l h => mem_iInter₂.mp hq' l h)]
    exact hq
  · apply IsOpen.inter ((hc i p.2).isOpen_compl.preimage continuous_fst)
    apply isOpen_biInter_finset
    intro l _
    have he : Continuous (fun q : ℝ × (L → B) => q.2 l) :=
      (show Continuous (fun f : L → B => f l) from continuous_apply l).comp continuous_snd
    exact (isOpen_discrete ({p.2 l} : Set B)).preimage he
  · exact ⟨hp,mem_iInter₂.mpr fun _ _ => rfl⟩

theorem feasible_closed : IsClosed (feasible C) := by
  have h : IsClosed (⋂ i, {p : ℝ × (L → B) | p.1 ∈ C i p.2}) :=
    isClosed_iInter fun i => one_closed s C hl hc i
  have proj := isClosedMap_fst_of_compactSpace _ h
  have eq : (Prod.fst '' (⋂ i, {p : ℝ × (L → B) | p.1 ∈ C i p.2})) = feasible C := by
    ext e
    constructor
    · rintro ⟨⟨e',f⟩,h',rfl⟩
      have hh := mem_iInter.mp h'
      exact ⟨f,hh⟩
    · rintro ⟨f,hf⟩
      exact ⟨(e,f),mem_iInter.mpr hf,rfl⟩
  rwa [eq] at proj

theorem infimum_attained (hne : (feasible C).Nonempty) (hlo : BddBelow (feasible C)) :
    ∃ f, ∀ i, sInf (feasible C) ∈ C i f :=
  (feasible_closed s C hl hc).csInf_mem hne hlo

/-- One global table iff every finite subalphabet admits one. -/
theorem finite_iff (e : ℝ) :
    e ∈ feasible C ↔ ∀ D : Finset L, ∃ f, ∀ i, s i ⊆ D → e ∈ C i f := by
  classical
  constructor
  · rintro ⟨f,h⟩ D
    exact ⟨f,fun i _ => h i⟩
  · intro h
    have hclosed : ∀ i, IsClosed {f | e ∈ C i f} := by
      intro i
      exact (one_closed s C hl hc i).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨f,_,hf⟩ := isCompact_univ.inter_iInter_nonempty _ hclosed (by
      intro u
      obtain ⟨f,hf⟩ := h (u.biUnion s)
      refine ⟨f,mem_univ _,mem_iInter₂.mpr ?_⟩
      intro i hi
      exact hf i (fun _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩))
    have hh := mem_iInter.mp hf
    exact ⟨f,hh⟩

end FiniteTests

#print axioms FiniteTests.one_closed
#print axioms FiniteTests.feasible_closed
#print axioms FiniteTests.infimum_attained
#print axioms FiniteTests.finite_iff

