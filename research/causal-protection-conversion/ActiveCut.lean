import AfterReceipt
import ProtectedSlots
namespace Reveal
open Finset
open scoped Classical
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {P : Process S X O} {U : Supply} {s t T : ℕ}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {q : X → ℕ → J → K} {x : X}

noncomputable def pending (P : Process S X O) (x : X) (t : ℕ) :=
  univ \ ready P x t

theorem pending_size (P : Process S X O) (x : X) (t : ℕ) :
    (pending P x t).card=width (cell P x t) := (directions _ _ _).symm

theorem both_signs {j : J} (jv : j∈pending P x t) (c : Bool) :
    ∃ y, same P t x y ∧ P.goal y j=c := by
  by_cases h : P.goal x j=c
  · exact ⟨x,fun _ _ => rfl,h⟩
  by_contra! none
  apply (mem_sdiff.mp jv).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro w inC
  obtain ⟨y,e,rfl⟩ := (mem_filter.mp inC).2
  specialize none y e
  cases c <;> cases g : P.goal x j <;> cases f : P.goal y j <;> simp_all

omit [DecidableEq J] in
theorem soft_interval (ok : SoftOn P U T q) (x : X) (start : s≤t) (stop : t≤T) :
    gap (q x s) (q x t)+(U s:K)≤U t := by
  induction t,start using Nat.le_induction with
  | base => simp [gap]
  | succ i _ ih =>
    have a := ih (by omega)
    have b := ok.speed x i stop
    have c := gap_triangle (q x s) (q x i) (q x (i+1))
    rw [←add_slots U i,Nat.cast_add]
    linarith

omit [DecidableEq J] in
theorem soft_past (ok : SoftOn P U T q) (x : X) (le : t≤T) :
    (∑ j, |q x t j|)≤(U t:K) := by
  have a := soft_interval ok x (Nat.zero_le t) le
  simpa [ok.init,U.zero,gap] using a

omit [DecidableEq J] in
theorem soft_future (ok : SoftOn P U T q) (x : X) (le : t≤T) :
    cost (q x t) (P.goal x)≤((U T-U t : ℕ) : K) := by
  have a := soft_interval ok x le (le_refl _)
  rw [ok.done,target_gap (ok.within _ _ le)] at a
  rw [Nat.cast_sub (U.mono le)]
  exact le_sub_iff_add_le.mpr a

omit [DecidableEq J] in
theorem soft_size (ok : SoftOn P U T q) (x : X) : Fintype.card J≤U T := by
  have a := soft_future ok x (Nat.zero_le T)
  simpa [ok.init,U.zero,cost,loss] using a

def mass (z : J → K) (A : Finset J) := ∑ j∈A, |z j|

/-- Only uncertain rows are charged in the mass. The future cost still
includes all fixed rows, even if a source has not touched them yet. -/
structure Cut (A : Finset J) (z : J → K) (p r : ℕ) : Prop where
  inside : box z
  budget : mass z A≤(p:K)
  alternatives : ∀ j∈A, ∀ c, ∃ w : Truth J, w j=c ∧ cost z w≤(r:K)

theorem extract_cut (ok : SoftOn P U T q) (x : X) (le : t≤T) :
    Cut (pending P x t) (q x t) (U t) (U T-U t) := by
  refine ⟨ok.within x t le,?_,?_⟩
  · apply le_trans _ (soft_past ok x le)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  intro j m c
  obtain ⟨y,h,a⟩ := both_signs m c
  refine ⟨P.goal y,a,?_⟩
  rw [ok.causal _ _ _ h]
  exact soft_future ok y le

#print axioms pending_size
#print axioms both_signs
#print axioms soft_interval
#print axioms soft_past
#print axioms soft_future
#print axioms soft_size
#print axioms extract_cut
end Reveal
