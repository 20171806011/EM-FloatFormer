import PairedPrice
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

def leftAddr : Addr 1 := fun _ => false
def exposed (z : Payload) : Scene ID 1 1 := ((leftAddr,z),outage (some 2))
def target (z : Payload) := word (leftAddr,z)

theorem differ_two {a b : Payload} (ne : a≠b) :
    2≤(ideal (target a) \ ideal (target b)).card := by
  rw [missed]
  have sub : ({Sum.inr a,Sum.inr b} : Finset (Wire 1))⊆diff (target a) (target b) := by
    intro j h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [in_diff,target,word,ne,Ne.symm ne]
  have g := card_le_card sub
  simpa [ne] using g

theorem shared_header (Q : Board (Wire 1)) (common : ∀ z,Q⊆ideal (target z)) : Q.card≤1 := by
  have sub : Q ⊆ {(Sum.inl 0,false)} := by
    rintro ⟨j,b⟩ m
    cases j with
    | inl i =>
      have e := (belongs _ _ _).mp (common (false,false) m)
      have a : (0 : Fin 1)=i := Subsingleton.elim _ _
      exact mem_singleton.mpr (Prod.ext (congrArg Sum.inl a.symm) e.symm)
    | inr z =>
      have e := (belongs _ _ _).mp (common z m)
      let u : Payload := (!z.1,z.2)
      have ne : z≠u := by
        intro eq
        have h := congrArg Prod.fst eq
        simp [u] at h
      have h := (belongs _ _ _).mp (common u m)
      have bad := e.trans h.symm
      simp [target,word,ne] at bad
  simpa using card_le_card sub

theorem clean_at_most_one (Q : Board (Wire 1)) (finish : ∀ z,dist Q (ideal (target z))≤3) :
    (univ.filter fun z => Q⊆ideal (target z)).card≤1 := by
  apply card_le_one.mpr
  intro a ma b mb
  by_contra ne
  have both : Q⊆ideal (target a) ∩ ideal (target b) :=
    subset_inter (mem_filter.mp ma).2 (mem_filter.mp mb).2
  have sizeQ := card_le_card both
  have book := card_sdiff_add_card_inter (ideal (target a)) (ideal (target b))
  rw [size,wire_count] at book
  have two := differ_two ne
  have small : Q.card≤3 := by omega
  have all (z : Payload) : Q⊆ideal (target z) := by
    have h := accounting Q (ideal (target z))
    rw [size,wire_count] at h
    have e := finish z
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have tiny := shared_header Q all
  have c := accounting Q (ideal (target a))
  rw [size,wire_count] at c
  have e := finish a
  omega

theorem same_exposure {p : Control ID 1 1} {R : ℕ}
    (ok : Legit (pair true) (H (pair true)) R p) (z : Payload) :
    same (receive (pair true) p) (C (pair true)) (exposed (false,false)) (exposed z) := by
  let F := outage (some 2)
  have lost : domains (pair true) leftAddr (path p (silent leftAddr F)) (pair true).length ⊆ F.val := by
    intro d m
    have hit := ((belongs_domain _ _ _ _ _).mp m).2
    have eq := (domain_label _ _ _).mp hit
    simpa [F,outage,leftAddr,tag] using eq
  apply compare ok (by rw [horizon];omega)
  exact masked ok le_rfl le_rfl lost z

/-- Uniform 8 worlds times 5 faults: three of the 40 are necessarily
contaminated at the gate cut itself, even without a read cap restriction. -/
theorem three_forced {p : Control ID 1 1} {R : ℕ}
    {q : Policy (Scene ID 1 1) (Wire 1)}
    (ok : Legit (pair true) (H (pair true)) R p)
    (endOn : EndOn (receive (pair true) p) (flatSupply 1) (H (pair true)) q) :
    3≤(univ.filter fun z => ¬q (exposed z) (C (pair true))⊆ideal (target z)).card := by
  let Q := q (exposed (false,false)) (C (pair true))
  have board (z : Payload) : Q=q (exposed z) (C (pair true)) :=
    endOn.causal _ _ _ (same_exposure ok z)
  have finish (z : Payload) : dist Q (ideal (target z))≤3 := by
    rw [board z]
    have g := remaining endOn (exposed z) (show C (pair true)≤H (pair true) by decide)
    change dist (q (exposed z) (C (pair true))) (ideal (target z))+7≤10 at g
    omega
  have size := clean_at_most_one Q finish
  have sums := card_filter_add_card_filter_not (s:=univ) (fun z => Q⊆ideal (target z))
  rw [card_univ,show Fintype.card Payload=4 by decide] at sums
  have eq : (univ.filter fun z => ¬q (exposed z) (C (pair true))⊆ideal (target z))=
      (univ.filter fun z => ¬Q⊆ideal (target z)) := by
    ext z
    simp only [mem_filter]
    rw [board z]
  rw [eq]
  omega

#print axioms differ_two
#print axioms shared_header
#print axioms clean_at_most_one
#print axioms same_exposure
#print axioms three_forced
end Reveal.Acquire.Outage
