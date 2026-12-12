import Binary
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S H C : Book J} {b : ℕ} {a z : Truth J} {p : J × Bool}
open scoped Classical

/-- A support whose physical center buys a whole tick at batch size b. -/
def Bad (S : Book J) (b : ℕ) :=
  S.Nonempty ∧ ∃ Q r, Fits S Q (b*r) ∧ b*r<width S

def Critical (H : Book J) (b : ℕ) :=
  Bad H b ∧ ∀ S : Book J, S⊂H → ¬Bad S b

def Local (C : Book J) (b k : ℕ) :=
  ∀ S : Book J, S⊆C → S.card≤k → ¬Bad S b

theorem no_bad : Cuts C b ↔ ∀ S : Book J, S⊆C → ¬Bad S b := by
  constructor
  · rintro h U sub ⟨live,Q,r,fit,gap⟩
    exact gap.not_ge (h _ sub live Q r fit)
  intro h U sub live Q r fit
  exact le_of_not_gt (fun bad => h _ sub ⟨live,Q,r,fit,bad⟩)

theorem select_critical (fail : ¬Cuts C b) : ∃ H⊆C, Critical H b := by
  rw [no_bad] at fail
  push Not at fail
  obtain ⟨S,sub,ok⟩ := fail
  let K := C.powerset.filter fun T => Bad T b
  have live : K.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,ok⟩⟩
  obtain ⟨L,h,least⟩ := exists_min_image K card live
  have m := mem_powerset.mp (mem_filter.mp h).1
  refine ⟨L,m,(mem_filter.mp h).2,?_⟩
  intro R below bad
  have inK : R∈K := mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans below.1 m),bad⟩
  exact (card_lt_card below).not_ge (least R inK)

theorem bad_many (bad : Bad H b) : 1<H.card := by
  obtain ⟨⟨w,m⟩,Q,r,fit,short⟩ := bad
  by_contra! small
  have g : Bridge H := by
    refine ⟨w,m,w,m,?_⟩
    intro u k j _
    exact congrFun (card_le_one.mp small u k w m) j
  exact short.not_ge (from_span g fit)

theorem erase_live (bad : Bad H b) (w : Truth J) : (H.erase w).Nonempty := by
  obtain ⟨u,g,t⟩ := exists_mem_ne (bad_many bad) w
  exact ⟨u,mem_erase.mpr ⟨t,g⟩⟩

/-- The positions that become common exactly when w is removed. Each is
a physical branch accepted by every other word and rejected by w. -/
def fresh (H : Book J) (w : Truth J) : Board J := flats (H.erase w) \ flats H

theorem fresh_rule (x : a∈H) : p∈fresh H a ↔ p∉ideal a ∧ ∀ u∈H, u≠a → p∈ideal u := by
  constructor
  · intro m
    obtain ⟨good,no⟩ := mem_sdiff.mp m
    have rest (u : Truth J) (h : u∈H) (ne : u≠a) : p∈ideal u :=
      sub_flat (mem_erase.mpr ⟨ne,h⟩) good
    refine ⟨?_,rest⟩
    intro y
    apply no
    apply (in_flats _ _).mpr
    intro u h
    by_cases e : u=a
    · rwa [e]
    exact rest u h e
  · rintro ⟨bad,rest⟩
    refine mem_sdiff.mpr ⟨(in_flats _ _).mpr ?_,fun g => bad (sub_flat x g)⟩
    intro u h
    exact rest _ (mem_erase.mp h).2 (mem_erase.mp h).1

theorem count_fresh (bad : Bad H b) (_m : a∈H) :
    width (H.erase a)+(fresh H a).card=width H := by
  have l := balance bad.1
  have r := balance (erase_live bad a)
  have k := card_sdiff_add_card_eq_card (smaller (erase_subset a H))
  unfold fresh
  omega

theorem essential (h : Critical H b) (m : a∈H) : 1≤(fresh H a).card := by
  have n := count_fresh h.1 m
  by_contra! miss
  apply h.2 _ (erase_ssubset m)
  obtain ⟨_,Q,r,fit,short⟩ := h.1
  exact ⟨erase_live h.1 _,Q,r,fun _ g => fit _ (erase_subset _ _ g),by omega⟩

#print axioms no_bad
#print axioms select_critical
#print axioms bad_many
#print axioms erase_live
#print axioms fresh_rule
#print axioms count_fresh
#print axioms essential
end Reveal
