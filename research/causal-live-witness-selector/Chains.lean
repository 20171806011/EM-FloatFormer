import Conflict
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

variable {d : U → U → ℕ} {h : ℕ} {M : Machine I U} {C : U → World I → Prop}

/-- The same live world may be represented at several states. The image of
all legal members of one chain under an instruction must fit one nearby chain. -/
structure Closed (d : U → U → ℕ) (h : ℕ) (C : U → World I → Prop) : Prop where
  cover : ∀ x, active x → ∃ u, C u x
  live : ∀ u x, C u x → active x
  chain : ∀ u x y, C u x → C u y → compatible x y
  next : ∀ u i, ∃ t, d u t≤h ∧ ∀ x, C u x → active (dropAt x i) → C t (dropAt x i)

def reached (M : Machine I U) (u : U) (y : World I) :=
  active y ∧ ∃ x w, run M x w=u ∧ after x w=y

theorem from_history (ok : reusable M) {u : U} {y : World I}
    (a : reached M u y) (k : ℕ) : continuation M u y k := by
  obtain ⟨_,x,v,rfl,rfl⟩ := a
  intro w _ valid
  have g := ok x (v++w) (by rwa [after_append])
  rwa [after_append,run,List.foldl_append] at g

theorem histories_closed (ok : reusable M) (budget : paid M d h) :
    Closed d h (reached M) := by
  constructor
  · intro x alive
    exact ⟨M.start x,alive,x,[],rfl,empty_word x⟩
  · exact fun _ _ a => a.1
  · intro u x y a b
    exact forced_chain a.1 b.1 (from_history ok a _) (from_history ok b _) (le_refl _)
  · intro u i
    refine ⟨M.step u i,budget u i,?_⟩
    rintro _ ⟨_,x,w,rfl,rfl⟩ live
    exact ⟨live,x,w++[i],next_state ..,by rw [after_append,after_one]⟩

theorem follow (rep : ∀ x, active x → C (M.start x) x)
    (keep : ∀ u i x, C u x → active (dropAt x i) → C (M.step u i) (dropAt x i))
    (x : World I) (w : List I) (live : active (after x w)) :
    C (run M x w) (after x w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [empty_word] at live ⊢
    exact rep x live
  | append_singleton w i ih =>
    rw [after_append,after_one] at live ⊢
    rw [next_state]
    exact keep _ _ _ (ih (earlier_one live)) live

omit [DecidableEq I] in
theorem common_witness [Fintype I] [Nonempty I]
    (live : ∀ u x, C u x → active x)
    (chain : ∀ u x y, C u x → C u y → compatible x y) (u : U) :
    ∃ z, ∀ x, C u x → honest x z := by
  classical
  by_cases e : ∃ x, C u x
  · let S := univ.filter (C u)
    have non : S.Nonempty := by
      obtain ⟨x,a⟩ := e
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    obtain ⟨x,hx,least⟩ := exists_min_image S (fun t => t.2.card) non
    have ax := (mem_filter.mp hx).2
    obtain ⟨i,m⟩ := live u x ax
    refine ⟨(x.1,i),?_⟩
    intro y hy
    have le := least y (mem_filter.mpr ⟨mem_univ _,hy⟩)
    obtain ⟨g,sub|sub⟩ := chain u x y ax hy
    · exact ⟨g,sub m⟩
    · exact ⟨g,by rw [eq_of_subset_of_card_le sub le];exact m⟩
  · exact ⟨(false,Classical.choice ‹Nonempty I›),fun x a => (e ⟨x,a⟩).elim⟩

theorem realize [Fintype I] [Nonempty I] [Nonempty U] (ok : Closed d h C) :
    ∃ M : Machine I U, paid M d h ∧ reusable M := by
  classical
  have existsOld (x : World I) : ∃ u, active x → C u x := by
    by_cases yes : active x
    · obtain ⟨u,hx⟩ := ok.cover x yes
      exact ⟨u,fun _ => hx⟩
    · exact ⟨Classical.choice ‹Nonempty U›,fun a => (yes a).elim⟩
  choose E rep using existsOld
  choose T cost keep using ok.next
  choose D good using common_witness ok.live ok.chain
  let machine : Machine I U := ⟨E,T,D⟩
  exact ⟨machine,cost,fun x w a => good _ _ (follow (M:=machine) rep keep x w a)⟩

theorem closed_iff [Fintype I] [Nonempty I] [Nonempty U] :
    (∃ M : Machine I U, paid M d h ∧ reusable M) ↔
      ∃ C : U → World I → Prop, Closed d h C := by
  constructor
  · rintro ⟨M,cost,hits⟩
    exact ⟨reached M,histories_closed hits cost⟩
  · rintro ⟨C,hits⟩
    exact realize hits

#print axioms from_history
#print axioms histories_closed
#print axioms follow
#print axioms common_witness
#print axioms realize
#print axioms closed_iff
end Select
