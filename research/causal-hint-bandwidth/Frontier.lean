import Steps
import Three
import Four
import Two
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J] {C : Book J}

theorem small_plan {tag : Bool → O} (inj : Function.Injective tag)
    (badly : ¬Wide C) :
    ∃ L : Book J, L⊆C ∧ L.Nonempty ∧ L.card≤4 ∧ Nonempty (Plan L O) := by
  unfold Wide at badly
  push Not at badly
  obtain ⟨S,sub,live,big,bad⟩ := badly
  obtain ⟨H,inside,eq,nonempty,no,priv⟩ := extract live bad
  have allowed := Subset.trans inside sub
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨b,hb,ba,_⟩ := misses no ha ha
  obtain ⟨c,hc,ca,cb⟩ := misses no ha hb
  by_cases four : ∃ d∈H, d≠a ∧ d≠b ∧ d≠c
  · obtain ⟨d,hd,da,db,dc⟩ := four
    have group : quad a b c d ⊆ C := by
      intro w m
      simp only [quad,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact allowed ha
      · exact allowed hb
      · exact allowed hc
      · exact allowed hd
    obtain ⟨p⟩ := binary_four inj priv ha hb hc hd ba ca cb da db dc
    refine ⟨_,group,⟨a,by simp [quad]⟩,?_,⟨p⟩⟩
    unfold quad
    have l := card_insert_le a ({b,c,d} : Book J)
    have m := card_insert_le b ({c,d} : Book J)
    have n := card_insert_le c ({d} : Book J)
    rw [card_singleton] at n
    omega
  have trio_only : H=trio a b c := by
    ext w
    simp only [trio,mem_insert,mem_singleton]
    grind
  rw [trio_only] at eq no allowed
  have more : 4≤width (trio a b c) := by rwa [width,eq]
  obtain ⟨x,y,z⟩ := trio_bad no
  obtain ⟨p⟩ := binary_three inj x y z more
  refine ⟨_,allowed,⟨a,by simp [trio]⟩,?_,⟨p⟩⟩
  unfold trio
  have l := card_insert_le a ({b,c} : Book J)
  have m := card_insert_le b ({c} : Book J)
  rw [card_singleton] at m
  omega

theorem necessary_two {tag : Bool → O} (inj : Function.Injective tag)
    (test : OneTest C O) : Wide C := by
  by_contra bad
  obtain ⟨L,sub,live,_,⟨plan⟩⟩ := small_plan inj bad
  exact violates inj plan sub live test

theorem binary_frontier (pair : Paired O) {tag : Bool → O} (inj : Function.Injective tag) :
    (NoPrice C O ↔ Wide C) ∧ (OneTest C O ↔ Wide C) := by
  exact ⟨⟨fun h => necessary_two inj (restrict_one h),paired_price pair⟩,
    ⟨necessary_two inj,fun h => restrict_one (paired_price pair h)⟩⟩

theorem bool_frontier : (NoPrice C Bool ↔ Wide C) ∧ (OneTest C Bool ↔ Wide C) :=
  binary_frontier paired_bool (tag:=id) Function.injective_id

theorem four_suffice :
    Wide C ↔ ∀ S : Book J, S⊆C → S.Nonempty → S.card≤4 → 4≤width S → Bridge S := by
  constructor
  · exact fun h S sub live _ big => h S sub live big
  intro test
  by_contra bad
  obtain ⟨L,sub,live,small,⟨plan⟩⟩ := small_plan (tag:=@id Bool) Function.injective_id bad
  have good : Wide L := by
    intro S inside h big
    exact test _ (Subset.trans inside sub) h ((card_le_card inside).trans small) big
  exact violates (tag:=id) Function.injective_id plan (Subset.refl _) live (bool_frontier.2.mpr good)

theorem two_tags {u v : O} (ne : u≠v) :
    ∃ f : Bool → O, Function.Injective f := by
  refine ⟨fun b => if b then u else v,?_⟩
  rintro (_|_) (_|_) h <;> simp [ne,Ne.symm ne] at h ⊢

theorem rich_needed (many : ¬Paired O) (test : OneTest C O) : Triple C := by
  unfold Paired at many
  push Not at many
  obtain ⟨u,v,z,uv,uz,vz⟩ := many
  obtain ⟨tag,inj⟩ := two_tags uv
  intro a ha b hb c hc
  by_contra! no
  obtain ⟨p⟩ := ternary_three uv uz vz no.2.2 no.2.1 no.1
  have group : trio a b c⊆C := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  exact violates inj p group ⟨a,by simp [trio]⟩ test

theorem rich_frontier (many : ¬Paired O) :
    (NoPrice C O ↔ Triple C) ∧ (OneTest C O ↔ Triple C) := by
  have good (h : Triple C) : NoPrice C O := fun X => span_to_universal (diameter h) X O
  exact ⟨⟨fun h => rich_needed many (restrict_one h),good⟩,
    ⟨rich_needed many,fun h => restrict_one (good h)⟩⟩

theorem ternary_frontier : (NoPrice C (Fin 3) ↔ Triple C) ∧ (OneTest C (Fin 3) ↔ Triple C) :=
  rich_frontier (by unfold Paired;decide)

theorem thin_alphabet (h : ∀ u v : O, u=v) : NoPrice C O := by
  rintro X P T ⟨q,ok⟩
  have uniq (x : Truth J) (hx : x∈C) (y : Truth J) (hy : y∈C) : x=y := by
    obtain ⟨u,rfl⟩ := P.full x hx
    obtain ⟨v,rfl⟩ := P.full y hy
    have same_end := ok.causal T u v (fun _ _ => h _ _)
    rw [ok.done,ok.done] at same_end
    funext j
    apply (belongs _ _ _).mp
    rw [same_end]
    exact (belongs _ _ _).mpr rfl
  have all : Triple C := by
    intro a ha b hb c hc
    exact Or.inl (fun _ _ => congrFun (uniq c hc a ha) _)
  exact protect_all (diameter all) ok

theorem one_is_enough : NoPrice C O ↔ OneTest C O := by
  refine ⟨restrict_one,?_⟩
  intro ok
  by_cases thin : ∀ u v : O, u=v
  · exact thin_alphabet thin
  push Not at thin
  obtain ⟨u,v,ne⟩ := thin
  obtain ⟨tag,inj⟩ := two_tags ne
  by_cases two : Paired O
  · exact paired_price two (necessary_two inj ok)
  · exact (rich_frontier two).1.mpr (rich_needed two ok)

#print axioms small_plan
#print axioms necessary_two
#print axioms binary_frontier
#print axioms bool_frontier
#print axioms four_suffice
#print axioms two_tags
#print axioms rich_needed
#print axioms rich_frontier
#print axioms ternary_frontier
#print axioms thin_alphabet
#print axioms one_is_enough
end Reveal
