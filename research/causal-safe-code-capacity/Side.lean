import Anchors
namespace Reveal
open Finset
variable {J : Type} {C R : Book J} {x y a b c : Truth J}

/-- No pair in R spans the full ambient code C. -/
def Quiet (C R : Book J) := ∀ u∈R, ∀ v∈R, ¬Covers C u v

theorem covers_swap (h : Covers C x y) : Covers C y x :=
  fun w g => swap.mp (h w g)

theorem sole (h : Covers C x y) (g : Covers C x a) (hy : y∈C) (ha : a∈C) : y=a := by
  funext j
  by_cases e : x j=y j
  · exact e.symm.trans (h _ ha j e).symm
  by_cases f : x j=a j
  · exact False.elim (e (g _ hy j f).symm)
  exact opposite _ _ _ e f

variable [Fintype J]

def inside (C : Book J) (x y : Truth J) := (C.erase x).erase y

theorem inner (w : Truth J) : w∈inside C x y ↔ w∈C ∧ w≠x ∧ w≠y := by
  simp only [inside,mem_erase]
  tauto

theorem insert_quiet (hx : x∈C) (hy : y∈C) (h : Covers C x y) (ne : x≠y)
    (sub : R⊆inside C x y) (g : Quiet C R) : Quiet C (insert x R) := by
  have notopp (u : Truth J) (m : u∈R) : ¬Covers C x u := by
    obtain ⟨k,_,n⟩ := (inner _).mp (sub m)
    exact fun t => n (sole h t hy k).symm
  intro u p v q s
  rcases mem_insert.mp p with rfl|mu <;> rcases mem_insert.mp q with rfl|mv
  · exact ne (sole h s hy hx).symm
  · exact notopp _ mv s
  · exact notopp _ mu (covers_swap s)
  · exact g _ mu _ mv s

theorem inner_sub (C : Book J) (x y : Truth J) : inside C x y ⊆ C :=
  fun w m => ((inner w).mp m).1

theorem inner_swap (C : Book J) (x y : Truth J) : inside C x y=inside C y x := by
  ext w
  rw [inner,inner]
  tauto

theorem inner_size (hx : x∈C) (hy : y∈C) (ne : x≠y) :
    (inside C x y).card+2=C.card := by
  unfold inside
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
  have big := card_pos.mpr (show (C.erase x).Nonempty from
    ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩⟩)
  rw [card_erase_of_mem hx] at big
  omega

variable [DecidableEq J]

theorem ends_differ (n : 0<width C) (hx : x∈C) (hy : y∈C)
    (h : Covers C x y) : x≠y := by
  intro e
  subst y
  rw [←dimension hx hx h] at n
  simp [diff] at n

theorem poles (h : Covers C x y) (live : C.Nonempty) (r : R.Nonempty) :
    width C+width R ≤ width (insert x R)+width (insert y R) := by
  let U := insert x R
  let V := insert y R
  have hx : x∈U := mem_insert_self _ _
  have hy : y∈V := mem_insert_self _ _
  have both : active R ⊆ active U ∩ active V :=
    subset_inter (active_mono (subset_insert _ _)) (active_mono (subset_insert _ _))
  have together : active C ⊆ active U ∪ active V := by
    obtain ⟨w,m⟩ := r
    intro j g
    by_contra miss
    have p : j∉active U := fun e => miss (mem_union_left _ e)
    have q : j∉active V := fun e => miss (mem_union_right _ e)
    have s := fixed_at p hx (mem_insert_of_mem m)
    have t := fixed_at q hy (mem_insert_of_mem m)
    exact (in_diff _ _ _).mp (covers_diff h g) (s.trans t.symm)
  have n := Nat.add_le_add (card_le_card together) (card_le_card both)
  rw [card_union_add_card_inter,active_card live,active_card r,active_card ⟨_,hx⟩,
    active_card ⟨_,hy⟩] at n
  exact n

theorem quiet_small (good : Wide C) (d : width C=4) (sub : R⊆C) (live : R.Nonempty)
    (no : Quiet C R) : width R≤3 := by
  by_contra! e
  obtain ⟨a,m,b,k,h⟩ := good _ sub live e
  exact no _ m _ k (lift_cover sub live (by omega) h)

theorem inner_quiet (good : Wide C) (d : width C=4)
    (hx : x∈C) (hy : y∈C) (h : Covers C x y)
    (sub : R⊆inside C x y) (r : R.Nonempty) (no : Quiet C R) :
    width R≤2 ∧ width (insert x R)≤3 ∧ width (insert y R)≤3 := by
  have ne := ends_differ (by omega) hx hy h
  have all := Subset.trans sub (inner_sub _ _ _)
  have l := quiet_small good d (insert_subset hx all) ⟨x,mem_insert_self _ _⟩
    (insert_quiet hx hy h ne sub no)
  rw [inner_swap] at sub
  have t := quiet_small good d (insert_subset hy all) ⟨y,mem_insert_self _ _⟩
    (insert_quiet hy hx (covers_swap h) ne.symm sub no)
  have f := poles h ⟨_,hx⟩ r
  exact ⟨by omega,l,t⟩

#print axioms covers_swap
#print axioms sole
#print axioms inner
#print axioms insert_quiet
#print axioms inner_sub
#print axioms inner_swap
#print axioms inner_size
#print axioms ends_differ
#print axioms poles
#print axioms quiet_small
#print axioms inner_quiet
end Reveal
