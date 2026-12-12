import Remainder
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {C R I : Book J} {x y a b c d : Truth J}

def Slab (x y : Truth J) (I : Book J) :=
  width I=2 ∧ width (insert x I)≤3 ∧ width (insert y I)≤3

def Opposites (C : Book J) (x y : Truth J) (I : Book J) :=
  ∃ a b c d, I=quad a b c d ∧ Covers C a b ∧ Covers C c d ∧
    ∀ p∈({a,b} : Book J), ∀ q∈({c,d} : Book J),
      width (trio x p q)≤3 ∧ width (trio y p q)≤3

theorem two_shapes (ok : Wide C) (dim : width C=4) (hx : x∈C)
    (hy : y∈C) (xy : Covers C x y) (num : C.card=6) :
    Slab x y (inside C x y) ∨ Opposites C x y (inside C x y) := by
  let I := inside C x y
  have four : I.card=4 := by
    have s : I.card+2=C.card := inner_size hx hy (ends_differ (by omega) hx hy xy)
    omega
  by_cases free : Quiet C I
  · have live : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨d0,i,j⟩ := inner_quiet ok dim hx hy xy (Subset.refl I) live free
    have cap := size_bound live
    have lower : 2≤width I := by
      by_contra! small
      have n := Nat.pow_le_pow_right (by decide : 0<2) (show width I≤1 by omega)
      omega
    exact Or.inl ⟨le_antisymm d0 lower,i,j⟩
  right
  unfold Quiet at free
  push Not at free
  obtain ⟨a,ha,b,hb,ab⟩ := free
  have a0 := inner_sub C x y ha
  have b0 := inner_sub C x y hb
  have ne := ends_differ (by omega) a0 b0 ab
  have two : (inside I a b).card=2 := by
    have h := inner_size ha hb ne
    omega
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp two
  have hc : c∈inside I a b := by rw [eq];simp
  have hd : d∈inside I a b := by rw [eq];simp
  have cover := remaining ok dim hx hy xy ha hb ab hc hd cd
  have full : I=quad a b c d := by
    unfold quad
    rw [← eq]
    ext w
    simp only [mem_insert,inner]
    grind
  refine ⟨a,b,c,d,full,ab,cover,?_⟩
  intro p hp q hq
  rw [← eq] at hq
  obtain ⟨q0,qa,qb⟩ := (inner _).mp hq
  have p0 : p∈I := (insert_subset ha (singleton_subset_iff.mpr hb) : ({a,b} : Book J)⊆I) hp
  have p1 := inner_sub C x y p0
  have q1 := inner_sub C x y q0
  have off : ¬Covers C p q := by
    intro h
    rcases mem_insert.mp hp with rfl|z
    · exact qb (sole h ab q1 b0)
    · obtain rfl := mem_singleton.mp z
      exact qa (sole h (covers_swap ab) q1 a0)
  have quiet := pair_quiet (by omega) p1 q1 off
  exact (inner_quiet ok dim hx hy xy (insert_subset p0 (singleton_subset_iff.mpr q0))
    ⟨_,mem_insert_self _ _⟩ quiet).2

omit [DecidableEq J] in
theorem one_from (ab : Covers C a b) (g : Quiet C R) :
    ∃ u∈({a,b} : Book J), ∀ w∈R, w=a ∨ w=b → w=u := by
  by_cases m : a∈R
  · have no : b∉R := fun k => g _ m _ k ab
    exact ⟨a,by simp,by grind⟩
  · exact ⟨b,by simp,by grind⟩

theorem shape_small (h : Slab x y I ∨ Opposites C x y I)
    (sub : R⊆I) (g : Quiet C R) :
    width (insert x R)≤3 ∧ width (insert y R)≤3 := by
  rcases h with f|⟨a,b,c,d,eq,ab,cd,bound⟩
  · exact ⟨(width_mono (insert_subset_insert _ sub)).trans f.2.1,
      (width_mono (insert_subset_insert _ sub)).trans f.2.2⟩
  obtain ⟨u,m,um⟩ := one_from ab g
  obtain ⟨v,n,vn⟩ := one_from cd g
  have incl : R⊆({u,v} : Book J) := by
    intro w k
    have t := sub k
    rw [eq] at t
    simp only [quad,mem_insert,mem_singleton] at t ⊢
    grind
  exact ⟨(width_mono (insert_subset_insert _ incl)).trans (bound _ m _ n).1,
    (width_mono (insert_subset_insert _ incl)).trans (bound _ m _ n).2⟩

theorem shape_safe (xy : Covers C x y)
    (h : Slab x y (inside C x y) ∨ Opposites C x y (inside C x y)) : Wide C := by
  intro S sub _ big
  by_contra no
  have free : Quiet C S := fun u m v n span => no ⟨u,m,v,n,fun w k => span _ (sub k)⟩
  let R := S∩inside C x y
  have k : Quiet C R := fun u m v n => free u (mem_inter.mp m).1 v (mem_inter.mp n).1
  obtain ⟨l,r⟩ := shape_small h (show R⊆inside C x y from inter_subset_right) k
  by_cases present : x∈S
  · have absent : y∉S := fun sy => free _ present _ sy xy
    have small : S⊆insert x R := by
      intro w p
      by_cases e : w=x
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_inter.mpr ⟨p,(inner _).mpr
        ⟨sub p,e,fun z => absent (z ▸ p)⟩⟩)
    exact (by omega : ¬4≤3) (big.trans ((width_mono small).trans l))
  have small : S⊆insert y R := by
    intro w p
    by_cases e : w=y
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (mem_inter.mpr ⟨p,(inner _).mpr
      ⟨sub p,fun z => present (z ▸ p),e⟩⟩)
  exact (by omega : ¬4≤3) (big.trans ((width_mono small).trans r))

theorem normalized_four (dim : width C=4) (hx : x∈C) (hy : y∈C)
    (xy : Covers C x y) (num : C.card=6) :
    NoPrice C Bool ↔ Slab x y (inside C x y) ∨ Opposites C x y (inside C x y) := by
  rw [bool_frontier.1]
  exact ⟨fun h => two_shapes h dim hx hy xy num,shape_safe xy⟩

#print axioms two_shapes
#print axioms one_from
#print axioms shape_small
#print axioms shape_safe
#print axioms normalized_four
end Reveal
