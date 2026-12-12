import Delay
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def trio (a b c : Truth J) : Book J := {a,b,c}
def fixed (a b c : Truth J) := ideal a ∩ ideal b ∩ ideal c
def moves (a b c : Truth J) := Fintype.card J-(fixed a b c).card

theorem agreed (a b c : Truth J) (w : Truth J) (h : w∈trio a b c) :
    fixed a b c ⊆ ideal w := by
  simp only [trio,mem_insert,mem_singleton] at h
  intro p m
  simp only [fixed,mem_inter] at m
  rcases h with rfl|rfl|rfl
  · exact m.1.1
  · exact m.1.2
  · exact m.2

theorem fixed_size (a b c : Truth J) :
    (fixed a b c).card+moves a b c=Fintype.card J := by
  have m := card_le_card (agreed a b c a (by simp [trio]))
  rw [size] at m
  unfold moves
  omega

theorem outlier {a b c : Truth J} (bad : ¬Between b c a) :
    ∃ x, x∉ideal a ∧ x∈ideal b ∧ x∈ideal c := by
  unfold Between at bad
  push Not at bad
  obtain ⟨j,agree,diff⟩ := bad
  exact ⟨(j,b j),by simpa [belongs],(belongs _ _ _).mpr rfl,(belongs _ _ _).mpr agree.symm⟩

theorem majority_cap (a b c : Truth J) (q : Board J)
    (maj : ∀ p∈q, (p∈ideal a ∧ p∈ideal b) ∨
      (p∈ideal a ∧ p∈ideal c) ∨ (p∈ideal b ∧ p∈ideal c)) :
    q.card≤Fintype.card J := by
  have inj : Set.InjOn Prod.fst (↑q : Set (J×Bool)) := by
    rintro ⟨i,x⟩ u ⟨j,y⟩ v eq
    change i=j at eq
    subst j
    have p := maj (i,x) u
    have r := maj (i,y) v
    simp only [belongs] at p r
    grind
  rw [← card_image_of_injOn inj]
  exact card_le_univ _

theorem first_deal {a b c : Truth J}
    (x0 : ¬Between b c a) (y0 : ¬Between a c b) (z0 : ¬Between a b c) :
    ∃ q : Board J, q.card=(fixed a b c).card+3 ∧ q.card≤Fintype.card J ∧
      ∀ w∈trio a b c, (q \ ideal w).card≤1 := by
  obtain ⟨x,xa,xb,xc⟩ := outlier x0
  obtain ⟨y,yb,ya,yc⟩ := outlier y0
  obtain ⟨z,zc,za,zb⟩ := outlier z0
  let q := insert x (insert y (insert z (fixed a b c)))
  have ix : x∉insert y (insert z (fixed a b c)) := by
    simp only [mem_insert,fixed,mem_inter];grind
  have iy : y∉insert z (fixed a b c) := by
    simp only [mem_insert,fixed,mem_inter];grind
  have iz : z∉fixed a b c := by simp [fixed,zc]
  refine ⟨q,?_,?_,?_⟩
  · rw [show q=insert x (insert y (insert z (fixed a b c))) from rfl,
        card_insert_of_notMem ix, card_insert_of_notMem iy,card_insert_of_notMem iz]
  · apply majority_cap a b c
    intro p h
    simp only [q,mem_insert,fixed,mem_inter] at h
    grind
  · intro w h
    simp only [trio,mem_insert,mem_singleton] at h
    apply card_le_one.mpr
    intro u m v n
    simp only [mem_sdiff,q,mem_insert,fixed,mem_inter] at m n
    grind

theorem plain {a b c : Truth J} {T : ℕ} (budget : Fintype.card J+moves a b c ≤ T) :
    OnTime (trio a b c) (fixed a b c) T 0 := by
  have eq := fixed_size a b c
  constructor
  · omega
  · omega
  · intro w h
    have k := accounting (fixed a b c) (ideal w)
    rw [sdiff_eq_empty_iff_subset.mpr (agreed a b c w h),card_empty,size] at k
    omega
  · intro w h
    simp [sdiff_eq_empty_iff_subset.mpr (agreed a b c w h)]

theorem gamble {a b c : Truth J} {T : ℕ}
    (x0 : ¬Between b c a) (y0 : ¬Between a c b) (z0 : ¬Between a b c)
    (budget : Fintype.card J+moves a b c ≤ T+1) :
    ∃ q, OnTime (trio a b c) q T 1 := by
  obtain ⟨q,num,small,harm⟩ := first_deal x0 y0 z0
  have e := fixed_size a b c
  refine ⟨q,by omega,small,?_,harm⟩
  intro w h
  have g := harm w h
  have k := accounting q (ideal w)
  rw [size] at k
  omega

#print axioms agreed
#print axioms fixed_size
#print axioms outlier
#print axioms majority_cap
#print axioms first_deal
#print axioms plain
#print axioms gamble
end Reveal
