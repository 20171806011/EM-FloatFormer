import Minimal
import Base
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S : Book J} {a b c : Truth J}

theorem prepare_three (x0 : ¬Between b c a) (y0 : ¬Between a c b)
    (z0 : ¬Between a b c) :
    ∃ q : Board J, flats (trio a b c)⊆q ∧ q.card=(flats (trio a b c)).card+3 ∧
      q.card≤Fintype.card J ∧ ∀ w∈trio a b c, (q \ ideal w).card≤1 := by
  obtain ⟨x,xa,xb,xc⟩ := outlier x0
  obtain ⟨y,yb,ya,yc⟩ := outlier y0
  obtain ⟨z,zc,za,zb⟩ := outlier z0
  let q := insert x (insert y (insert z (fixed a b c)))
  have ix : x∉insert y (insert z (fixed a b c)) := by
    simp only [mem_insert,fixed,mem_inter];grind
  have iy : y∉insert z (fixed a b c) := by
    simp only [mem_insert,fixed,mem_inter];grind
  have iz : z∉fixed a b c := by simp [fixed,zc]
  rw [trio_equal]
  refine ⟨q,?_,?_,?_,?_⟩
  · intro p h
    simp [q,h]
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

omit [Fintype J] in
theorem insert_step {q : Board J} {p : J × Bool} (miss : p∉q) :
    dist q (insert p q)≤1 := by
  have g := delete_step (insert p q) p
  rw [erase_insert miss] at g
  rwa [symmetry]

theorem suffix_room {q : Board J} (live : S.Nonempty)
    (num : q.card=(flats S).card+4) {w : Truth J} (harm : (q \ ideal w).card≤1) :
    dist q (ideal w)+2≤width S := by
  have h := accounting q (ideal w)
  rw [size] at h
  have f := balance live
  omega

theorem extra_row {q : Board J} (inc : flats (trio a b c)⊆q)
    (num : q.card=(flats (trio a b c)).card+3) (big : 4≤width (trio a b c)) :
    ∃ j, (∀ b, (j,b)∉q) ∧ ¬(a j=b j ∧ a j=c j) := by
  have eq := balance (show (trio a b c).Nonempty from ⟨a,by simp [trio]⟩)
  have small := card_image_le (s:=q) (f:=Prod.fst)
  have miss : ¬ univ⊆q.image Prod.fst := by
    intro h
    have z := card_le_card h
    rw [card_univ] at z
    omega
  obtain ⟨j,r⟩ := sdiff_nonempty.mpr miss
  have out (x : Bool) : (j,x)∉q :=
    fun m => (mem_sdiff.mp r).2 (mem_image.mpr ⟨(j,x),m,rfl⟩)
  refine ⟨j,out,?_⟩
  rintro ⟨ab,ac⟩
  apply out (a j)
  apply inc
  rw [trio_equal]
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨(belongs _ _ _).mpr rfl,
    (belongs _ _ _).mpr ab.symm⟩,(belongs _ _ _).mpr ac.symm⟩

#print axioms prepare_three
#print axioms insert_step
#print axioms suffix_room
#print axioms extra_row
end Reveal
