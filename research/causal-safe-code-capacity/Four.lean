import Provisional
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {H : Book J} {a b c d : Truth J}

def quad (a b c d : Truth J) : Book J := {a,b,c,d}

/-- The early board guesses three private majorities. Its successor guesses
the fourth, independent of the first symbol. -/
theorem binary_four {tag : Bool → O} (inj : Function.Injective tag) (priv : Singles H)
    (ma : a∈H) (mb : b∈H) (mc : c∈H) (md : d∈H)
    (ba : b≠a) (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) (dc : d≠c) :
    Nonempty (Plan (quad a b c d) O) := by
  let S := quad a b c d
  let F := flats S
  have ha : a∈S := by simp [S,quad]
  have hb : b∈S := by simp [S,quad]
  have hc : c∈S := by simp [S,quad]
  have hd : d∈S := by simp [S,quad]
  have fa : F⊆ideal a := sub_flat ha
  have fb : F⊆ideal b := sub_flat hb
  have fc : F⊆ideal c := sub_flat hc
  have fd : F⊆ideal d := sub_flat hd
  obtain ⟨x,xa,sx⟩ := priv a ma
  obtain ⟨y,yb,sy⟩ := priv b mb
  obtain ⟨z,zc,sz⟩ := priv c mc
  obtain ⟨r,rd,sr⟩ := priv d md
  have xb := sx _ mb ba
  have xc := sx _ mc ca
  have xd := sx _ md da
  have ya := sy _ ma ba.symm
  have yc := sy _ mc cb
  have yd := sy _ md db
  have za := sz _ ma ca.symm
  have zb := sz _ mb cb.symm
  have zd := sz _ md dc
  have ra := sr _ ma da.symm
  have rb := sr _ mb db.symm
  have rc := sr _ mc dc.symm
  let q := insert x (insert y (insert z F))
  let M := insert r q
  have x0 : x∉F := fun t => xa (fa t)
  have y0 : y∉F := fun t => yb (fb t)
  have z0 : z∉F := fun t => zc (fc t)
  have r0 : r∉F := fun t => rd (fd t)
  have ix : x∉insert y (insert z F) := by simp only [mem_insert];grind
  have iy : y∉insert z F := by simp only [mem_insert];grind
  have ir : r∉q := by simp only [q,mem_insert];grind
  have num : M.card=F.card+4 := by
    unfold M
    rw [card_insert_of_notMem ir]
    unfold q
    rw [card_insert_of_notMem ix,card_insert_of_notMem iy,card_insert_of_notMem z0]
  have low (w : Truth J) (h : w∈S) : (M \ ideal w).card≤1 := by
    have core : ∀ p∈F, p∈ideal w := fun _ t => sub_flat h t
    simp only [S,quad,mem_insert,mem_singleton] at h
    apply card_le_one.mpr
    intro u m v n
    have ou : u∉F := fun k => (mem_sdiff.mp m).2 (core _ k)
    have ov : v∉F := fun k => (mem_sdiff.mp n).2 (core _ k)
    simp only [M,q,mem_insert,mem_sdiff] at m n
    grind
  let A := fun w => tag (decide (w=a ∨ w=b))
  let B := fun w => tag (decide (w=a ∨ w=c))
  refine ⟨⟨q,fun _ => M,A,B,?_,?_,fun _ _ => insert_step ir,low,?_,?_,?_⟩⟩
  · apply majority_cap a b c
    intro p h
    have shared (t : p∈F) : p∈ideal a ∧ p∈ideal b := ⟨fa t,fb t⟩
    simp only [q,mem_insert] at h
    grind
  · intro w m
    exact (rise q M _ (subset_insert _ _)).trans (low w m)
  · exact fun w m => suffix_room ⟨a,ha⟩ num (low w m)
  · exact fun _ _ _ _ _ => rfl
  · intro u m v n e f
    have e0 := inj e
    have f0 := inj f
    simp only [quad,mem_insert,mem_singleton] at m n
    grind

#print axioms binary_four
end Reveal
