import Frame
namespace Bridge
open Rolling Beacon

variable {k a j : Nat}

theorem row_permute (p : 0<k) (u : a<8) :
    spin (3*k) k (three k a)=three k (turn 3 a) := by
  have l := (three_spaced p).bound
  apply eq_bits (spin_bounded (by omega) (l _ u) k)
    (l _ (turn_bounded (by decide : 0<3) a))
  intro i h
  rw [spin_at _ h]
  by_cases site : sites k i
  · rcases site with e|e|e
    · rw [e,Nat.zero_add,Nat.mod_eq_of_lt (by omega : k<3*k)]
      simpa using (site_bit p (by decide : 1<3) a).trans
        ((turn_at a (by decide : 0<3)).symm.trans
          (site_bit p (by decide : 0<3) (turn 3 a)).symm)
    · rw [e,Nat.mod_eq_of_lt (by omega : k+k<3*k),show k+k=2*k by omega]
      simpa using (site_bit p (by decide : 2<3) a).trans
        ((turn_at a (by decide : 1<3)).symm.trans
          (site_bit p (by decide : 1<3) (turn 3 a)).symm)
    · rw [e,show 2*k+k=3*k by omega,Nat.mod_self]
      simpa using (site_bit p (by decide : 0<3) a).trans
        ((turn_at a (by decide : 2<3)).symm.trans
          (site_bit p (by decide : 2<3) (turn 3 a)).symm)
  · have m : ¬sites k ((i+k)%(3*k)) := by
      unfold sites at site ⊢
      by_cases t : i+k<3*k
      · rw [Nat.mod_eq_of_lt t];omega
      · rw [Nat.mod_eq_sub_mod (by omega : 3*k≤i+k),
          Nat.mod_eq_of_lt (by omega : i+k-3*k<3*k)];omega
    have quiet {b : Nat} (s : ¬sites k b) (v : Nat) : (three k v).testBit b=false := by
      unfold sites at s
      rw [three_bit,ite_eq_right (by omega : b≠0),ite_eq_right (by omega : b≠k),
        ite_eq_right (by omega : b≠2*k)]
      rfl
    rw [quiet m,quiet site]

def row (k i : Nat) := if i=0 then 0 else
  spin (3*k) ((i-1)/7) (three k ((i-1)%7+1))

theorem first_block (h : a<8) (p : j<k) :
    ∃ i, i≤7*k ∧ row k i=spin (3*k) j (three k a) := by
  by_cases u : a=0
  · exact ⟨0,Nat.zero_le _,by rw [u,three_zero,spin_zero];rfl⟩
  refine ⟨7*j+a,by omega,?_⟩
  rw [row,ite_eq_right (by omega : 7*j+a≠0),show (7*j+a-1)/7=j by omega,
      show (7*j+a-1)%7+1=a by omega]

theorem rows_cover (p : 0<k) : Covered (3*k) 8 (7*k) (three k) (row k) := by
  refine ⟨rfl,?_⟩
  intro a h j u
  by_cases t : j<k
  · exact first_block h t
  have s : turn 3 a<8 := turn_bounded (by decide : 0<3) a
  by_cases q : j<2*k
  · obtain ⟨i,b,e⟩ := first_block s (by omega : j-k<k)
    exact ⟨i,b,by rw [e,←row_permute p h,compose,show k+(j-k)=j by omega]⟩
  obtain ⟨i,b,e⟩ := first_block (show turn 3 (turn 3 a)<8 from turn_bounded (by decide : 0<3) _)
     (by omega : j-2*k<k)
  exact ⟨i,b,by rw [e,←row_permute p s,←row_permute p h,compose,compose,
    show k+(k+(j-2*k))=j by omega]⟩

end Bridge

#print axioms Bridge.row_permute
#print axioms Bridge.first_block
#print axioms Bridge.rows_cover
