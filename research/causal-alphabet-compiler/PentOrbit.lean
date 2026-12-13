import Pentagon
namespace Bridge
open Rolling Beacon

variable {x y n m a b i j : Nat}

def offset (n a : Nat) := if a=1 then 0 else if a%2=0 then a/2 else n-a/2
def seven (n a : Nat) := if a=0 then 0 else spin n (offset n a) (pent n 1)
def ring (n i : Nat) := if i=0 then 0 else spin n (i-1) (pent n 1)

theorem one_small (p : 0<n) : 1<2^n := Nat.one_lt_two_pow (by omega)

theorem seven_bound (p : 0<n) : Columns 8 n (seven n) := by
  intro i _
  unfold seven
  split
  · exact Nat.two_pow_pos _
  · exact spin_bounded p (pent_bound p (one_small p)) _

theorem seven_unit (n : Nat) : seven n 1=pent n 1 := rfl

theorem seven_cover (p : 0<n) : Covered n 8 n (seven n) (ring n) := by
  refine ⟨rfl,?_⟩
  intro a _ j _
  by_cases q : a=0
  · exact ⟨0,Nat.zero_le _,by rw [q,show seven n 0=0 by rfl,spin_zero];rfl⟩
  have l := Nat.mod_lt (offset n a+j) p
  refine ⟨(offset n a+j)%n+1,by omega,?_⟩
  rw [seven,ite_eq_right q,compose,spin_mod p (pent_bound p (one_small p)),ring,
    ite_eq_right (by omega : (offset n a+j)%n+1≠0),Nat.add_sub_cancel]

theorem unit_spaced (p : 0<n) : Spaced 2 n n id (·=0) := by
  refine ⟨p,p,?_,?_,?_,?_⟩
  · intro a l; have := one_small p;exact Nat.lt_of_le_of_lt (by unfold id;omega) this
  · intro i h;omega
  · intro i a j h l q _
    dsimp
    rw [h,Nat.zero_add]
    have t := one_small q
    exact Nat.testBit_lt_two_pow (by omega)
  · intro a b h l t
    have z := t 0 rfl
    simp [Nat.testBit_zero] at z
    omega

theorem transport (p : 0<n) {w : Word} (l : Legal 2 w) :
    Legal 8 w ∧ track (shift n (seven n)) w=pent n (track (shift n id) w) := by
  induction w with
  | nil => exact ⟨trivial,(pent_zero n).symm⟩
  | cons a w ih =>
    have z := l.2
    obtain ⟨h,u⟩ := ih l.1
    have eq : seven n a=pent n a := by
      rcases (by omega : a=0 ∨ a=1) with r|r
      · rw [r,pent_zero];rfl
      · rw [r,seven_unit]
    exact ⟨⟨h,by omega⟩,by rw [track,track,shift,shift,u,eq,pent_linear p,pent_turn p];rfl⟩

theorem y_late (p : 0<n) (e : n=3*(5*m+4)) : Reaches 8 (2^n) n (track (shift n (seven n))) := by
  intro z l
  obtain ⟨x,b,r⟩ := pent_surj p e l
  obtain ⟨w,h,j,u⟩ := spaced_reach (unit_spaced p) (by decide) rfl x b
  obtain ⟨a,c⟩ := transport p h
  exact ⟨w,a,j,by rw [c,u,r]⟩

end Bridge

#print axioms Bridge.one_small
#print axioms Bridge.seven_bound
#print axioms Bridge.seven_unit
#print axioms Bridge.seven_cover
#print axioms Bridge.unit_spaced
#print axioms Bridge.transport
#print axioms Bridge.y_late
