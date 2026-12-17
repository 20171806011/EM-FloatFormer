import Occupancy
namespace FlipBudget

variable {d z : Nat}

/-- Outcomes reached at t=2 (first low, then high) from the initial state. -/
def Two (d : Nat) (F : Word → Nat) (z : Nat) :=
  ∃ i j, i<d ∧ j<d ∧ F [j,i]=z

theorem two_X (s : Size d) (z : Nat) : Two d X z ↔ z<4*d := by
  constructor
  · rintro ⟨i,j,a,b,rfl⟩
    exact x_bound s ⟨⟨trivial,a⟩,b⟩
  · intro e
    have := s.big
    exact ⟨z%4,z/4,by omega,by omega,by rw [x_pair _ _ (by omega)]; omega⟩

theorem y_pair (i j : Nat) : Y [j,i]=dir (i%4) ^^^ dir j := by
  simp [Y,Ystep,select]

theorem first_block (i j : Nat) (hi : i<4) (hj : j<4) : (dir i ^^^ dir j)<7 := by
  have h : ∀ u v : Fin 4, (dir u.val ^^^ dir v.val)<7 := by decide
  exact h ⟨i,hi⟩ ⟨j,hj⟩

theorem first_inverse {v : Nat} (e : v<7) :
    ∃ i j, i<4 ∧ j<4 ∧ dir i ^^^ dir j=v := by
  have h : ∀ u : Fin 7, ∃ i j : Fin 4, dir i.val ^^^ dir j.val=u.val := by decide
  obtain ⟨i,j,a⟩ := h ⟨v,e⟩
  exact ⟨i.val,j.val,i.isLt,j.isLt,a⟩

theorem other_inverse {v : Nat} (e : v<8) :
    ∃ i a, i<4 ∧ a<2 ∧ dir i ^^^ (7*a)=v := by
  have h : ∀ u : Fin 8, ∃ i : Fin 4, ∃ a : Fin 2, dir i.val ^^^ (7*a.val)=u.val := by decide
  obtain ⟨i,a,t⟩ := h ⟨v,e⟩
  exact ⟨i.val,a.val,i.isLt,a.isLt,t⟩

theorem pair_other (i j : Nat) (hi : i<4) (hj : 4≤j) :
    (dir i ^^^ dir j)=8*(j/2-1) + (dir i ^^^ (7*(j%2))) ∧ dir i ^^^ (7*(j%2))<8 := by
  have a : dir i<8 := by unfold dir; repeat' first | split | omega
  have e : (7*(j%2))<8 := by omega
  have b := xor_closed (d:=8) ⟨3,rfl⟩ a e
  have g : dir j=8*(j/2-1)+7*(j%2) := by unfold dir; repeat' first | split | omega
  refine ⟨?_,b⟩
  rw [g,← xor8 _ _ e,← Nat.xor_assoc,Nat.xor_comm (dir i) (8*(j/2-1)),
      Nat.xor_assoc,xor8 _ _ b]

theorem two_Y (s : Size d) (z : Nat) : Two d Y z ↔ z<4*d-8 ∧ z≠7 := by
  have big := s.big
  have t := times_four s
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    rw [y_pair]
    by_cases b : j<4
    · have := first_block (i%4) j (by omega) b; omega
    · have := pair_other (i%4) j (by omega) (by omega); omega
  · rintro ⟨h,ne⟩
    by_cases c : z<7
    · obtain ⟨i,j,a,b,e⟩ := first_inverse c
      exact ⟨i,j,by omega,by omega,by rw [y_pair,Nat.mod_eq_of_lt a,e]⟩
    · obtain ⟨i,a,hi,ha,e⟩ := other_inverse (v:=z%8) (by omega)
      let j := 2*(z/8+1)+a
      have hj : 4≤j := by unfold j; omega
      have jt : j/2-1=z/8 := by unfold j; omega
      have ja : j%2=a := by unfold j; omega
      refine ⟨i,j,by omega,by unfold j; omega,?_⟩
      rw [y_pair,Nat.mod_eq_of_lt hi,(pair_other i j hi hj).1,jt,ja,e]
      omega

def skipSeven (k : Nat) := if k<7 then k else k+1

theorem skip_injective {u v : Nat} (h : skipSeven u=skipSeven v) : u=v := by
  unfold skipSeven at h; split at h <;> split at h <;> omega

theorem count_Y (s : Size d) (z : Nat) :
    Two d Y z ↔ ∃ k, k<4*d-9 ∧ skipSeven k=z := by
  have := s.big
  rw [two_Y s z]
  constructor
  · rintro ⟨a,b⟩
    by_cases h : z<7
    · exact ⟨z,by omega,by simp [skipSeven,h]⟩
    · exact ⟨z-1,by omega,by unfold skipSeven; split <;> omega⟩
  · rintro ⟨k,e,rfl⟩
    unfold skipSeven
    split <;> omega

end FlipBudget

#print axioms FlipBudget.two_X
#print axioms FlipBudget.y_pair
#print axioms FlipBudget.first_block
#print axioms FlipBudget.first_inverse
#print axioms FlipBudget.other_inverse
#print axioms FlipBudget.pair_other
#print axioms FlipBudget.two_Y
#print axioms FlipBudget.skip_injective
#print axioms FlipBudget.count_Y
