import Growth
namespace Rescan
open Finset
open scoped Classical

variable {p m M : ℕ}

theorem one_end (p m : ℕ) : toll p m m m 0=1 := by
  simp [toll,request,demand,volume]

theorem binomial_bound (m : ℕ) : 2^m≤(m+1)*m.choose (m/2) := by
  let U := range m
  have h : Set.MapsTo (fun B : Finset ℕ => B.card) ↑U.powerset ↑(range (m+1)) := by
    intro B k
    have e := card_le_card (mem_powerset.mp (show B∈U.powerset from k))
    unfold U at e
    rw [card_range] at e
    exact mem_range.mpr (Nat.lt_succ_of_le e)
  calc
    _ = U.powerset.card := by simp [U]
    _ = _ := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _i∈range (m+1),m.choose (m/2) := by
      apply sum_le_sum
      intro i _
      have e : U.powerset.filter (fun S => S.card=i)=U.powersetCard i := by
        ext S;rw [mem_filter,mem_powerset,mem_powersetCard]
      rw [e,card_powersetCard]
      unfold U
      rw [card_range]
      exact Nat.choose_le_middle _ _
    _ = _ := by simp

theorem center_lower (wide : 3*m*m≤p) (pos : 0<m) :
    m*m.choose (m/2)≤(m+1)*toll p m m m (m/2) := by
  let a := m/2
  have low : a≤m := by unfold a;omega
  have room : m≤p :=
    (Nat.le_mul_of_pos_left m (by omega : 0<3*m)).trans wide
  have e : demand p m m a≤request p m m a :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))
  rw [demand,ite_eq_left low,Nat.choose_symm low] at e
  let j := toll p m m m a
  have z : request p m m a≤j*volume p m a := toll_le.mp le_rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (low.trans room))
  change p.choose a*(m*m.choose a)≤p.choose a*((m+1)*j)
  calc
    _ = m*(p.choose a*m.choose a) := Nat.mul_left_comm _ _ _
    _ ≤ m*(j*volume p m a) := Nat.mul_le_mul_left _ (e.trans z)
    _ = j*(m*volume p m a) := Nat.mul_left_comm _ _ _
    _ ≤ j*((m+1)*p.choose a) := Nat.mul_le_mul_left _ (short_volume wide low)
    _ = _ := by ac_rfl

theorem center_upper (p m : ℕ) : Cuts p m m m (m.choose (m/2)) := by
  rw [prefix_formula]
  intro a _
  rw [dist_left]
  apply sum_le_sum
  intro i _
  rw [demand]
  split
  · rename_i ok
    rw [Nat.mul_comm (m.choose (m/2))]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)
  exact Nat.zero_le _

theorem extremes (wide : 3*m*m≤p) (pos : 0<m) :
    toll p m m m 0=1 ∧ toll p m m m p≤2 ∧
    m*2^m≤(m+1)*(m+1)*toll p m m m (m/2) ∧
    Region p m m m m m (m.choose (m/2)) := by
  refine ⟨one_end p m,thin_end wide pos,?_,?_⟩
  · calc
      _ ≤ m*((m+1)*m.choose (m/2)) := Nat.mul_le_mul_left _ (binomial_bound m)
      _ = (m+1)*(m*m.choose (m/2)) := Nat.mul_left_comm _ _ _
      _ ≤ (m+1)*((m+1)*toll p m m m (m/2)) :=
        Nat.mul_le_mul_left _ (center_lower wide pos)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  rw [Region,show limit m m m m=m by unfold limit;omega]
  exact ⟨by omega,min_le_right _ _,center_upper p m⟩

theorem middle_forces (wide : 3*m*m≤p) (pos : 0<m) (valid : Region p m m m m m M) :
    m*m.choose (m/2)≤(m+1)*M := by
  have room : m≤p :=
    (Nat.le_mul_of_pos_left m (by omega : 0<3*m)).trans wide
  have h := valid.2.2
  rw [show limit m m m m=m by unfold limit;omega,prefix_formula] at h
  exact (center_lower wide pos).trans
    (Nat.mul_le_mul_left _ (toll_le.mpr (h (m/2) (by omega))))

#print axioms one_end
#print axioms binomial_bound
#print axioms center_lower
#print axioms center_upper
#print axioms extremes
#print axioms middle_forces
end Rescan
