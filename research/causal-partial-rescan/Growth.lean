import Price
namespace Rescan
open Finset
open scoped Classical

variable {p m i a : ℕ}

theorem geometric {f : ℕ → ℕ} (growth : ∀ i<a,2*f i≤f (i+1)) :
    (∑ i∈range (a+1),f i)≤2*f a := by
  induction a with
  | zero => rw [sum_range_one];omega
  | succ a ih =>
    have g := ih (fun i h => growth i (by omega))
    have e := growth a (by omega)
    rw [sum_range_succ]
    omega

theorem tape_growth (wide : 3*m*m≤p) (low : i<m) :
    2*m*p.choose i≤p.choose (i+1) := by
  have h := Nat.mul_le_mul_left (2*m) (show i+1≤m from low)
  have e : 3*m*m=2*m*m+m*m := by
    change (2+1)*m*m=_
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  have k := Nat.le_mul_of_pos_left m (by omega : 0<m)
  have z : 2*m*(i+1)≤p-i := by omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<i+1)
  calc
    _ = p.choose i*(2*m*(i+1)) := by ac_rfl
    _ ≤ p.choose i*(p-i) := Nat.mul_le_mul_left _ z
    _ = _ := (Nat.choose_succ_right_eq _ _).symm

theorem demand_growth (wide : 3*m*m≤p) (low : i<m) :
    2*demand p m m i≤demand p m m (i+1) := by
  have v : i+1≤m := low
  have k : m.choose i≤m*m.choose (i+1) := by
    calc
      _ ≤ m.choose i*(m-i) := Nat.le_mul_of_pos_right _ (by omega)
      _ = m.choose (i+1)*(i+1) := (Nat.choose_succ_right_eq _ _).symm
      _ ≤ m.choose (i+1)*m := Nat.mul_le_mul_left _ v
      _ = _ := Nat.mul_comm _ _
  rw [demand,demand,ite_eq_left low.le,ite_eq_left v,Nat.choose_symm low.le,Nat.choose_symm v]
  calc
    _ ≤ 2*(p.choose i*(m*m.choose (i+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k)
    _ = 2*m*p.choose i*m.choose (i+1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (tape_growth wide low)

/-- At a middle cut the last term alone supplies nearly all available tapes. -/
theorem short_volume (wide : 3*m*m≤p) (low : a≤m) :
    m*volume p m a≤(m+1)*p.choose a := by
  rw [volume_count,min_eq_right low]
  cases a with
  | zero => rw [sum_range_one,Nat.add_mul,Nat.one_mul];omega
  | succ a =>
    have h : ∀ i<a,2*p.choose i≤p.choose (i+1) := by
      intro i e
      exact (Nat.mul_le_mul_right (p.choose i) (by omega : 2≤2*m)).trans
        (tape_growth wide (by omega))
    have g := Nat.mul_le_mul_left m (geometric h)
    have k := tape_growth wide (by omega : a<m)
    have e : m*(2*p.choose a)=2*m*p.choose a := by ac_rfl
    rw [sum_range_succ,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

theorem demand_stops (p m : ℕ) (low : m≤a) :
    request p m m a=request p m m m := by
  induction a with
  | zero => rw [show m=0 by omega]
  | succ a ih =>
    by_cases e : m=a+1
    · rw [e]
    have z := ih (by omega)
    have g : demand p m m (a+1)=0 := ite_eq_right (by omega : ¬a+1≤m)
    rw [request,sum_range_succ,g,Nat.add_zero]
    exact z

theorem thin_end (wide : 3*m*m≤p) (pos : 0<m) :
    toll p m m m p≤2 := by
  have low : m≤p :=
    (Nat.le_mul_of_pos_left m (by omega : 0<3*m)).trans wide
  rw [toll_le,demand_stops _ _ low]
  have a := geometric (f:=demand p m m) (a:=m) (fun _ h => demand_growth wide h)
  have e : demand p m m m=p.choose m := by simp [demand]
  rw [e] at a
  have v : p.choose m≤volume p m p := by
    rw [volume_count,min_eq_left low]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))
  exact a.trans (Nat.mul_le_mul_left _ v)

#print axioms geometric
#print axioms tape_growth
#print axioms demand_growth
#print axioms short_volume
#print axioms demand_stops
#print axioms thin_end
end Rescan
