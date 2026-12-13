import Event
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
noncomputable section
namespace Tilt

-- Unbounded symmetric section recurrence, initially just a number.
def near : ℕ → ℕ → ℕ
  | 0,b => b
  | d+1,b => (Finset.range (b+1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun x => max (near d x) (b-x) + max (near d (b-x)) x)

theorem near_choice (d b : ℕ) : ∃ x y, x+y=b ∧
    near (d+1) b=max (near d x) y+max (near d y) x := by
  rw [near]
  obtain ⟨x,h,e⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.range (b+1)).Nonempty from Finset.nonempty_range_iff.mpr (by omega))
    (fun x => max (near d x) (b-x) + max (near d (b-x)) x)
  have z := Finset.mem_range.mp h
  exact ⟨x,b-x,by omega,e⟩

theorem near_le (d x y : ℕ) :
    near (d+1) (x+y) ≤ max (near d x) y + max (near d y) x := by
  rw [near]
  have u := Finset.inf'_le (s:=Finset.range (x+y+1))
    (fun i => max (near d i) (x+y-i) + max (near d (x+y-i)) i)
    (b:=x) (Finset.mem_range.mpr (by omega))
  simpa only [show x+y-x=y by omega] using u

theorem near_empty (d : ℕ) : near d 0=0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e := near_le d 0 0
    rw [zero_add,ih] at e
    omega

theorem near_large (d b : ℕ) : b ≤ near d b := by
  cases d with
  | zero => exact le_rfl
  | succ d => obtain ⟨x,y,v,e⟩ := near_choice d b; omega

theorem near_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : near d a ≤ near d b := by
  induction d generalizing a b with
  | zero => exact h
  | succ d ih =>
    obtain ⟨x,y,v,e⟩ := near_choice d b
    let i := min a x
    let j := a-x
    have l : i ≤ x := min_le_right _ _
    have m : j ≤ y := by unfold j; omega
    have t := near_le d i j
    rw [show i+j=a by unfold i j; omega] at t
    rw [e]
    exact t.trans (Nat.add_le_add (max_le_max (ih l) m) (max_le_max (ih m) l))

theorem near_half (d b : ℕ) : near (d+1) b ≤ near d b+b := by
  simpa only [near_empty,Nat.add_zero,max_eq_left (Nat.zero_le _),
    max_eq_right (Nat.zero_le _)] using near_le d b 0

-- One full parent cube is two full child cubes. An overflowing split
-- need not place a complete child cube on both sides.
theorem near_shift (d b : ℕ) : near d (b+2^d)=near d b+2^d := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ]
    apply le_antisymm
    · obtain ⟨x,y,v,e⟩ := near_choice d b
      have z := near_le d (x+2^d) (y+2^d)
      rw [ih,ih,show x+2^d+(y+2^d)=b+2^d*2 by omega] at z
      omega
    obtain ⟨x,y,v,e⟩ := near_choice d (b+2^d*2)
    by_cases h : 2^d ≤ x ∧ 2^d ≤ y
    · have z := near_le d (x-2^d) (y-2^d)
      rw [show x-2^d+(y-2^d)=b by omega] at z
      have l := ih (x-2^d)
      have m := ih (y-2^d)
      rw [Nat.sub_add_cancel h.1] at l
      rw [Nat.sub_add_cancel h.2] at m
      omega
    have z := near_half d b
    have g := ih b
    rcases le_total x y with u|u
    · have a := near_mono d (show b+2^d ≤ y by omega)
      omega
    have a := near_mono d (show b+2^d ≤ x by omega)
    omega

theorem near_full (d : ℕ) : near d (2^d)=2^d := by
  simpa [near_empty] using near_shift d 0

theorem near_one (d : ℕ) : near d 1=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨x,y,v,e⟩ := near_choice d 1
    rcases (show (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
      rw [a,b,near_empty,ih] at e <;> omega

-- Within one cube, minimization over all natural splits may be replaced
-- by minimization over cuts that fit inside the two subcubes.
theorem near_bounded (d b : ℕ) (g : b ≤ 2^(d+1)) :
    ∃ x y, x+y=b ∧ x ≤ 2^d ∧ y ≤ 2^d ∧
      near (d+1) b=max (near d x) y+max (near d y) x := by
  obtain ⟨x,y,v,e⟩ := near_choice d b
  by_cases h : x ≤ 2^d ∧ y ≤ 2^d
  · exact ⟨x,y,v,h.1,h.2,e⟩
  have u := (near_mono (d+1) g).trans_eq (near_full _)
  rw [pow_succ] at u g
  have t := near_mono d (show b-2^d ≤ 2^d by omega)
  rw [near_full] at t
  refine ⟨2^d,b-2^d,by omega,le_rfl,by omega,?_⟩
  rw [near_full]
  have z := near_large d x
  have q := near_large d y
  omega

end Tilt
end

#print axioms Tilt.near_choice
#print axioms Tilt.near_le
#print axioms Tilt.near_empty
#print axioms Tilt.near_large
#print axioms Tilt.near_mono
#print axioms Tilt.near_half
#print axioms Tilt.near_shift
#print axioms Tilt.near_full
#print axioms Tilt.near_one
#print axioms Tilt.near_bounded
