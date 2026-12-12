import CarryEntire

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m r : ℕ} [NeZero n] {x d : ℝ}

def lastAffordable (n : ℕ) (a : ℕ → ℝ) (d : ℝ) :=
  (insert 0 ((range n).filter fun i => a i ≤ d)).max' (insert_nonempty _ _)

theorem last_member (n : ℕ) (a : ℕ → ℝ) (d : ℝ) :
    lastAffordable n a d = 0 ∨
      lastAffordable n a d < n ∧ a (lastAffordable n a d) ≤ d := by
  let S := insert 0 ((range n).filter fun i => a i ≤ d)
  have e : lastAffordable n a d ∈ S := max'_mem _ _
  simpa [S] using e

omit [NeZero n] in
theorem last_iff {a : ℕ → ℝ} (u : Monotone a) {i : ℕ} (v : 0 < i) (h : i < n) :
    a i ≤ d ↔ i ≤ lastAffordable n a d := by
  constructor
  · intro k
    exact le_max' (insert 0 ((range n).filter fun j => a j ≤ d)) i
      (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr h,k⟩))
  intro k
  rcases last_member n a d with g|g
  · omega
  exact (u k).trans g.2

def blockEnd (n : ℕ) (x d : ℝ) := lastAffordable n (frontPrice n x) d
def singleEnd (n : ℕ) (x d : ℝ) := lastAffordable n (fun i => omitPrice n x (i-1)) d

theorem ends (n : ℕ) [NeZero n] (l : 0 ≤ x) (d : ℝ) :
    blockEnd n x d ≤ singleEnd n x d ∧ singleEnd n x d < n ∧
    (0 < singleEnd n x d → 0 < blockEnd n x d) := by
  have a : Monotone (fun i => omitPrice n x (i-1)) :=
    fun i j h => omit_mono n l (Nat.sub_le_sub_right h _)
  have u : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold blockEnd singleEnd
  have z := last_member n (frontPrice n x) d
  have w := last_member n (fun i => omitPrice n x (i-1)) d
  refine ⟨?_,by omega,?_⟩
  · rcases z with b|⟨c,g⟩
    · omega
    let i := lastAffordable n (frontPrice n x) d
    by_cases t : 0 < i
    · apply (last_iff a t c).mp
      have h := front_single l (⟨i-1,by omega⟩ : Fin n)
      change omitPrice n x (i-1) ≤ frontPrice n x (i-1+1) at h
      rw [show i-1+1 = i by omega] at h
      exact h.trans g
    exact (Nat.eq_zero_of_not_pos t).trans_le (Nat.zero_le _)
  intro h
  have c : 1 < n := by omega
  change 1 ≤ lastAffordable n (frontPrice n x) d
  apply (last_iff (front_mono n l) (by decide) c).mp
  have t := (last_iff a (by decide) c).mpr h
  norm_num [frontPrice,omitPrice] at t ⊢
  exact t

theorem split_iff (e : n = r+m) (a : 0 < m) (b : 0 < r) (l : 0 ≤ x) (d : ℝ) :
    (∃ s, s < min r m ∧ splitPrice n r s x ≤ d) ↔
      2*r ≤ blockEnd n x d + singleEnd n x d := by
  have y : Monotone (fun i => omitPrice n x (i-1)) :=
    fun i j h => omit_mono n l (Nat.sub_le_sub_right h _)
  constructor
  · rintro ⟨s,g,k⟩
    have w : r-s ≤ blockEnd n x d :=
      (last_iff (front_mono n l) (by omega) (by omega)).mp (max_le_iff.mp k).1
    have v : r+s ≤ singleEnd n x d :=
      (last_iff y (by omega) (by omega)).mp (max_le_iff.mp k).2
    omega
  intro k
  obtain ⟨w,u,g⟩ := ends n l d
  let s := r - blockEnd n x d
  have f : s < min r m := by unfold s;omega
  have h : r-s ≤ blockEnd n x d := by unfold s;omega
  have j : r+s ≤ singleEnd n x d := by unfold s;omega
  exact ⟨s,f,max_le ((last_iff (front_mono n l) (by omega) (by omega)).mpr h)
    ((last_iff y (by omega) (by omega)).mpr j)⟩

end Carry

#print axioms Carry.last_member
#print axioms Carry.last_iff
#print axioms Carry.ends
#print axioms Carry.split_iff
