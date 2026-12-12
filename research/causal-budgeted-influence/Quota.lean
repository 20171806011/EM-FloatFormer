import Hard
noncomputable section
namespace Tilt

variable {u : ℝ}

theorem cap_initial (u : ℝ) (n r s : ℕ) : cap u n r s 0=1 := by
  induction s with
  | zero =>
    unfold cap
    rw [extra]
    induction n generalizing r with
    | zero => simp [counts,hit]
    | succ n ih =>
      cases r <;> simp only [counts,step,Nat.zero_sub,ih,aim_id]
  | succ s ih => rw [cap_post,Nat.zero_sub,aim_id,ih]

theorem cap_row (u : ℝ) (n s j : ℕ) :
    cap u (n+1) 0 s j=avg (cap u n 0 s j) (cap u n 0 s (j-1)) := by
  unfold cap
  rw [counts,extra_comm,step]
  unfold aim avg
  ring

-- The proxy is attained whenever insufficient low proposals imply success.
theorem quorum_exact (a : 0 ≤ u) (b : u ≤ 1) (n r s j : ℕ)
    (h : j+r+s ≤ n+1) : value u r s (quorum n j) = cap u n r s j := by
  induction n generalizing r s j with
  | zero =>
    by_cases z : j=0
    · subst j
      rw [cap_initial]
      simp [quorum,value]
    obtain ⟨rfl,rfl⟩ := (show r=0 ∧ s=0 by omega)
    exact quorum_pre a b _ _ _
  | succ n ih =>
    by_cases z : j=0
    · subst j
      rw [cap_initial,deterministic _ true (quorum_zero _),plain_value]
      rfl
    refine le_antisymm (quorum_upper a b _ _ _ _) ?_
    rw [quorum]
    cases r with
    | succ r =>
      rw [cap_pre,← ih r s (j-1) (by omega),← ih r s j (by omega)]
      exact (le_max_right _ _).trans (pre_bound u (r+1) s (quorum n j)
        (quorum n (j-1)) (by omega))
    | zero =>
      cases s with
      | zero => rw [← quorum];exact (quorum_pre a b _ _ _).ge
      | succ s =>
        rw [cap_row,← ih 0 (s+1) (j-1) (by omega),cap_post,
          ← ih 0 s (j-1) (by omega),← ih 0 s j (by omega)]
        exact (post_bound u 0 (s+1) (quorum n j) (quorum n (j-1)) (by omega)).2

theorem compare_pair (a : 0 ≤ u) (b : u ≤ 1) (n r s : ℕ)
    (e : 0 < r+s) (h : r+s ≤ n+1) :
    value u r s (quorum (2*n+1) (n+1)) ≤ value u r s (coordinate (2*n)) ↔
    cap u (2*n+1) r s (n+1) ≤ (1+u)/2 := by
  rw [coordinate_value a _ _ _ e,quorum_exact a b _ _ _ _ (by omega)]

end Tilt
end

#print axioms Tilt.cap_initial
#print axioms Tilt.cap_row
#print axioms Tilt.quorum_exact
#print axioms Tilt.compare_pair
