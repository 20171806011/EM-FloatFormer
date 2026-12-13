import ChargedWords
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {E : Writer 12} {c : Rat → Bool → Rat}

theorem clipped : allOld 4 (fun u => min 13068 (intensity 4 [] u))=52911117 := by
  decide +kernel

theorem tight_ball : ball 12 8=3797 := by decide +kernel

theorem expensive_mass (a : Limit 4 E 8) (out : Report 12) (s : Separating c) :
    3291921 ≤ total (8^4) (fun i =>
      hit (¬Cheap 4 E out c (digits 8 4 i))*actual 4 [] 4 i) := by
  let P := fun i => Cheap 4 E out c (digits 8 4 i)
  have each (i : Nat) (_ : i<8^4) :
      min 13068 (intensity 4 [] (digits 8 4 i)) ≤
      13068*hit (P i)+hit (¬P i)*actual 4 [] 4 i := by
    by_cases x : P i
    · simp [hit,x]; exact Nat.min_le_left _ _
    · simp [hit,x]; exact Nat.min_le_right _ _
  have t := le_sum each
  rw [layout 4 (fun w => min 13068 (intensity 4 [] w)),clipped,sum_add,sum_scale] at t
  have z := cheap_count (by decide) (by decide) a out s
  rw [tight_ball] at z
  unfold P at t
  omega

end Nine

#print axioms Nine.clipped
#print axioms Nine.tight_ball
#print axioms Nine.expensive_mass
