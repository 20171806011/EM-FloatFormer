import Guard
namespace RobustRevision
set_option maxHeartbeats 1900000

theorem width_step_strict (a : Rat) (n h : Nat) (ha : 0<a) (ha' : a<1) :
    score a (n+1) h<score a n h := by
  unfold score
  by_cases h₁ : n<h
  · rw [Nat.min_eq_left (by omega : n+1≤h),Nat.min_eq_left (by omega : n≤h)]
    simp only [Nat.sub_self,Rat.pow_zero,Rat.mul_one,Rat.pow_succ]
    have he := Rat.mul_lt_mul_of_pos_left ha' (Rat.pow_pos ha (n:=n))
    simpa using he
  · rw [Nat.min_eq_right (by omega : h≤n+1),Nat.min_eq_right (by omega : h≤n)]
    rw [show n+1-h=(n-h)+1 by omega,Rat.pow_succ,←Rat.mul_assoc]
    have h1 : 0<a^h*neutral^(n-h) := Rat.mul_pos (Rat.pow_pos ha)
      (Rat.pow_pos (by unfold neutral; grind))
    have he := Rat.mul_lt_mul_of_pos_left (show neutral<1 by unfold neutral; grind) h1
    simpa using he

theorem budget_step_strict (a : Rat) (n h : Nat) (ha : neutral<a) (h₁ : h<n) :
    score a n h<score a n (h+1) := by
  unfold score
  rw [Nat.min_eq_right (by omega : h≤n),Nat.min_eq_right (by omega : h+1≤n)]
  rw [show n-h=(n-(h+1))+1 by omega]
  rw [Rat.pow_succ neutral,Rat.pow_succ a,←Rat.mul_assoc]
  have hn : 0<neutral^(n-(h+1)) := Rat.pow_pos (by unfold neutral; grind)
  have hz : 0<neutral := by unfold neutral; grind
  have ha0 : 0<a := by grind
  have hh := Rat.mul_lt_mul_of_pos_left ha
      (Rat.mul_pos (Rat.pow_pos ha0 (n:=h)) hn)
  grind


theorem tight_width (a : Rat) (n g d h : Nat)
    (ha : neutral<a) (hu : a<1) (hd : d≤n) (hg : g≤h)
    (he : score a n g=score a d h) : n=d := by
  by_cases hn : n=d
  · exact hn
  have hnd : d+1≤n := by omega
  have hnz : 0≤neutral := by unfold neutral;grind
  have h1 := width_mono a g (d+1) n (by grind) (by grind) hnd
  have h2 := width_step_strict a d g (by grind) hu
  have h3 := budget_mono a d g h (by grind) hg
  grind

theorem tight_receipts (a : Rat) (n g h : Nat)
    (ha : neutral<a) (hg : g≤h)
    (he : score a n g=score a n h) : min n g=min n h := by
  by_cases hn : n≤g
  · rw [Nat.min_eq_left hn,Nat.min_eq_left (by omega : n≤h)]
  by_cases h₁ : g=h
  · rw [h₁]
  have h1 := budget_step_strict a n g ha (by omega)
  have h2 := budget_mono a n (g+1) h (by grind) (by omega)
  exfalso
  grind

theorem memory_required (n d K : Nat) (hn : d≤n)
    (h : 2^n ≤ K*2^(n-d)) : 2^d ≤ K := by
  have hs : (2:Nat)^n=2^(n-d)*2^d := by
    rw [←Nat.pow_add,show n-d+d=n by omega]
  rw [hs,Nat.mul_comm K] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

end RobustRevision
