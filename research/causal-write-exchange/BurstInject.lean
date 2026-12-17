import MeanExchange
namespace Switching
open Rolling Bridge Beacon Window

variable {k b : Nat} {E : Writer b} {u v : Word}

def Correct (k : Nat) (E : Writer b) (out : Verdict b) :=
  ∀ w, Legal 8 w → w.length<4*k → out w.length (atW E w)=(track (hard k) w).testBit 0

theorem separate_burst (p : 0<k) {out : Verdict b} (ok : Correct k E out)
    (a : Legal 8 u) (d : Legal 8 v) (l : u.length=k) (r : v.length=k)
    (z : atW E u=atW E v) : u=v := by
  obtain ⟨t,h⟩ := digits_ok (by decide : 0<8) 0 (3*k)
  have e : track (hard k) u=track (hard k) v := by
    apply recover_bits p a d t h
    intro j hj
    let w := (digits 8 (3*k) 0).drop (3*k-j)
    have s : w.length=j := by unfold w;rw [List.length_drop,h];omega
    have g := (legal_split t (3*k-j)).2
    have x := ok (w++u) (legal_cat g a) (by rw [List.length_append,s,l];omega)
    have y := ok (w++v) (legal_cat g d) (by rw [List.length_append,s,r];omega)
    rw [sync z (l.trans r.symm),List.length_append,l] at x
    rw [List.length_append,r] at y
    exact x.symm.trans y
  exact spaced_injection (three_spaced p) a d (l.trans r.symm) (Nat.le_of_eq l) e

def Limit (k : Nat) (E : Writer b) (r : Nat) :=
  ∀ w, Legal 8 w → w.length=k → charge E [] w≤r

theorem exact_mass (p : 0<k) {out : Verdict b} (ok : Correct k E out)
    {r : Nat} (h : Limit k E r) : 8^k≤ball b r := by
  suffices total (8^k) (fun _ => hit True)≤ball b r by
    simpa [hits trivial,sum_const] using this
  apply ball_count (initial b) (fun i => atW E (digits 8 k i)) _ (Nat.le_refl _)
  · intro _ _ _ _ _ _ _ e f
    omega
  · intro i j x y _ _ eq
    have a := digits_ok (by decide :0<8) i k
    have d := digits_ok (by decide :0<8) j k
    exact digits_diff (by decide) x y (separate_burst p ok a.1 d.1 a.2 d.2 eq)
  · intro i _ _
    obtain ⟨a,c⟩ := digits_ok (by decide :0<8) i k
    have t := Nat.le_trans (cost_dominates E [] (digits 8 k i)) (h _ a c)
    rw [List.append_nil,atW] at t
    rw [weighted_dist,Nat.one_pow,Nat.one_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ball_size (n r : Nat) : ball n r≤2^n := by
  induction n generalizing r with
  | zero => rw [ball]; exact Nat.le_refl _
  | succ n ih =>
    cases r with
    | zero => rw [ball,Nat.pow_succ];have := ih 0;omega
    | succ r => rw [ball,Nat.pow_succ];have := ih r;have := ih (r+1);omega

theorem ball_misses (n r : Nat) (a : r<n) : ball n r<2^n := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero =>
      rw [ball,Nat.pow_succ]
      have := ball_size n 0
      have q := Nat.pow_pos (n:=n) (by decide :0<2)
      omega
    | succ r =>
      rw [ball,Nat.pow_succ]
      have := ball_size n (r+1)
      have := ih r (by omega)
      omega

theorem exact_cost (p : 0<k) {out : Verdict b} (ok : Correct k E out)
    {r : Nat} (h : Limit k E r) (m : b=3*k) : 3*k≤r := by
  have z := exact_mass p ok h
  rw [m,show 8^k=2^(3*k) by rw [Nat.pow_mul]] at z
  exact Nat.le_of_not_gt (fun s => Nat.not_le_of_lt (ball_misses _ _ s) z)

end Switching

#print axioms Switching.separate_burst
#print axioms Switching.exact_mass
#print axioms Switching.ball_size
#print axioms Switching.ball_misses
#print axioms Switching.exact_cost
