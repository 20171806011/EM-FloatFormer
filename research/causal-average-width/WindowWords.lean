import TiltLaw
namespace Window
open Rolling Bridge Beacon

variable {k b d : Nat} {h u v w : Word}

theorem legal_cat (a : Legal d u) (c : Legal d v) : Legal d (u++v) := by
  induction u with
  | nil => exact c
  | cons i u ih => exact ⟨ih a.1,a.2⟩

theorem legal_split (a : Legal d u) (n : Nat) :
    Legal d (u.take n) ∧ Legal d (u.drop n) := by
  induction n generalizing u with
  | zero => exact ⟨trivial,a⟩
  | succ n ih =>
    cases u with
    | nil => exact ⟨trivial,trivial⟩
    | cons i u =>
      obtain ⟨x,y⟩ := ih a.1
      exact ⟨⟨x,a.2⟩,y⟩

theorem run_sync {E : Encoder b} (a : run E u=run E v) (l : u.length=v.length) (w : Word) :
    run E (w++u)=run E (w++v) := by
  induction w with
  | nil => exact a
  | cons i w ih =>
    simp only [List.cons_append,run,ih,List.length_append,l]

theorem track_cat (A : Rule) (u v : Word) :
    track A (u++v)=through A (track A v) u := by
  induction u with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append,track,ih,through]

theorem translated (p : 0<k) (a : Legal 8 u) (h : Word) :
    track (hard k) (u++h) ^^^ track (hard k) u =
      zeros (hard k) u.length (track (hard k) h ^^^ 0) := by
  have z := common_word (shift_linear 8 (by omega : 0<3*k) (three_zero k)) (track (hard k) h) 0 a
  have u0 : through (hard k) 0 u=track (hard k) u :=
    (track_cat (hard k) u []).symm.trans (congrArg (track (hard k)) (List.append_nil _))
  rw [track_cat,←u0]
  exact z

theorem fixed_past_injective (p : 0<k) (a : Legal 8 u) (c : Legal 8 v)
    (l : u.length=k) (m : v.length=k)
    (s : track (hard k) (u++h)=track (hard k) (v++h)) : u=v := by
  have x := translated p a h
  have y := translated p c h
  rw [l,s] at x
  rw [m] at y
  have z := congrArg (track (hard k) (v++h) ^^^ ·) (x.trans y.symm)
  rw [←Nat.xor_assoc,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.zero_xor] at z
  exact spaced_injection (three_spaced p) a c (l.trans m.symm) (Nat.le_of_eq l) z

theorem after_block {E : Encoder b} (ad : Admissible 8 E) (a : Legal 8 h)
    (u8 : Legal 8 u) (l : u.length=k) :
    2^b≤2^k*weight 1 2 (run E h) (run E (u++h)) b := by
  have mob (w : Word) (i : Nat) (aw : Legal 8 w) (ai : i<8) :
      Sparse (run E (w++h)) (run E ((i::w)++h)) := by
    apply (hamming _ _).mp
    exact ⟨E (w++h).length (run E (w++h)) i,ad _ i (legal_cat aw a) ai,rfl⟩
  have x := reached_weight (fun w => run E (w++h)) mob (by decide : 1≤2) u8
  simpa [l] using x

end Window

#print axioms Window.legal_cat
#print axioms Window.legal_split
#print axioms Window.run_sync
#print axioms Window.track_cat
#print axioms Window.translated
#print axioms Window.fixed_past_injective
#print axioms Window.after_block
