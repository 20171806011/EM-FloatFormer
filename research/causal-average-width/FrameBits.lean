import SuffixWord
namespace Window
open Rolling Bridge Beacon

variable {u v w : Word} {b k : Nat} {E : Encoder b}

abbrev Verdict (b : Nat) := Nat → Reg b → Bool

/-- Bit j is a mistake on the prediction *before* arrival j of the continuation. -/
def mistakes (k : Nat) (E : Encoder b) (out : Verdict b) (u w : Word) : Reg (3*k) :=
  fun i =>
    let seen := w.drop (3*k-i.val) ++ u
    out seen.length (run E seen) ^^ (track (hard k) seen).testBit 0

theorem same_mistakes {out : Verdict b} (l : u.length=v.length) (a : run E u=run E v)
    (z : mistakes k E out u w=mistakes k E out v w) (j : Nat) (hj : j<3*k) :
    (track (hard k) (w.drop (3*k-j)++u)).testBit 0 =
    (track (hard k) (w.drop (3*k-j)++v)).testBit 0 := by
  have x := congrFun z ⟨j,hj⟩
  simp only [mistakes,run_sync a l,List.length_append,l] at x
  exact Bool.xor_right_inj.mp x

theorem xor_false {x y : Bool} (h : (x ^^ y)=false) : x=y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem recover_bits (p : 0<k) (g : Legal 8 u) (h : Legal 8 v) (a : Legal 8 w)
    (t : w.length=3*k)
    (same : ∀ j, j<3*k →
      (track (hard k) (w.drop (3*k-j)++u)).testBit 0 =
      (track (hard k) (w.drop (3*k-j)++v)).testBit 0) :
    track (hard k) u=track (hard k) v := by
  have pn : 0<3*k := by omega
  have gu := legal_shift pn (three_spaced p).bound g
  have hv := legal_shift pn (three_spaced p).bound h
  apply eq_bits gu hv
  intro j hj
  have e := discrepancy (by decide : 0<8) pn (shift_linear 8 pn (three_zero k))
    (shift_period pn (three_zero k)) (track (hard k) u) (track (hard k) v)
    (legal_split a (3*k-j)).2
  have c := same j hj
  rw [track_cat,track_cat] at c
  have ld : (w.drop (3*k-j)).length=j := by rw [List.length_drop,t]; omega
  rw [ld,Nat.mod_eq_of_lt hj,canonical (three_zero k) gu,canonical (three_zero k) hv] at e
  apply xor_false
  rw [←e,c,Bool.xor_self]

end Window

#print axioms Window.same_mistakes
#print axioms Window.xor_false
#print axioms Window.recover_bits
