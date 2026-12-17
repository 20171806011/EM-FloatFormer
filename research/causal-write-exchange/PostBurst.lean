import CapWriter
namespace Switching
open Rolling Bridge Beacon Window

variable {k r b : Nat} {u : Word}

def firstK (k : Nat) (w : Word) := w.drop (w.length-k)

theorem first_short (q : u.length≤k) : firstK k u=u := by
  simp [firstK,Nat.sub_eq_zero_of_le q]

theorem first_sufficient (q : k≤u.length) (w : Word) :
    firstK k (w++u) = firstK k u := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [firstK,List.cons_append,List.length_cons,List.length_append] at *
    rw [show w.length+u.length+1-k=w.length+u.length-k+1 by omega,
      List.drop_succ_cons,ih]

theorem binary_decode {x : Nat} (t : x<2^b) : encode (decode b x)=x := by
  apply pack_recovers b _ t
  intro i l
  simp [decode,bit,l]

theorem good_read (p : 0<k) (a : Legal 8 u) (s : fee k (firstK k u)≤r) :
    currentX k u.length (atW (burst k r) u)=track (hard k) u := by
  induction u with
  | nil => simp [atW,currentX,replay,track]
  | cons i w ih =>
    have m := legal_shift (show 0<3*k by omega) (three_spaced p).bound a
    by_cases t : (i::w).length≤k
    · rw [first_short t] at s
      rw [currentX,ite_eq_left t,no_abort a t s,(honest_state k a t).1]
    · have l : k≤w.length := by rw [List.length_cons] at t;omega
      have e : firstK k (i::w)=firstK k w := first_sufficient l [i]
      rw [e] at s
      have u1 : atW (burst k r) (i::w)=decode (3*k) (track (hard k) (i::w)) := by
        rw [atW]
        change (if w.length<k then _ else _) = _
        rw [ite_eq_right (by omega),ih a.1 s,track]
      rw [currentX,ite_eq_right t,u1,binary_decode m]

theorem uncut (p : 0<k) : Correct k (burst k (3*k)) (readX k) := by
  intro w a _
  have s : fee k (firstK k w)≤3*k := by
    apply Nat.le_trans (fee_cap _ _)
    rw [firstK,List.length_drop];omega
  rw [readX,good_read p a s]

theorem zero_cost_point (p : 0<k) (r : Nat) :
    (∃ (E : Writer (3*k)) (out : Verdict (3*k)), Correct k E out ∧ Limit k E r) ↔ 3*k≤r := by
  constructor
  · rintro ⟨E,out,x,y⟩
    exact exact_cost p x y rfl
  · intro s
    exact ⟨burst k (3*k),readX k,uncut p,fun w l m => Nat.le_trans (always_limited _ _ w l m) s⟩

end Switching

#print axioms Switching.first_short
#print axioms Switching.first_sufficient
#print axioms Switching.binary_decode
#print axioms Switching.good_read
#print axioms Switching.uncut
#print axioms Switching.zero_cost_point
