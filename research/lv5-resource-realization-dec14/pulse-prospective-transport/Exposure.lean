import Tube
/-! Erasure by one lost sign; exact support/count of a rare fixed word. -/
namespace PulseTransport
set_option maxHeartbeats 3000000

def maskedCompletions : List (Option Bool) → Nat
  | [] => 1
  | none::xs => 2*maskedCompletions xs
  | some _::xs => maskedCompletions xs

def selectedSlots : List (Option Bool) → Nat
  | [] => 0
  | none::xs => selectedSlots xs
  | some _::xs => 1+selectedSlots xs

theorem completion_nonzero (xs : List (Option Bool)) : 0<maskedCompletions xs := by
  induction xs with
  | nil => decide
  | cons a xs ih => cases a <;> simp [maskedCompletions,ih]

theorem fixed_word_one (xs : List Bool) : maskedCompletions (xs.map some)=1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [maskedCompletions,ih]

theorem count_mask_power (xs : List (Option Bool)) :
    2^(selectedSlots xs)*maskedCompletions xs=2^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases a
    · simp only [selectedSlots,maskedCompletions,List.length_cons,Nat.pow_succ]
      rw [← ih]
      ac_rfl
    · simp only [selectedSlots,maskedCompletions,List.length_cons]
      rw [Nat.add_comm 1 _,Nat.pow_succ, Nat.pow_succ, ← ih]
      ac_rfl

theorem missing_sign_cancel (u bump : Int) : (u+bump)+(u-bump)=2*u := by omega

theorem missed_shift_same_view (a b d d' : Int) :
    ((a+d)+(b-d))=((a+d')+(b-d')) := by omega

theorem rare_with_one_optional_flag (xs : List Bool) (e : Bool) :
    maskedCompletions ((xs++[e]).map some)=1 ∧
       2^((xs++[e]).length)=2^(xs.length+1) := by
  constructor
  · exact fixed_word_one _
  · simp

end PulseTransport
