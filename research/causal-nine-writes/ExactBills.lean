import EveryReport
namespace Nine
open Rolling Beacon Bridge Window Switching

def mark (sq : Bool) : Word → Nat
  | [] => 0
  | a::w => invoice sq w a

theorem no_fee (sq : Bool) (a : Nat) (w : Word) (x : fee 4 w≤6) : invoice sq w a=0 := by
  simp [invoice,cutMark,sharedCell,uncertain,rep,tag,firstOf,finalCode,x,show ¬8≤fee 4 w by omega,
    show fee 4 w≠7 by omega,upperBits]

def cheapMark (sq : Bool) : Word → Nat
  | [] => 0
  | a::w => if fee 4 w≤6 then 0 else invoice sq w a

theorem same_marks (sq : Bool) : mark sq=cheapMark sq := by
  funext u
  cases u with
  | nil => rfl
  | cons a w =>
    rw [mark,cheapMark]
    split
    next h => exact no_fee sq a w h
    next _ => rfl

def amount (sq : Bool) := if sq then 2097144 else 3937680

theorem fixed_sum (sq : Bool) :
    allOld 4 (fun u => intensity 4 [] u*cheapMark sq u)=amount sq := by
  cases sq <;> decide +kernel

theorem true_total (sq : Bool) : oldMean 4 4 (mark sq)=amount sq := by
  rw [same_marks,oldMean]
  exact (layout 4 (fun u => intensity 4 [] u * cheapMark sq u)).trans (fixed_sum sq)

end Nine

#print axioms Nine.no_fee
#print axioms Nine.same_marks
#print axioms Nine.fixed_sum
#print axioms Nine.true_total
