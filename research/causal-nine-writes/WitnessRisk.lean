import ExactBills
namespace Nine
open Rolling Beacon Bridge Window Switching

theorem marked_suffix (sq : Bool) (u : Word) (h : Legal 8 u) (s : u.length=4) :
    unitsPer sq * after 4 write offer (metric sq) u =
      (↑(96^12:Nat):Rat)*(mark sq u:Rat) := by
  cases u with
  | nil => contradiction
  | cons a w =>
    rw [List.length_cons] at s
    rw [after,←scale_law,←fixed_law 4 12 (a::w)]
    apply match_words
    intro v t q
    exact rendered sq h.1 (by omega) h.2 t q

theorem integrated_marks (sq : Bool) :
    weighed 4 [] 4 (fun u => (mark sq u:Rat))=(↑(amount sq):Rat) := by
  rw [weighed,←true_total,oldMean,←cast_sum]
  apply same_sum
  intro i _
  rw [Rat.natCast_mul]

theorem exact_charge (sq : Bool) :
    unitsPer sq * fullLoss 4 write offer (metric sq) [] =
      (↑(96^12:Nat):Rat)*(amount sq:Rat) := by
  rw [slotted,←scale_law,match_words (marked_suffix sq),scale_law,integrated_marks]

theorem reduce_amounts {x y : Rat} (a : 64*x=(↑(96^12:Nat):Rat)*(3937680:Rat))
    (b : 1024*y=(↑(96^12:Nat):Rat)*(2097144:Rat)) :
    (201326592*x=9115*(↑(16*96^16:Nat):Rat)) ∧
    (6442450944*y=9709*(↑(16*96^16:Nat):Rat)) ∧
    (20480*x<(↑(16*96^16:Nat):Rat)) ∧ (655360*y<(↑(16*96^16:Nat):Rat)) := by
  grind

theorem exact_rates :
    (201326592*fullLoss 4 write offer ae []=9115*(↑(16*96^16:Nat):Rat)) ∧
    (6442450944*fullLoss 4 write offer se []=9709*(↑(16*96^16:Nat):Rat)) ∧
    (20480*fullLoss 4 write offer ae []<(↑(16*96^16:Nat):Rat)) ∧
    (655360*fullLoss 4 write offer se []<(↑(16*96^16:Nat):Rat)) :=
  reduce_amounts (exact_charge false) (exact_charge true)

end Nine

#print axioms Nine.marked_suffix
#print axioms Nine.integrated_marks
#print axioms Nine.exact_charge
#print axioms Nine.reduce_amounts
#print axioms Nine.exact_rates
