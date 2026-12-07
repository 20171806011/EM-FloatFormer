import Std

namespace GainCanary

def answer (a b : Int) (lower : Bool) : Bool :=
  if lower then decide (a < b) else decide (b < a)

theorem reverse_non_tied (a b : Int) (lower : Bool) (h : a ≠ b) :
    answer b a lower = !answer a b lower := by
  by_cases hab : a < b
  · have hba : ¬ b < a := by omega
    cases lower <;> simp [answer,hab,hba]
  · have hba : b < a := by omega
    cases lower <;> simp [answer,hab,hba]

theorem switch_query_non_tied (a b : Int) (lower : Bool) (h : a ≠ b) :
    answer a b (!lower) = !answer a b lower := by
  by_cases hab : a < b
  · have hba : ¬ b < a := by omega
    cases lower <;> simp [answer,hab,hba]
  · have hba : b < a := by omega
    cases lower <;> simp [answer,hab,hba]

theorem irrelevant_slots_preserve {n} (x y : Fin n → Int) (i j : Fin n)
    (hi : x i = y i) (hj : x j = y j) (lower : Bool) :
    answer (x i) (x j) lower = answer (y i) (y j) lower := by rw [hi,hj]

#print axioms reverse_non_tied
#print axioms switch_query_non_tied
#print axioms irrelevant_slots_preserve
end GainCanary
