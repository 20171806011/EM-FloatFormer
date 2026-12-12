import OneMore
namespace Reset
open Finset
open scoped Classical

theorem clocks :
    capacity 4 4 2 [0,0,0,2]=11 ∧
    capacity 4 4 2 [0,1,0,1]=10 ∧
    capacity 4 4 2 [1,1,0,0]=4 := by decide

theorem numerical_gap (q w : ℕ) (deadline : q≤4) :
    capacity 4 4 w (terminal q w)≠10 := by
  rw [terminal_capacity]
  have finite : ∀ k l : Fin 5,capacity k.val 4 k.val (terminal l.val k.val)≠10 := by decide
  have f := finite ⟨min 4 w,by omega⟩ ⟨q,by omega⟩
  rw [terminal_capacity,min_self] at f
  exact f

theorem calendar_gap :
    Feasible (Fin 10) Unit 8 4 2 [0,1,0,1] ∧
    ¬Feasible (Fin 11) Unit 8 4 2 [0,1,0,1] ∧
    Feasible (Fin 11) Unit 8 4 2 [0,0,0,2] ∧
    ¬Feasible (Fin 5) Unit 8 4 2 [1,1,0,0] := by
  simp only [calendar_exact,Fintype.card_fin,Fintype.card_unit]
  decide

theorem held_predictions :
    capacity 4 3 3 [0,0,0,0,3]=20 ∧
    capacity 4 3 3 [0,1,0,1,1]=19 ∧
    capacity 4 3 3 [1,0,1,0,1]=15 ∧
    capacity 4 3 3 [1,1,1,0,0]=8 := by decide

theorem scale_example :
    (Readable (stored (d:=0) (n:=100)) (Tag 0) 100 100 ∧
      ¬Readable (stored (d:=0) (n:=100)) (Tag 0) 100 99) ∧
    (Readable (stored (d:=0) (n:=100)) (Tag 0) 101 50 ∧
      ¬Readable (stored (d:=0) (n:=100)) (Tag 0) 101 49) := by
  rw [minimum_read_exact,minimum_read_exact,one_more_exact,one_more_exact]
  decide

#print axioms clocks
#print axioms numerical_gap
#print axioms calendar_gap
#print axioms held_predictions
#print axioms scale_example
end Reset
