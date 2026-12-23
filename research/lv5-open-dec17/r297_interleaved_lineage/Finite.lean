import Lean
def bit (n i : Nat) := (n / 2^i) % 2
def mult (g m d : Nat) :=
 ((List.range 4).filter (fun w =>
   let tuple := [bit w g,bit w 0,bit w 1]
   (List.range 3).all fun j => bit m j == 0 || tuple[j]?.getD 0 == d)).length
def ok (g m d : Nat) :=
  let size := ((List.range 3).filter fun j => bit m j = 1).length
  decide ((if size = 1 then 2 else 1) ≤ mult g m d)
theorem localAll : ([0,1].all fun g => (List.range 7).all fun n =>
  [0,1].all fun d => ok g (n+1) d) = true := by decide
#print axioms localAll
