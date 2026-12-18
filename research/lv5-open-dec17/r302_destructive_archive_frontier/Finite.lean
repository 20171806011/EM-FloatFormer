import Lean
def fused (x e : Nat) :=
  min ((16-x)*(16-e)) (x*e) + min ((16-x)*e) (x*(16-e))
theorem numericalFusion :
  ((List.range 9).all fun x => (List.range 9).all fun e =>
    fused x e == 16*min x e) = true := by decide
#print axioms numericalFusion
