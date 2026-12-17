import OddPeriod
namespace OrbitU
open Rolling Bridge Rotor

variable {b : Nat} {u v w z : Reg b} {i j : Fin b}

theorem sparse_self (u : Reg b) : Sparse u u := fun _ _ a _ => False.elim (a rfl)

theorem sparse_reverse (h : Sparse u v) : Sparse v u :=
  fun _ _ a c => h _ _ (Ne.symm a) (Ne.symm c)

def exchange (i j k : Fin b) : Fin b := if k=i then j else if k=j then i else k

theorem exchange_twice (i j k : Fin b) : exchange i j (exchange i j k)=k := by
  unfold exchange;grind

theorem exchange_takes (i j k : Fin b) : exchange i j k=i ↔ k=j := by
  unfold exchange;grind

def orient (i j : Fin b) (u w x : Reg b) : Reg b := fun k =>
  (x (exchange i j k) ^^ u (exchange i j k)) ^^ w k

theorem orient_start (i j : Fin b) (u w : Reg b) : orient i j u w u=w := by
  funext k
  simp [orient]

theorem orient_injective {y x : Reg b} (h : orient i j u w x=orient i j u w y) :
    x=y := by
  funext k
  have g := congrFun h (exchange i j k)
  simpa only [orient,exchange_twice,Bool.xor_left_inj] using g

theorem orient_one (i j : Fin b) (u w : Reg b) {x y : Reg b}
    (h : Sparse x y) : Sparse (orient i j u w x) (orient i j u w y) := by
  intro a c p q
  have z := h (exchange i j a) (exchange i j c)
    (fun e => p (by simp only [orient,e])) (fun e => q (by simp only [orient,e]))
  simpa only [exchange_twice] using congrArg (exchange i j) z

theorem orient_end (a : Sparse u v) (c : Sparse w z) (p : u i≠v i) (q : w j≠z j) :
    orient i j u w v=z := by
  funext k
  unfold orient
  by_cases e : k=j
  · subst k
    rw [(exchange_takes i j j).mpr rfl,Bool.eq_not_of_ne (Ne.symm p),Bool.eq_not_of_ne q]
    simp
  · have x : u (exchange i j k)=v (exchange i j k) := by
      by_cases m : u (exchange i j k)=v (exchange i j k)
      · exact m
      exact False.elim (e ((exchange_takes i j k).mp (a _ _ m p)))
    have y : w k=z k := by
      by_cases m : w k=z k
      · exact m
      exact False.elim (e (c _ _ m q))
    simp [x,y]

theorem differing_bit (e : u≠v) : ∃ i, u i≠v i := by
  by_cases h : ∃ i, u i≠v i
  · exact h
  exfalso
  apply e
  funext i
  by_cases g : u i=v i
  · exact g
  · exact False.elim (h ⟨i,g⟩)

def shift (u x : Reg b) : Reg b := fun i => x i ^^ u i

theorem shift_zero (u : Reg b) : shift u u=initial b := by
  funext i; simp [shift,initial]

theorem shift_injective (h : shift u w=shift u z) : w=z := by
  funext i
  exact Bool.xor_left_inj.mp (congrFun h i)

theorem shift_sparse (u : Reg b) (h : Sparse w z) : Sparse (shift u w) (shift u z) :=
  fun i j a c => h i j (fun e => a (Bool.xor_left_inj.mpr e))
    (fun e => c (Bool.xor_left_inj.mpr e))

end OrbitU

#print axioms OrbitU.sparse_self
#print axioms OrbitU.sparse_reverse
#print axioms OrbitU.exchange_twice
#print axioms OrbitU.exchange_takes
#print axioms OrbitU.orient_start
#print axioms OrbitU.orient_injective
#print axioms OrbitU.orient_one
#print axioms OrbitU.orient_end
#print axioms OrbitU.differing_bit
#print axioms OrbitU.shift_zero
#print axioms OrbitU.shift_injective
#print axioms OrbitU.shift_sparse
