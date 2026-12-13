import PivotParity
namespace Pivotal

theorem dot_complete {n i j : Nat} (a : i<2^n) (b : j<2^n)
    (u : i≠0) (v : j≠0) (z : i≠j) (x y : Bool) :
    ∃ t, t<2^n ∧ dot n i t=x ∧ dot n j t=y := by
  obtain ⟨p,l,h⟩ := dot_diff a b z
  cases r : dot n i p with
  | true =>
    have k : dot n j p=false := by cases t : dot n j p <;> simp_all
    obtain ⟨q,m,w⟩ := dot_true b v
    let e := (x ^^ (y && dot n i q))
    refine ⟨_,Nat.xor_lt_two_pow (select_lt l e) (select_lt m y),?_,?_⟩
    · rw [dot_add,dot_select,dot_select,r,Bool.and_true]
      unfold e;rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    · simp [dot_add,dot_select,k,w]
  | false =>
    have k : dot n j p=true := by cases t : dot n j p <;> simp_all
    obtain ⟨q,m,w⟩ := dot_true a u
    let e := (y ^^ (x && dot n j q))
    refine ⟨_,Nat.xor_lt_two_pow (select_lt l e) (select_lt m x),?_,?_⟩
    · simp [dot_add,dot_select,r,w]
    · rw [dot_add,dot_select,dot_select,k,Bool.and_true]
      unfold e;rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def richMask (n i z w : Nat) := dot n i z ^^ decide (w=i)

theorem two_tasks {n i j : Nat} (a : i<2^n) (b : j<2^n)
    (u : i≠0) (v : j≠0) (z : i≠j) (w : Nat) :
    ∃ shift : Nat → Nat, ∀ p, p<2^n →
      shift p<2^n ∧ shift (shift p)=p ∧
      dot n i (shift p)=richMask n i p w ∧
      dot n j (shift p)=richMask n j p w := by
  obtain ⟨t,l,f,g⟩ := dot_complete a b u v z (decide (w=i)) (decide (w=j))
  refine ⟨fun p => p ^^^ t,?_⟩
  intro p s
  refine ⟨Nat.xor_lt_two_pow s l,?_,?_,?_⟩
  · simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · rw [dot_add,f];rfl
  · rw [dot_add,g];rfl

theorem payload_shift {s a b p : Nat} (u : p<2^s) (v : a<2^s) (w : b<2^s) :
    p ^^^ (a ^^^ b)<2^s ∧ a ^^^ (a ^^^ b)=b ∧
    (p ^^^ (a ^^^ b)) ^^^ (a ^^^ b)=p := by
  refine ⟨Nat.xor_lt_two_pow u (Nat.xor_lt_two_pow v w),?_,?_⟩
  · rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

end Pivotal

#print axioms Pivotal.dot_complete
#print axioms Pivotal.two_tasks
#print axioms Pivotal.payload_shift
