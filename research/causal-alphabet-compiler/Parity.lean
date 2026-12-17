import PentOrbit
namespace Bridge
open Rolling Beacon

variable {n m i j k a b : Nat}

theorem delta (h : i<n) (p : j<n) :
    (spin n j 1).testBit i = decide (i+j=0 ∨ i+j=n) := by
  rw [spin_at _ h]
  have eq : (i+j)%n=0 ↔ i+j=0 ∨ i+j=n := by
    by_cases e : i+j<n
    · rw [Nat.mod_eq_of_lt e];omega
    · rw [Nat.mod_eq_sub_mod (by omega : n≤i+j),Nat.mod_eq_of_lt (by omega : i+j-n<n)]
      omega
  exact Bool.eq_iff_iff.mpr (by rw [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_iff,eq])

theorem pent_bits (p : 8≤n) (h : i<n) :
    (pent n 1).testBit i=decide (i=0 ∨ n≤i+4) := by
  rw [pent,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,
    delta h (by omega : 1<n),delta h (by omega : 2<n),delta h (by omega : 3<n),
    delta h (by omega : 4<n),show (1:Nat).testBit i=decide (i=0) from
      Bool.eq_iff_iff.mpr (by rw [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_iff])]
  grind

theorem offset_facts (p : 8≤n) (h : a<8) :
    offset n a<n ∧ (offset n a=0 ∨ n≤offset n a+4 ↔ a%2=1 ∨ a=0) := by
  unfold offset
  split
  · omega
  · split <;> omega

theorem seven_parity (p : 8≤n) (h : a<8) : (seven n a).testBit 0=a.testBit 0 := by
  by_cases e : a=0
  · subst a;rfl
  obtain ⟨j,q⟩ := offset_facts p h
  rw [seven,ite_eq_right e,exposed j,pent_bits p j,Nat.testBit_zero]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff,decide_eq_true_iff,q];omega)

theorem low_three (p : 0<k) (a : Nat) : (three k a).testBit 0=a.testBit 0 := by
  simpa using site_bit p (by decide : 0<3) a

theorem parts {g : Nat → Nat} (good : ∀ i, i<8 → (g i).testBit 0=i.testBit 0)
    (x : Nat) (ha : a<8) (hb : b<8) :
    (forecast (shift n g x a)=forecast (shift n g x b) ↔ a%2=b%2) := by
  rw [same_bin,shift,shift,Nat.testBit_xor,Nat.testBit_xor,good a ha,good b hb]
  have eq : a.testBit 0=b.testBit 0 ↔ a%2=b%2 := by simp [Nat.testBit_zero];omega
  rw [←eq]
  cases (turn n x).testBit 0 <;> simp

theorem uniform (x y : Nat) :
    (∀ a, 2≤wt 8 x y a) ∧ total 8 (wt 8 x y)=48 ∧
    (wt 8 x y 0:Rat)/48=forecast x ∧ (wt 8 x y 1:Rat)/48=forecast y := by
  obtain a|a := units_le x <;> obtain b|b := units_le y <;>
    refine ⟨?_,?_,unit_mass (by decide : 2<8) x,unit_mass (by decide : 2<8) y⟩
  all_goals first | (intro z; unfold wt;rw [a,b];grind) | (simp [total,wt,a,b])

end Bridge

#print axioms Bridge.delta
#print axioms Bridge.pent_bits
#print axioms Bridge.offset_facts
#print axioms Bridge.seven_parity
#print axioms Bridge.low_three
#print axioms Bridge.parts
#print axioms Bridge.uniform
