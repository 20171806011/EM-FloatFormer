import Parity
namespace Bridge
open Rolling Beacon

variable {n m i j k a b : Nat}

theorem pent_spin (p : 0<n) (i x : Nat) : spin n i (pent n x)=pent n (spin n i x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [spin,ih,spin,pent_turn p]

theorem spin_unique (p : 0<n) (h : i<n) (l : j<n)
    (e : spin n i 1=spin n j 1) : i=j := by
  have v : (n-i)%n<n := Nat.mod_lt _ p
  have z := congrArg (fun x : Nat => x.testBit ((n-i)%n)) e
  rw [delta v h,delta v l] at z
  by_cases u : i=0
  · rw [u,Nat.sub_zero,Nat.mod_self] at z
    simp at z;omega
  · rw [Nat.mod_eq_of_lt (by omega : n-i<n)] at z
    grind

theorem orbit_live (p : 0<n) (h : i<n) : spin n i 1≠0 := by
  intro e
  have v : (n-i)%n<n := Nat.mod_lt _ p
  have z := delta v h
  rw [e,Nat.zero_testBit] at z
  by_cases u : i=0
  · simp [u] at z
  · rw [Nat.mod_eq_of_lt (by omega : n-i<n)] at z;grind

theorem seven_live (e : n=3*(5*m+4)) (l : a<8) (u : a≠0) : seven n a≠0 := by
  have p : 0<n := by omega
  rw [seven,ite_eq_right u,pent_spin p]
  exact fun x => orbit_live p (offset_facts (by omega : 8≤n) l).1
    (pent_null p e (spin_bounded p (one_small p) _) x)

theorem seven_unique (e : n=3*(5*m+4)) (h : a<8) (l : b<8)
    (q : seven n a=seven n b) : a=b := by
  by_cases u : a=0
  · by_cases w : b=0
    · omega
    · rw [u] at q
      exact False.elim (seven_live e l w q.symm)
  by_cases v : b=0
  · rw [v] at q
    exact False.elim (seven_live e h u q)
  have p : 0<n := by omega
  rw [seven,seven,ite_eq_right u,ite_eq_right v,pent_spin p,pent_spin p] at q
  have r := pent_inj p e (spin_bounded p (one_small p) _) (spin_bounded p (one_small p) _) q
  have s := spin_unique p (offset_facts (by omega : 8≤n) h).1 (offset_facts (by omega : 8≤n) l).1 r
  unfold offset at s
  grind

theorem three_unique (p : 0<k) (h : a<8) (l : b<8) (q : three k a=three k b) : a=b :=
  (three_spaced p).decoder _ _ h l (by intro i _;rw [q])

end Bridge

#print axioms Bridge.pent_spin
#print axioms Bridge.spin_unique
#print axioms Bridge.orbit_live
#print axioms Bridge.seven_live
#print axioms Bridge.seven_unique
#print axioms Bridge.three_unique
