import PivotSums
namespace Pivotal

abbrev Table := Nat → Nat → Nat
abbrev Answers := Nat → Nat
def matchBit (a b : Nat) := if a=b then 1 else 0
def hits (m : Nat) (x g : Answers) := sigma m (fun i => matchBit (x i) (g i))
def near (m T : Nat) (x g : Answers) := if T ≤ hits m x g then 1 else 0
def listSize (N m T : Nat) (A : Table) (g : Answers) := sigma N (fun x => near m T (A x) g)
def Sparse (N m T L : Nat) (A : Table) := ∀ g, listSize N m T A g ≤ L

theorem atMostOne (N : Nat) (p : Nat → Nat)
    (b : ∀ x, x<N → p x≤1)
    (s : ∀ x y, x<N → y<N → 0<p x → 0<p y → x=y) : sigma N p≤1 := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [sigma]
    by_cases h : 0<p n
    · have z : sigma n p=0 := by
        have c (i : Nat) (l : i<n) : p i=0 := by
          apply Decidable.byContradiction;intro x
          have := s i n (by omega) (by omega) (by omega) h
          omega
        rw [same c,constant,Nat.mul_zero]
      rw [z,Nat.zero_add]
      exact b _ (by omega)
    · have t := ih (fun i l => b i (by omega))
        (fun i j x y => s i j (by omega) (by omega))
      omega

theorem hit_cap (m : Nat) (x g : Answers) : hits m x g≤m := by
  have q (i : Nat) (_ : i<m) : matchBit (x i) (g i)≤1 := by unfold matchBit;split <;> decide
  simpa only [hits,constant,Nat.mul_one] using mono q

theorem hit_witness (m : Nat) (x g : Answers) {t : Nat} (l : t≤m)
    (r : ∀ i, i<t → x i=g i) : t≤hits m x g := by
  have p (i : Nat) (h : i<t) : matchBit (x i) (g i)=1 := by simp [matchBit,r i h]
  obtain ⟨u,z⟩ := Nat.exists_eq_add_of_le l
  rw [hits,z,slice,same p,constant,Nat.mul_one]
  exact Nat.le_add_right _ _

theorem triangle_hits (m : Nat) (x y g : Answers) :
    hits m x g+hits m y g≤m+hits m x y := by
  have e (i : Nat) (_ : i<m) :
      matchBit (x i) (g i)+matchBit (y i) (g i)≤1+matchBit (x i) (y i) := by
    unfold matchBit
    split <;> split <;> split <;> omega
  simpa only [hits,unionSum,constant,Nat.mul_one] using mono e

theorem one_list {N m T : Nat} {A : Table} (s : 3*m+1<4*T)
    (l : ∀ i j, i<N → j<N → i≠j → 2*hits m (A i) (A j) ≤ m+1) :
    Sparse N m T 1 A := by
  intro g
  apply atMostOne
  · intro i _;unfold near;split <;> decide
  · intro i j p q f t
    have z := triangle_hits m (A i) (A j) g
    unfold near at f t
    apply Decidable.byContradiction;intro h
    have := l i j p q h
    split at f <;> split at t <;> omega

end Pivotal

#print axioms Pivotal.atMostOne
#print axioms Pivotal.hit_cap
#print axioms Pivotal.hit_witness
#print axioms Pivotal.triangle_hits
#print axioms Pivotal.one_list
