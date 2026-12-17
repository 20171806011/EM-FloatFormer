import Std
namespace IIDReference

/-- Translation invariance of a one-report mass function. Weights need not be normalized. -/
def Period (p : Int → Nat) (d : Int) : Prop := ∀ z, p (z+d) = p z

theorem period_zero (p : Int → Nat) : Period p 0 := by
  intro z
  simp

theorem period_add (p : Int → Nat) {a b : Int} (ha : Period p a) (hb : Period p b) :
    Period p (a+b) := by
  intro z
  rw [← Int.add_assoc, hb, ha]

theorem period_neg (p : Int → Nat) {d : Int} (hd : Period p d) : Period p (-d) := by
  intro z
  have h := hd (z-d)
  rw [show z-d+d=z by omega] at h
  rwa [show z+ -d = z-d by omega, eq_comm]

def reportWeight (p : Int → Nat) (y : Int) : List Int → Nat
  | [] => 1
  | z::zs => p (z-y) * reportWeight p y zs

theorem repeat_equiv (p : Int → Nat) (y y' : Int) :
    Period p (y'-y) ↔ ∀ reports, reportWeight p y reports = reportWeight p y' reports := by
  constructor
  · intro h reports
    induction reports with
    | nil => rfl
    | cons z zs ih =>
      unfold reportWeight
      rw [ih, show z-y = (z-y')+(y'-y) by omega, h]
  · intro h z
    have hh := h [z+y']
    simp only [reportWeight, Nat.mul_one] at hh
    have a : z+y'-y=z+(y'-y) := by omega
    have b : z+y'-y'=z := by omega
    simpa only [a,b] using hh

theorem right_residue (m a b : Int) : (a%m+b)%m = (a+b)%m := by
  rw [Int.add_emod (a%m) b, Int.emod_emod, ← Int.add_emod a b]

theorem same_difference_residue (n a b s : Int) (h : a % n = b % n) :
    (a-s)%n = (b-s)%n := by
  rw [Int.sub_emod a s, Int.sub_emod b s, h]

/-- A proper complement of j≤n consecutive ticks projects to a quotient complement of
exactly j consecutive ticks. This is an iff over every observationally aliased offset. -/
theorem projected_hit (m n j t b : Int) (hn : 0<n) (hnm : n≤m)
    (hd : n ∣ m) (hj : j≤n) :
    (∃ z : Int, z%n=t%n ∧ (z-b)%m<j) ↔ (t-b)%n<j := by
  constructor
  · rintro ⟨z,hz,hbad⟩
    have hnon : 0≤(z-b)%m := Int.emod_nonneg _ (by omega)
    have hlt : (z-b)%m<n := by omega
    have he := Int.emod_emod_of_dvd (z-b) hd
    rw [Int.emod_eq_of_lt hnon hlt] at he
    rw [← same_difference_residue n z t b hz, ← he]
    exact hbad
  · intro h
    let d := (t-b)%n
    have hnd : 0≤d := Int.emod_nonneg _ (by omega)
    have hld : d<n := Int.emod_lt_of_pos _ hn
    refine ⟨d+b, ?_, ?_⟩
    · dsimp [d]
      rw [right_residue,show t-b+b=t by omega]
    · rw [show d+b-b=d by omega, Int.emod_eq_of_lt hnd (by omega : d<m)]
      exact h

/-- If the proper complement covers at least one quotient period, no quotient class is safe. -/
theorem quotient_no_safe (m n j t b : Int) (hn : 0<n) (hnm : n≤m) (hd : n ∣ m)
    (hj : n≤j) :
    ∃ z : Int, z%n=t%n ∧ (z-b)%m<j := by
  obtain ⟨z,hz,hl⟩ := (projected_hit m n n t b hn hnm hd (by omega)).mpr
    (Int.emod_lt_of_pos _ hn)
  exact ⟨z,hz,by omega⟩

/-- Translate the quotient radius budget into the original circle budget. -/
theorem quotient_budget (m n r a b : Int) :
    a+b ≤ (n-(m-(2*r+1)))+1 ↔ a+b ≤ 2*r+2-(m-n) := by omega

/-- Integer mass of an acceptance arc: baseline r likelihood weight per parity,
plus one extra on the favored parity. The maximum picks greater posterior mass. -/
theorem parity_bayes_mass (r a b : Nat) :
    max ((r+1)*a+r*b) (r*a+(r+1)*b) = r*(a+b)+max a b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (by omega)]
    omega
  · rw [Nat.max_eq_left (by omega : b ≤ a), Nat.max_eq_left (by omega)]
    omega

/-- A circle of length 2h preserves parity under wrap. -/
theorem wrap_parity (h z : Int) : (z%(2*h))%2=z%2 := by
  exact Int.emod_emod_of_dvd z ⟨h,rfl⟩

def evenTicks : Nat → Nat → Nat
  | _,0 => 0
  | start,k+1 => (if start%2=0 then 1 else 0)+evenTicks (start+1) k

theorem paired_ticks (s k : Nat) : evenTicks s (2*k) = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [evenTicks]
    rw [ih (s+1+1)]
    split <;> split <;> omega

theorem odd_ticks (s r : Nat) :
    evenTicks s (2*r+1) = r+(if s%2=0 then 1 else 0) := by
  simp only [evenTicks, paired_ticks]
  omega

/-- For two rational likelihood weights b≥a the class with fewer disagreeing
reports is MAP. The integer likelihood normalization cancels. -/
theorem majority_likelihood_order (a b q k : Nat) (hab : a ≤ b) (hk : k ≤ q-k) :
    a^(q-k)*b^k ≤ a^k*b^(q-k) := by
  let j := q-k-k
  have eq : q-k=k+j := by dsimp [j]; omega
  rw [eq, Nat.pow_add, Nat.pow_add]
  have hl := Nat.mul_le_mul_left (a^k*b^k) (Nat.pow_le_pow_left hab j)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hl

/-- Recover total Bayes mass per report from the larger binary likelihood. -/
theorem max_min_total (rs : List (Nat × Nat)) :
    (rs.map (fun ab => max ab.1 ab.2)).sum +
    (rs.map (fun ab => min ab.1 ab.2)).sum =
    (rs.map (fun ab => ab.1+ab.2)).sum := by
  induction rs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.sum_cons]; omega

#print axioms majority_likelihood_order
#print axioms max_min_total
#print axioms period_zero
#print axioms period_add
#print axioms period_neg
#print axioms repeat_equiv
#print axioms right_residue
#print axioms same_difference_residue
#print axioms projected_hit
#print axioms quotient_no_safe
#print axioms quotient_budget
#print axioms parity_bayes_mass
#print axioms wrap_parity
#print axioms paired_ticks
#print axioms odd_ticks
end IIDReference
