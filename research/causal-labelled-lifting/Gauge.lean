import Mathlib.Data.Nat.Bits

/-!
A public table of Gray-code gauges compiles a tagged binary
modular addition into a single physical toggle on that very tick.
The word is a zero-extended k-bit function.
-/
namespace Gauge

theorem one_carry (k n : ℕ) (hk : 0 < k) :
    ∃ r, r < k ∧ ∀ i < k, (1+n).testBit i = (n.testBit i ^^ decide (i ≤ r)) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases he : (1+n)/2 = n/2
    · refine ⟨0,by omega,?_⟩
      intro i _
      cases i with
      | zero =>
        have h := Nat.testBit_two_pow_add_eq n 0
        simpa using h
      | succ i =>
        rw [Nat.testBit_add_one,he,← Nat.testBit_add_one]
        simp
    · by_cases h : 0 < k
      · obtain ⟨r,hr,hc⟩ := ih (n/2) h
        refine ⟨r+1,by omega,?_⟩
        intro i hi
        cases i with
        | zero => simpa using Nat.testBit_two_pow_add_eq n 0
        | succ i =>
          have he' : (1+n)/2 = 1+n/2 := by omega
          rw [Nat.testBit_add_one,he',hc i (by omega),← Nat.testBit_add_one]
          simp
      · refine ⟨0,by omega,?_⟩
        intro i hi
        obtain rfl : i = 0 := by omega
        simpa using Nat.testBit_two_pow_add_eq n 0

theorem carry (k n j : ℕ) (hj : j < k) :
    ∃ r, j ≤ r ∧ r < k ∧ ∀ i < k, (2^j+n).testBit i =
      (n.testBit i ^^ decide (j ≤ i ∧ i ≤ r)) := by
  obtain ⟨s,hs,hc⟩ := one_carry (k-j) (n/2^j) (by omega)
  refine ⟨s+j,by omega,by omega,?_⟩
  intro i hi
  by_cases he : i < j
  · rw [Nat.testBit_two_pow_add_gt he]
    simp [Nat.not_le.mpr he]
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ i)
    rw [Nat.add_comm j l,Nat.testBit_add,Nat.add_div_left _ (Nat.pow_pos (by decide)),
        Nat.add_comm (_ / _) 1, hc l (by omega), ← Nat.testBit_add]
    simp

def digit (k n i : ℕ) : Bool := (n % 2^k).testBit i
def gray (k n i : ℕ) : Bool := digit k n i ^^ digit k n (i+1)
def gaugeStep (m : ℕ → Bool) (j i : ℕ) : Bool := m i ^^ decide (i+1 = j)
def code (k n : ℕ) (m : ℕ → Bool) (i : ℕ) : Bool := gray k n i ^^ m i

theorem carry_word (k n j : ℕ) (hj : j < k) :
    ∃ r, j ≤ r ∧ r < k ∧ ∀ i, digit k (2^j+n) i =
      (digit k n i ^^ decide (j ≤ i ∧ i ≤ r)) := by
  obtain ⟨r,h1,h2,h⟩ := carry k n j hj
  refine ⟨r,h1,h2,?_⟩
  intro i
  unfold digit
  by_cases hi : i < k
  · simp [Nat.testBit_mod_two_pow, hi, h i hi]
  · simp [Nat.testBit_mod_two_pow, hi, show ¬i ≤ r by omega]

theorem edge (j i r : ℕ) (h : j ≤ r) :
    (decide (j ≤ i ∧ i ≤ r) ^^ decide (j ≤ i+1 ∧ i+1 ≤ r)) =
    (decide (i+1 = j) ^^ decide (i=r)) := by
  by_cases c : i+1 = j
  · rw [decide_eq_false (by omega : ¬(j ≤ i ∧ i ≤ r)),
        decide_eq_true (by omega : j ≤ i+1 ∧ i+1 ≤ r),
        decide_eq_true c,decide_eq_false (by omega : ¬i=r)]
    rfl
  · by_cases d : i = r
    · rw [decide_eq_true (by omega : j ≤ i ∧ i ≤ r),
          decide_eq_false (by omega : ¬(j ≤ i+1 ∧ i+1 ≤ r)),
          decide_eq_false c,decide_eq_true d]
      rfl
    · have eq : (j ≤ i ∧ i ≤ r) ↔ (j ≤ i+1 ∧ i+1 ≤ r) := by omega
      simp only [eq,Bool.xor_self,decide_eq_false c,decide_eq_false d]

theorem gray_flip (k n j : ℕ) (hj : j < k) :
    ∃ r, j ≤ r ∧ r < k ∧ ∀ i, gray k (2^j+n) i =
      (gray k n i ^^ (decide (i+1 = j) ^^ decide (i=r))) := by
  obtain ⟨r,h1,h2,h⟩ := carry_word k n j hj
  refine ⟨r,h1,h2,?_⟩
  intro i
  unfold gray
  rw [h,h,← edge j i r h1]
  generalize digit k n i = a
  generalize digit k n (i+1) = b
  generalize decide (j ≤ i ∧ i ≤ r) = c
  generalize decide (j ≤ i+1 ∧ i+1 ≤ r) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem masked_one (k n j : ℕ) (m : ℕ → Bool) (hj : j < k) :
    ∃ r, j ≤ r ∧ r < k ∧ ∀ i,
    code k (2^j+n) (gaugeStep m j) i = (code k n m i ^^ decide (i=r)) := by
  obtain ⟨r,h1,h2,h⟩ := gray_flip k n j hj
  refine ⟨r,h1,h2,?_⟩
  intro i
  unfold code gaugeStep
  rw [h]
  generalize gray k n i = a
  generalize m i = b
  generalize decide (i+1 = j) = c
  generalize decide (i=r) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem masked_zero (k n j : ℕ) (m : ℕ → Bool) (i : ℕ) :
    code k n (gaugeStep m j) i = (code k n m i ^^ decide (i+1=j)) := by
  unfold code gaugeStep
  rw [Bool.xor_assoc]

theorem inactive_digit (k n i : ℕ) (hi : k ≤ i) : digit k n i = false := by
  simp [digit, Nat.testBit_mod_two_pow, Nat.not_lt.mpr hi]

theorem xor_cancel (a b c : Bool) (h : (a ^^ c) = (b ^^ c)) : a=b := by
  cases a <;> cases b <;> cases c <;> trivial

theorem decode_unique (k n p : ℕ) (m : ℕ → Bool)
    (h : ∀ i < k, code k n m i = code k p m i) : n % 2^k = p % 2^k := by
  have aux : ∀ d i : ℕ, k ≤ i + d → digit k n i = digit k p i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [inactive_digit _ _ _ (by omega),inactive_digit _ _ _ (by omega)]
    | succ d ih =>
      intro i hi
      by_cases e : i < k
      · have he := xor_cancel _ _ _ (h i e)
        change gray k n i = gray k p i at he
        unfold gray at he
        rw [ih (i+1) (by omega)] at he
        exact xor_cancel _ _ _ he
      · rw [inactive_digit _ _ _ (by omega),inactive_digit _ _ _ (by omega)]
  exact Nat.eq_of_testBit_eq (fun i => aux k i (by omega))

def One (k : ℕ) (u v : ℕ → Bool) : Prop :=
  ∀ i < k, ∀ j < k, u i ≠ v i → u j ≠ v j → i=j

theorem masked_tick (k n j : ℕ) (m : ℕ → Bool) (hj : j < k) (b : Bool) :
    One k (code k n m) (code k ((if b then 2^j else 0)+n) (gaugeStep m j)) := by
  intro s hs t ht
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,masked_zero]
    by_cases e : s+1 = j
    · by_cases d : t+1 = j
      · omega
      · simp [d]
    · simp [e]
  | true =>
    obtain ⟨r,_,_,h⟩ := masked_one k n j m hj
    simp only [↓reduceIte,h]
    by_cases e : s=r
    · by_cases d : t=r
      · omega
      · simp [d]
    · simp [e]

theorem residue_congr (k n p : ℕ) (m : ℕ → Bool) (h : n % 2^k = p % 2^k) :
    code k n m = code k p m := by
  funext i
  simp [code,gray,digit,h, -Nat.testBit_mod_two_pow]

theorem update_congr (k n p j : ℕ) (m : ℕ → Bool)
    (h : ∀ i < k, code k n m i = code k p m i) (b : Bool) :
    code k ((if b then 2^j else 0)+n) (gaugeStep m j) =
    code k ((if b then 2^j else 0)+p) (gaugeStep m j) := by
  apply residue_congr
  have r := decode_unique k n p m h
  rw [Nat.add_comm _ n,Nat.add_comm _ p,← Nat.mod_add_mod n,
      ← Nat.mod_add_mod p,r]

/-- Two distinct incomparable one-bit changes of a common word
    cannot also be at distance at most one from each other. -/
theorem no_triangle (k : ℕ) (u v w : ℕ → Bool)
    (uv : One k u v) (uw : One k u w) (vw : One k v w)
    (a : ∃ i < k, u i ≠ v i) (b : ∃ j < k, u j ≠ w j) :
    ∀ l < k, v l = w l := by
  obtain ⟨i,hi,di⟩ := a
  obtain ⟨j,hj,dj⟩ := b
  have ij : i=j := by
    apply Classical.byContradiction
    intro h
    have p : u i = w i := Classical.byContradiction fun he => h (uw i hi j hj he dj)
    have q : u j = v j := Classical.byContradiction fun he => h (uv i hi j hj di he)
    exact h (vw i hi j hj (by rwa [← p,ne_comm]) (by rwa [← q]))
  subst j
  intro l hl
  by_cases h : i=l
  · subst l
    revert di dj
    cases u i <;> cases v i <;> cases w i <;> decide
  · have p : u l = w l := Classical.byContradiction fun he => h (uw i hi l hl dj he)
    have q : u l = v l := Classical.byContradiction fun he => h (uv i hi l hl di he)
    exact q.symm.trans p

#print axioms one_carry
#print axioms carry
#print axioms carry_word
#print axioms edge
#print axioms gray_flip
#print axioms masked_one
#print axioms masked_zero
#print axioms inactive_digit
#print axioms xor_cancel
#print axioms decode_unique
#print axioms masked_tick
#print axioms residue_congr
#print axioms update_congr
#print axioms no_triangle

end Gauge
