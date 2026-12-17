import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite dominance, threshold rounding and the algebraic part of the Gaussian
tail comparison. The probabilistic interfaces are explicit hypotheses.
-/
namespace CorrelatedProxy

/-- Counts in order 11, 10, 01, 00. Keep as many 10 and 01 as possible,
promote their surpluses to 11 and fill all remaining positions with the old
00. Each equation states the required number of units on a row or column. -/
theorem type_transport {a b c d A B C D : ℕ}
    (total : a+b+c+d = A+B+C+D) (ones : a ≤ A) (zeros : D ≤ d)
    (phys : a+b ≤ A+B) (proxy : a+c ≤ A+C) :
    ∃ bb ba cc ca db dc da : ℕ,
      bb + ba = b ∧ cc + ca = c ∧ db+dc+da+D = d ∧
      bb + db = B ∧ cc + dc = C ∧ a + ba + ca + da = A := by
  refine ⟨min b B, b-B, min c C, c-C, B-b, C-c, A-a-(b-B)-(c-C), ?_⟩
  omega

/-- Count-level definition of the candidate, including both outer wings. -/
def cut (t k r a d x j : ℕ) : Prop :=
  (k < a ∧ (d ≤ k ∨ t ≤ x)) ∨ (d ≤ k ∧ r ≤ j)

theorem cut_increasing {t k r a d x j A D X J : ℕ} (ha : a ≤ A)
    (hd : D ≤ d) (hx : x ≤ X) (hj : j ≤ J) (h : cut t k r a d x j) :
    cut t k r A D X J := by unfold cut at *; omega

theorem cut_passes {t k r w a b c d : ℕ}
    (hn : a+b+c+d+1 = t+t) (hk : k+w+1=t) (hw : b+c ≤ w) :
    cut t k r a d (a+b) (a+c) ↔ t ≤ a+b := by unfold cut; omega

theorem cut_center {t k r a d x j : ℕ} (ha : a ≤ k) (hd : d ≤ k) :
    cut t k r a d x j ↔ r ≤ j := by unfold cut; omega

/-- Outside the unresolved rectangle R, if this cut is correct then every
reader obeying the two sharp width envelopes must also be correct. -/
theorem outside_optimal {t k r a d x j : ℕ} {F : Prop}
    (low : t ≤ x → k < a → F) (high : x < t → k < d → ¬ F)
    (out : k < a ∨ k < d) (ok : cut t k r a d x j ↔ t ≤ x) :
    F ↔ t ≤ x := by
  unfold cut at ok
  constructor
  · intro h
    by_contra b
    exact high (by omega) (by omega) h
  · intro h
    exact low h (by omega)

section Scores
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Prefix maximum over the first i false-positive propensities. -/
def pref (f : ℕ → K) : ℕ → K
  | 0 => 0
  | i+1 => max (pref f i) (f i)

omit [IsStrictOrderedRing K] in
theorem pref_lower (f : ℕ → K) (i : ℕ) : f i ≤ pref f (i+1) := by
  rw [pref]; exact le_max_right _ _

omit [IsStrictOrderedRing K] in
theorem pref_mono (f : ℕ → K) (i : ℕ) : pref f i ≤ pref f (i+1) := by
  rw [pref]; exact le_max_left _ _

omit [IsStrictOrderedRing K] in
theorem pref_bound (f : ℕ → K) (i : ℕ) (z : K) (hz : 0 ≤ z)
    (h : ∀ j < i, f j ≤ z) : pref f i ≤ z := by
  induction i with
  | zero => simpa [pref] using hz
  | succ i ih =>
    rw [pref]
    exact max_le (ih (fun j hj => h j (by omega))) (h i (by omega))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every nondecreasing probability sequence is a mixture of thresholds.
Here c(0)=0, c(n+1)=1 and the n data classes are j=0,...,n-1. -/
theorem one_class_mix (n j : ℕ) (hj : j < n) (c : ℕ → K) (h₀ : c 0 = 0)
    (h₁ : c (n+1) = 1) (u v : K) :
    (∑ r ∈ range (n+1), (c (r+1)-c r)*(if r ≤ j then u else v)) =
      c (j+1)*u + (1-c (j+1))*v := by
  have hs : (∑ r ∈ range (n+1), (c (r+1)-c r)) = 1 := by
    rw [sum_range_sub, h₁, h₀, sub_zero]
  have he : (∑ r ∈ range (n+1), if r ≤ j then (c (r+1)-c r) else 0) = c (j+1) := by
    have hf : (range (n+1)).filter (fun r => r ≤ j) = range (j+1) := by
      ext r; simp only [mem_filter, mem_range]; omega
    rw [sum_ite, hf, sum_const_zero, add_zero, sum_range_sub, h₀, sub_zero]
  calc
    _ = ∑ r ∈ range (n+1), ((if r ≤ j then c (r+1)-c r else 0)*(u-v) +
           (c (r+1)-c r)*v) := by
      apply sum_congr rfl
      intro r _
      split_ifs <;> ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, he, hs]; ring

/-- An arbitrary reader supplies conditional means f on the negative
physical class and g on the positive class. The crossing inequalities
alone suffice: some single deterministic threshold is no worse. -/
theorem threshold_rounding (n : ℕ) (f g neg pos : ℕ → K)
    (cross : ∀ i j, i ≤ j → j < n → f i ≤ g j)
    (gp : ∀ j < n, 0 ≤ g j) (fu : ∀ i < n, f i ≤ 1)
    (hneg : ∀ j < n, 0 ≤ neg j) (hpos : ∀ j < n, 0 ≤ pos j) :
    ∃ r ≤ n, (∑ j ∈ range n, (f j*neg j + (1-g j)*pos j)) ≤
      ∑ j ∈ range n, (if r ≤ j then neg j else pos j) := by
  let c : ℕ → K := fun i => if i ≤ n then pref f i else 1
  have h₀ : c 0 = 0 := by simp [c, pref]
  have h₁ : c (n+1) = 1 := by simp [c]
  have hc : ∀ i ≤ n, c i ≤ c (i+1) := by
    intro i hi
    by_cases e : i = n
    · subst i
      rw [h₁]
      simpa [c] using pref_bound f n 1 zero_le_one fu
    · have lt : i+1 ≤ n := by omega
      simpa [c, hi, lt] using pref_mono f i
  let score : ℕ → K := fun r => ∑ j ∈ range n, if r ≤ j then neg j else pos j
  have he : (range (n+1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨r, hr, top⟩ := exists_max_image _ score he
  refine ⟨r, by have := mem_range.mp hr; omega, ?_⟩
  calc
    _ ≤ ∑ j ∈ range n, (c (j+1)*neg j + (1-c (j+1))*pos j) := by
      apply sum_le_sum
      intro j hj
      have h := mem_range.mp hj
      have e : c (j+1) = pref f (j+1) := by simp [c, show j+1 ≤ n by omega]
      rw [e]
      have b := pref_bound f (j+1) (g j) (gp j h) (fun i hi => cross i j (by omega) h)
      exact add_le_add (mul_le_mul_of_nonneg_right (pref_lower f j) (hneg j h))
        (mul_le_mul_of_nonneg_right (sub_le_sub_left b _) (hpos j h))
    _ = ∑ i ∈ range (n+1), (c (i+1)-c i)*score i := by
      simp only [score, mul_sum]
      rw [sum_comm (s := range (n+1))]
      apply sum_congr rfl
      intro j hj
      exact (one_class_mix n j (mem_range.mp hj) c h₀ h₁ (neg j) (pos j)).symm
    _ ≤ ∑ i ∈ range (n+1), (c (i+1)-c i)*score r := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (top i hi)
        (sub_nonneg.mpr (hc i (by have := mem_range.mp hi; omega)))
    _ = score r := by rw [← sum_mul, sum_range_sub, h₀, h₁, sub_zero, one_mul]


/-- Ordered likelihood-ratio comparison, allowing zero support and distinct
scores on the two populations. A pair and its transposed pair suffice. -/
theorem pair_compare {p q u v f g F G : K}
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (lr : q*u ≤ p*v)
    (cross : 0 < p → 0 < v → f ≤ G)
    (left : 0 < p → 0 < u → f ≤ g)
    (right : 0 < q → 0 < v → F ≤ G) :
    0 ≤ p*v*(G-f) + q*u*(g-F) := by
  have hqu := mul_nonneg q0 u0
  have hpv := mul_nonneg p0 v0
  by_cases h : 0 < p*v
  · have hp := pos_of_mul_pos_left h v0
    have hv := pos_of_mul_pos_right h p0
    have first := mul_nonneg (sub_nonneg.mpr lr) (sub_nonneg.mpr (cross hp hv))
    by_cases hh : 0 < q*u
    · have hq := pos_of_mul_pos_left hh u0
      have hu := pos_of_mul_pos_right hh q0
      have h1 := mul_nonneg hqu (sub_nonneg.mpr (left hp hu))
      have h2 := mul_nonneg hqu (sub_nonneg.mpr (right hq hv))
      linarith only [first, h1, h2]
    · have qz : q*u = 0 := by linarith
      rw [qz, zero_mul, add_zero]
      exact mul_nonneg hpv (sub_nonneg.mpr (cross hp hv))
  · have qz : q*u = 0 := by linarith
    have pz : p*v = 0 := by linarith
    rw [pz, qz, zero_mul, zero_mul, add_zero]

def LR (n : ℕ) (p q : ℕ → K) :=
  ∀ i j, i ≤ j → j < n → p j * q i ≤ p i * q j

def mean (n : ℕ) (p f : ℕ → K) := ∑ i ∈ range n, p i * f i

theorem cross_compare (n : ℕ) (p q f g : ℕ → K)
    (p0 : ∀ i < n, 0 ≤ p i) (q0 : ∀ i < n, 0 ≤ q i)
    (ps : ∑ i ∈ range n, p i = 1) (qs : ∑ i ∈ range n, q i = 1)
    (lr : LR n p q)
    (cross : ∀ i j, i ≤ j → j < n → 0 < p i → 0 < q j → f i ≤ g j) :
    mean n p f ≤ mean n q g := by
  let z (i j : ℕ) := p i * q j * (g j - f i)
  have step : ∀ i j, i ≤ j → j < n → 0 ≤ z i j + z j i := by
    intro i j ij jn
    have hi : i < n := by omega
    exact pair_compare (p0 i hi) (p0 j jn) (q0 i hi) (q0 j jn)
      (lr i j ij jn) (cross i j ij jn) (cross i i le_rfl hi) (cross j j le_rfl jn)
  have hz : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (z i j + z j i) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    rcases le_total i j with h | h
    · exact step i j h (mem_range.mp hj)
    · rw [add_comm]; exact step j i h (mem_range.mp hi)
  have eq : (∑ i ∈ range n, ∑ j ∈ range n, z i j) = mean n q g - mean n p f := by
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ range n,
          (p i * (q j * g j) - (p i * f i) * q j) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        unfold z; ring
      _ = _ := by
        simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, ps, qs, one_mul, mul_one, mean]
  have eq' : (∑ i ∈ range n, ∑ j ∈ range n, z j i) = mean n q g - mean n p f :=
    (sum_comm (f:= fun i j => z j i)).trans eq
  simp only [sum_add_distrib, eq, eq'] at hz
  linarith

/-- The outer index is k-d (larger means fewer common zeros).
The inner index is a. Conditional row hypotheses are only needed when
both rows have positive probability. -/
theorem two_level_cross (n : ℕ) (p q : ℕ → K)
    (u v f g : ℕ → ℕ → K)
    (p0 : ∀ i < n, 0 ≤ p i) (q0 : ∀ i < n, 0 ≤ q i)
    (ps : ∑ i ∈ range n, p i = 1) (qs : ∑ i ∈ range n, q i = 1)
    (lr : LR n p q)
    (rows : ∀ i j, i ≤ j → j < n → 0 < p i → 0 < q j →
      (∀ l < n, 0 ≤ u i l) ∧ (∀ l < n, 0 ≤ v j l) ∧
      (∑ l ∈ range n, u i l = 1) ∧ (∑ l ∈ range n, v j l = 1) ∧
      LR n (u i) (v j) ∧
      (∀ a b, a ≤ b → b < n → 0 < u i a → 0 < v j b → f i a ≤ g j b)) :
    mean n p (fun i => mean n (u i) (f i)) ≤
      mean n q (fun j => mean n (v j) (g j)) := by
  apply cross_compare n p q _ _ p0 q0 ps qs lr
  intro i j ij h hp hq
  obtain ⟨u0,v0,us,vs,lr',cross⟩ := rows i j ij h hp hq
  exact cross_compare n (u i) (v j) (f i) (g j) u0 v0 us vs lr' cross


/-- Binomial likelihood-ratio inequality before row factors and common
column factors; the zero tails are included. -/
theorem choose_lr {i j m n : ℕ} (ij : i ≤ j) (mn : m ≤ n) :
    m.choose j * n.choose i ≤ m.choose i * n.choose j := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos ij)
  calc
    _ = (m.choose j * j.choose i) * n.choose i := by ring
    _ = (m.choose i * n.choose i) * (m-i).choose (j-i) := by
      rw [Nat.choose_mul ij]; ring
    _ ≤ (m.choose i * n.choose i) * (n-i).choose (j-i) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ = m.choose i * (n.choose i * (n-i).choose (j-i)) := by ring
    _ = _ := by rw [← Nat.choose_mul ij]; ring

/-- Tilting the lower row down and the upper row up preserves the order. -/
theorem tilt_lr (n : ℕ) (p q u v : ℕ → K)
    (p0 : ∀ i < n, 0 ≤ p i) (q0 : ∀ i < n, 0 ≤ q i)
    (u0 : ∀ i < n, 0 ≤ u i) (v0 : ∀ i < n, 0 ≤ v i)
    (lr : LR n p q) (down : ∀ i j, i ≤ j → j < n → u j ≤ u i)
    (up : ∀ i j, i ≤ j → j < n → v i ≤ v j) :
    LR n (fun i => p i * u i) (fun i => q i * v i) := by
  intro i j ij jn
  have hi : i < n := by omega
  have b := mul_le_mul (down i j ij jn) (up i j ij jn) (v0 i hi) (u0 i hi)
  have h := mul_le_mul (lr i j ij jn) b (mul_nonneg (u0 j jn) (v0 i hi))
    (mul_nonneg (p0 i hi) (q0 j jn))
  calc
    _ = (p j * q i) * (u j * v i) := by ring
    _ ≤ (p i * q j) * (u i * v j) := h
    _ = _ := by ring

/-- The written Mills-ratio argument supplies the strict upper bound on z.
Here z is the log tail-weight ratio multiplied by sigma squared,
and gap is the difference of the two reflected absolute arguments. -/
theorem log_tail_sign {q j v C gap z : K}
    (hq : 0 < q) (hj : 0 < j) (hC : C ≤ q*j)
    (hgap : 0 ≤ gap) (hv : gap ≤ 2*v)
    (mills : z < -(j*v) + C*gap) :
    (1-2*q)*j*v + z < 0 := by
  have h₁ := mul_le_mul_of_nonneg_right hC hgap
  have h₂ := mul_le_mul_of_nonneg_left hv (mul_pos hq hj).le
  linarith only [h₁,h₂,mills]

end Scores
end CorrelatedProxy

#print axioms CorrelatedProxy.type_transport
#print axioms CorrelatedProxy.cut_increasing
#print axioms CorrelatedProxy.cut_passes
#print axioms CorrelatedProxy.cut_center
#print axioms CorrelatedProxy.outside_optimal
#print axioms CorrelatedProxy.pref_lower
#print axioms CorrelatedProxy.pref_mono
#print axioms CorrelatedProxy.pref_bound
#print axioms CorrelatedProxy.one_class_mix
#print axioms CorrelatedProxy.threshold_rounding
#print axioms CorrelatedProxy.pair_compare
#print axioms CorrelatedProxy.cross_compare
#print axioms CorrelatedProxy.two_level_cross
#print axioms CorrelatedProxy.choose_lr
#print axioms CorrelatedProxy.tilt_lr
#print axioms CorrelatedProxy.log_tail_sign
