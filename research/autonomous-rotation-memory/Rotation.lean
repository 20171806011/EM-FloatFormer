import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

namespace AutonomousRotation
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def step {S : Type*} (f : S → S) (m : S) : ℕ → S
  | 0 => m
  | n + 1 => f (step f m n)

theorem laterSame {S : Type*} (f : S → S) (m : S) {a b : ℕ}
    (same : step f m a = step f m b) (n : ℕ) :
    step f m (a+n) = step f m (b+n) := by
  induction n with
  | zero => simpa using same
  | succ n ih =>
    change f (step f m (a+n)) = f (step f m (b+n))
    rw [ih]

theorem cycleMultiples {S : Type*} (f : S → S) (m : S) {a p : ℕ}
    (same : step f m a = step f m (a+p)) (j : ℕ) :
    step f m a = step f m (a+j*p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul]
    exact ih.trans (by simpa only [Nat.add_assoc, Nat.add_comm (j*p) p] using laterSame f m same (j*p))

theorem outsideArc {ε x : R} (h₁ : 2*ε < x) (h₂ : x < 1-2*ε) :
    ∀ k : ℤ, 2*ε < |x-k| := by
  intro k
  by_cases hk : k ≤ 0
  · have hkr : (k:R) ≤ 0 := by exact_mod_cast hk
    exact lt_of_lt_of_le (by linarith : 2*ε < x-k) (le_abs_self _)
  · have hk' : 1 ≤ k := by omega
    have hkr : (1:R) ≤ (k:R) := by exact_mod_cast hk'
    exact lt_of_lt_of_le (by linarith : 2*ε < -(x-k)) (neg_le_abs _)

theorem dangerousMultiple [FloorSemiring R] {ε δ : R} (he : 0 < ε) (he' : ε < 1/6)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ j : ℕ, (j:R) ≤ 2*ε/δ+1 ∧ ∀ k : ℤ, 2*ε < |(j:R)*δ-k| := by
  by_cases hbig : 2*ε < δ
  · refine ⟨1, ?_, ?_⟩
    · simp only [Nat.cast_one]; linarith [div_nonneg (by positivity : 0 ≤ 2*ε) hd.le]
    · simpa using outsideArc hbig (by linarith : δ < 1-2*ε)
  · let j := ⌊2*ε/δ⌋₊ + 1
    have nonneg : 0 ≤ 2*ε/δ := div_nonneg (by positivity) hd.le
    have hj : (j:R) ≤ 2*ε/δ + 1 := by
      dsimp [j]; push_cast; linarith [Nat.floor_le nonneg]
    have hj' : 2*ε/δ < (j:R) := by
      dsimp [j]; push_cast; exact Nat.lt_floor_add_one _
    have lb : 2*ε < (j:R)*δ := (div_lt_iff₀ hd).mp hj'
    have ub : (j:R)*δ ≤ 2*ε+δ :=
      (le_div_iff₀ hd).mp (calc
        (j:R) ≤ 2*ε/δ+1 := hj
        _ = (2*ε+δ)/δ := by field_simp)
    exact ⟨j,hj,outsideArc lb (by linarith)⟩

theorem quadraticGap {α : R} {p q : ℤ}
    (ha : 0 < α) (ha' : α < 1) (root : α^2+α=1)
    (hp : 0 < p) (hq : 0 ≤ q) (hq' : q ≤ p)
    (hne : q*q+q*p-p*p ≠ 0) :
    1 ≤ 3*(p:R)*|(p:R)*α-(q:R)| := by
  have hpr : (0:R) < (p:R) := by exact_mod_cast hp
  have hqr : (0:R) ≤ (q:R) := by exact_mod_cast hq
  have hqr' : (q:R) ≤ (p:R) := by exact_mod_cast hq'
  have h₁ : (1:ℤ) ≤ |q*q+q*p-p*p| := by
    rcases lt_or_gt_of_ne hne with hn | hn
    · rw [abs_of_neg hn]; omega
    · rw [abs_of_pos hn]; omega
  have h₂ : (1:R) ≤ |(q:R)*(q:R)+(q:R)*(p:R)-(p:R)*(p:R)| := by exact_mod_cast h₁
  have hfactor :
      (q:R)*(q:R)+(q:R)*(p:R)-(p:R)*(p:R) =
       ((q:R)-(p:R)*α)*((q:R)+(p:R)*α+(p:R)) := by
    nlinarith [congrArg (fun z : R => (p:R)^2*z) root]
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q:R)+(p:R)*α+(p:R)),
      abs_sub_comm] at h₂
  apply h₂.trans
  calc
    |(p:R)*α-(q:R)| * ((q:R)+(p:R)*α+(p:R))
        ≤ |(p:R)*α-(q:R)| * (3*(p:R)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ = _ := by ring

theorem horizonFromCycle {ε δ p T K : R}
    (he : 0 < ε) (hd : 0 < δ) (hp : 0 < p)
    (hgap : 1 ≤ 3*p*δ) (hpK : p ≤ K)
    (bound : T ≤ K+(2*ε/δ)*p) :
    T ≤ K+6*ε*K^2 := by
  have h₁ : 2*ε/δ ≤ 6*ε*p := (div_le_iff₀ hd).mpr (by nlinarith)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
  nlinarith [sq_nonneg (K-p), mul_nonneg (sub_nonneg.mpr hpK) (by linarith : 0 ≤ K+p)]

end AutonomousRotation

#print axioms AutonomousRotation.laterSame
#print axioms AutonomousRotation.cycleMultiples
#print axioms AutonomousRotation.outsideArc
#print axioms AutonomousRotation.dangerousMultiple
#print axioms AutonomousRotation.quadraticGap
#print axioms AutonomousRotation.horizonFromCycle
