import NullTree

/-! Structural one-event mixture and a Bellman certificate. A future pilot
already incorporated into a current score is not fed to the decision rule. -/
noncomputable section
namespace Packet
open Finset
open scoped Classical

theorem one_event {I Q : Type} [Fintype I] [Fintype Q]
    (w s : I → ℝ) (b : I → Q → ℝ) (z : Q → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i, w i * (1 + s i * ∑ q, b i q * z q) =
      1 + ∑ q, (∑ i, w i * s i * b i q) * z q := by
  simp only [mul_add,mul_one,sum_add_distrib,hw,mul_sum,sum_mul]
  rw [sum_comm (f := fun i q => w i * (s i * (b i q * z q)))]
  congr 1
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro i _
  ring

theorem remove_hidden_sign (a b t d : ℝ) :
    ((1 + d + t*a) + (1 + d + t*b))/2 = 1 + d + t*((a+b)/2) := by ring

theorem centering {X : Type} [Fintype X] (w x : X → ℝ) (a b c : ℝ)
    (hm : ∑ i, w i*x i = c) (h1 : ∑ i, w i = 1) :
    ∑ i, w i*(a+b*x i) = a+b*c := by
  simp only [mul_add, sum_add_distrib,← sum_mul,h1,one_mul]
  rw [← hm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-! Finite score-program DP. Unroll the publicly known clock and hard
budget, never a receipt tape. Branches below a read are its two outcomes;
skips have one successor. Pilots can be represented by nested exogenous
finite averages or by summing their unnormalised branch values. -/
inductive Program where
  | done
  | shift (gain : ℝ) (next : Program)
  | offer (l r : Program)
  | split (l r : Program)
  | sumPilots (l r : Program)

namespace Program

def val : Program → ℝ
  | .done => 0
  | .shift g c => g + val c
  | .offer l r => max (val l) (val r)
  | .split l r => (val l + val r)/2
  | .sumPilots l r => val l + val r

inductive Can : Program → ℝ → Prop where
  | done : Can .done 0
  | shift {p g u} : Can p u → Can (.shift g p) (g+u)
  | left {p q u} : Can p u → Can (.offer p q) u
  | right {p q u} : Can q u → Can (.offer p q) u
  | split {p q u v} : Can p u → Can q v → Can (.split p q) ((u+v)/2)
  | sumPilots {p q u v} : Can p u → Can q v → Can (.sumPilots p q) (u+v)
  | randomize {p u v t} : Can p u → Can p v → 0 ≤ t → t ≤ 1 →
    Can p (t*u + (1-t)*v)

theorem bound {p : Program} {u : ℝ} (h : Can p u) : u ≤ p.val := by
  induction h with
  | done => exact le_rfl
  | shift _ ih => rw [val]; linarith
  | left _ ih => rw [val]; exact ih.trans (le_max_left _ _)
  | right _ ih => rw [val]; exact ih.trans (le_max_right _ _)
  | split _ _ ih jh => rw [val]; linarith
  | sumPilots _ _ ih jh => rw [val]; linarith
  | @randomize p u v t _ _ ht ht' ih jh =>
    linarith [mul_le_mul_of_nonneg_left ih ht,
      mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr ht')]

theorem reach (p : Program) : Can p p.val := by
  induction p with
  | done => exact Can.done
  | shift g c ih => rw [val]; exact Can.shift ih
  | offer l r hl hr =>
    rw [val]
    rcases le_total l.val r.val with h|h
    · rw [max_eq_right h]; exact Can.right hr
    · rw [max_eq_left h]; exact Can.left hl
  | split _ _ hl hr => rw [val]; exact Can.split hl hr
  | sumPilots _ _ hl hr => rw [val]; exact Can.sumPilots hl hr

def score (a : ℝ) := shift a done

/-! Two observations out of three.  Scores are in units of 1/9216.
If the first sign is not seen the remaining two scores are 16, 16.
Reading it reveals which of 25 or 9 is available in the next slot. -/
def witness (u : ℝ) :=
  offer (shift 16 (score 16))
    (shift ((3+2*u)^2) (split (offer (score 25) (score 9))
                               (offer (score 9) (score 25))))

theorem witness_value (u : ℝ) :
    (witness u).val = max 32 ((3+2*u)^2+25) := by
  norm_num [witness,score,val]

theorem witness_counts :
    (witness (-(1/2))).val = 32 ∧ (witness 0).val = 34 ∧
    (witness (1/2)).val = 41 ∧ ((witness (-(1/2))).val / 2 +
      (witness (1/2)).val / 2 - (witness 0).val)/9216 = 5/18432 := by
  norm_num [witness_value]

end Program
end Packet
