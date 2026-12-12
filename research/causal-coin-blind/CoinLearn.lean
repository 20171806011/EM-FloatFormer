import CoinStart
import CoinMean

noncomputable section
namespace Needle

def tailFee (j : ℕ) := (1/2:ℝ)^sizeAt j
def survive (j : ℕ) := (2/3:ℝ)^sizeAt j

theorem after_pairs (j : ℕ) : Ready lesson (startAt j) := by
  induction j with
  | zero => exact start_ready
  | succ j ih => exact (buy_pairs (at_pairs j) (by unfold sizeAt;omega) ih).1

theorem stage_fee (j n : ℕ) :
    extra lesson (startAt j) (duration j+n) ≤
      tailFee j / 2 + extra lesson (startAt (j+1)) n := by
  have q := (buy_pairs (at_pairs j) (by unfold sizeAt;omega) (after_pairs j)).2.2 n
  rw [waiting_price] at q
  exact q

theorem tail_next (j : ℕ) : tailFee (j+1) = tailFee j / 2 := by
  rw [tailFee,tailFee,show sizeAt (j+1) = sizeAt j + 1 by unfold sizeAt;omega,pow_succ]
  ring

/-- A bound uniform over all finite stopping horizons. -/
theorem total_fee (j n : ℕ) : extra lesson (startAt j) n ≤ tailFee j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    have p := duration_pos j
    rcases le_or_gt n (duration j) with h|h
    · have a := stage_fee j 0
      rw [Nat.add_zero,extra_zero] at a
      have b : 0 ≤ tailFee j := by unfold tailFee; positivity
      exact (extra_mono lesson (startAt j) h).trans (by linarith)
    have a := stage_fee j (n-duration j)
    rw [Nat.add_sub_of_le h.le] at a
    have b := ih (n-duration j) (by omega) (j+1)
    rw [tail_next] at b
    linarith only [a,b]

theorem uniform_stopping (f : Word → Bool) (t n : ℕ) :
    stopRisk lesson f t n ≤ 123/2048 := by
  have q := delay_le lesson f (Nat.zero_le t) n
  rw [← past_sum,nodes,Nat.sub_zero] at q
  have z := (ceiling_mono lesson [] (show t+n ≤ 5+(t+n) by omega)).trans
    (add_cap lesson [] 5 (t+n))
  have a : nodes 5 (premium lesson (t+n)) [] ≤ tailFee 0 := total_fee 0 (t+n)
  have b : tailFee 0 = 1/256 := by norm_num [tailFee,sizeAt]
  linarith only [q,a,z,b,good_start]

theorem learner_cap (t : ℕ) : risk lesson mix truth t ≤ 123/2048 :=
  uniform_stopping (fun _ => true) t 0

theorem next_loss (j : ℕ) :
    risk lesson mix truth (startAt (j+1)) ≤ survive j * (1/16) + tailFee j / 2 := by
  have k := (buy_pairs (at_pairs j) (by unfold sizeAt;omega) (after_pairs j)).2.1
  rw [waiting_price] at k
  apply k.trans
  apply add_le_add _ le_rfl
  have p : 0 ≤ 1-(3/4:ℝ)^sizeAt j :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have u := (learner_cap (startAt j)).trans (show (123:ℝ)/2048 ≤ 1/16 by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left u (pow_nonneg p _))
    (mul_le_mul_of_nonneg_right (pass_price _) (by norm_num))

theorem late_stopping (j : ℕ) (f : Word → Bool) {t : ℕ}
    (l : startAt (j+1) ≤ t) (n : ℕ) :
    stopRisk lesson f t n ≤ (17/16)*survive j := by
  have a := total_fee (j+1) (t-startAt (j+1)+n)
  rw [tail_next] at a
  have z : tailFee j ≤ survive j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith only [a,z,next_loss j,delay_le lesson f l n]

/-- One three-state writer serves all deadlines. Its true expected absolute
error vanishes, even uniformly over bounded stopping tests begun late. -/
theorem learns :
    Fintype.card Tag = 3 ∧ (∀ t, risk lesson mix truth t ≤ 1/16) ∧
    ∀ η : ℝ, 0 < η → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n (f : Word → Bool), stopRisk lesson f t n < η := by
  refine ⟨tag_size,fun t => (learner_cap t).trans (by norm_num),?_⟩
  intro η v
  obtain ⟨j,h⟩ := exists_pow_lt_of_lt_one (show 0 < η*16/17 by positivity)
    (show (2/3:ℝ) < 1 by norm_num)
  have y : survive j ≤ (2/3:ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold sizeAt;omega)
  exact ⟨startAt (j+1),fun _ l n f => (late_stopping j f l n).trans_lt (by linarith only [h,y])⟩

def RobustRoom (w : ℕ) :=
  ∃ (S : Type) (_ : Fintype S) (D : Device S), Fintype.card S ≤ w ∧
    (∀ t n (f : Word → Bool), stopRisk D f t n ≤ 1/16) ∧
    ∀ η : ℝ, 0 < η → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n (f : Word → Bool), stopRisk D f t n < η

theorem stopping_width (w : ℕ) : RobustRoom w ↔ 3 ≤ w := by
  constructor
  · rintro ⟨S,s,D,e,p,_⟩
    by_contra! v
    have h := p 3 0 (fun _ => true)
    rw [stop_now] at h
    linarith only [third_lower (by omega) D,h]
  intro h
  exact ⟨Tag,inferInstance,lesson,tag_size.trans_le h,
    fun t n f => (uniform_stopping f t n).trans (by norm_num),learns.2.2⟩

end Needle

#print axioms Needle.after_pairs
#print axioms Needle.stage_fee
#print axioms Needle.tail_next
#print axioms Needle.total_fee
#print axioms Needle.uniform_stopping
#print axioms Needle.learner_cap
#print axioms Needle.next_loss
#print axioms Needle.late_stopping
#print axioms Needle.learns
#print axioms Needle.stopping_width
