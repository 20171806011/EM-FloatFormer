import CoinOdds

noncomputable section
namespace Needle

variable {S : Type}

/-- Eliminate conditional denominators in a finite risk calculation. -/
theorem loss_eq (D : Device S) (x : Word) :
    loss D mix truth x = |mix x * out D x - mix (x ++ [true])| := by
  rw [loss,bayes,← mul_sub,abs_mul,abs_of_pos (mix_balance.2.1 _)]

theorem endpoint_quarter (D : Device S) (x : Word) (u : out D x = 1/4) :
    loss D mix truth x = iid true x / 4 := by
  have p : 1/4 < truth x := (curve_range _).1
  rw [loss,u,abs_of_neg (sub_neg.mpr p),neg_sub,truth,curve,add_sub_cancel_left,
      ← mul_div_assoc,posterior_identity]
  ring

theorem endpoint_high (D : Device S) (x : Word) (u : out D x = 3/4) :
    loss D mix truth x = iid false x / 4 := by
  have p : truth x < 3/4 := (curve_range _).2
  rw [loss,u,abs_of_pos (sub_pos.mpr p),mul_sub,← bayes]
  norm_num [mix,iid_cat,iid,pbit]
  ring

/-- Freezing an endpoint report preserves the true expected absolute error. -/
theorem frozen_risk {D : Device S} {k : ℕ}
    (a : ∀ x : Word, k ≤ x.length → out D x = 1/4 ∨ out D x = 3/4)
    (b : ∀ (x : Word) (i : Bool), k ≤ x.length → out D (x ++ [i]) = out D x)
    {n : ℕ} (h : k ≤ n) : risk D mix truth n = risk D mix truth k := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [← ih,risk,level_add,risk]
    apply nodes_congr
    intro y l
    have v : k ≤ y.length := by simp at l;omega
    rcases a y v with p|p
    · rw [endpoint_quarter D _ ((b y false v).trans p),
        endpoint_quarter D _ ((b y true v).trans p),endpoint_quarter D y p]
      linarith only [(iid_balance true).2.2 y]
    rw [endpoint_high D _ ((b y false v).trans p),
        endpoint_high D _ ((b y true v).trans p),endpoint_high D y p]
    linarith only [(iid_balance false).2.2 y]

end Needle

#print axioms Needle.loss_eq
#print axioms Needle.endpoint_quarter
#print axioms Needle.endpoint_high
#print axioms Needle.frozen_risk
