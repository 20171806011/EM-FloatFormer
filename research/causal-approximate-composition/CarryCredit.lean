import CarryRound

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {t t' : Plan J} {n : ℕ}

/-- Probability mass classified correctly with weights u and v. -/
def credit (t : Plan J) (u v : ℝ) := limit t u v + v

def depth : Plan J → ℕ
  | .stop => 0
  | .take _ t => depth t + 1
  | .fork l r => max (depth l) (depth r)

theorem terminal_credit (u v : ℝ) : credit (.stop : Plan J) u v = max u v := by
  rw [credit,limit,endRisk,pp,← max_add_add_right,sub_add_cancel,zero_add]

theorem node_credit (A : Pair J) (u v : ℝ) :
    credit (.take A t) u v = ∑ i, credit t (u*A.left.p i) (v*A.right.p i) := by
  simp only [credit,limit,step,sum_add_distrib,← mul_sum,A.right.total,mul_one]

theorem branch_credit (l r : Plan J) (u v : ℝ) :
    credit (.fork l r) u v = max (credit l u v) (credit r u v) := by
  simp only [credit,limit,pointmax,max_add_add_right]

theorem credit_scale (t : Plan J) {c : ℝ} (h : 0 ≤ c) (u v : ℝ) :
    credit t (c*u) (c*v) = c*credit t u v := by
  rw [credit,credit,(plan_shape t).scale c u v h,mul_add]

theorem credit_mono (t : Plan J) {u v w z : ℝ} (a : u ≤ w) (b : v ≤ z) :
    credit t u v ≤ credit t w z := by
  induction t generalizing u v w z with
  | stop => rw [terminal_credit,terminal_credit]; exact max_le_max a b
  | take A t ih =>
    rw [node_credit,node_credit]
    exact sum_le_sum fun i _ => ih (mul_le_mul_of_nonneg_right a (A.left.nn i))
      (mul_le_mul_of_nonneg_right b (A.right.nn i))
  | fork l r i j =>
    rw [branch_credit,branch_credit]
    exact max_le_max (i a b) (j a b)

theorem credit_range (t : Plan J) {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) :
    0 ≤ credit t u v ∧ credit t u v ≤ u+v := by
  induction t generalizing u v with
  | stop =>
    rw [terminal_credit]
    exact ⟨a.trans (le_max_left _ _),max_le (by linarith) (by linarith)⟩
  | take A t ih =>
    rw [node_credit]
    have g (i) := ih (mul_nonneg a (A.left.nn i)) (mul_nonneg b (A.right.nn i))
    refine ⟨sum_nonneg fun i _ => (g i).1, (sum_le_sum fun i _ => (g i).2).trans ?_⟩
    simp only [sum_add_distrib,← mul_sum,A.left.total,A.right.total,mul_one,le_refl]
  | fork l r i j =>
    rw [branch_credit]
    exact ⟨(i a b).1.trans (le_max_left _ _),max_le (i a b).2 (j a b).2⟩

inductive Rounded (n : ℕ) : Plan J → Plan J → Prop where
  | stop : Rounded n .stop .stop
  | step {A B t t'} : Reduced A B n → Rounded n t t' → Rounded n (.take A t) (.take B t')
  | fork {l r l' r'} : Rounded n l l' → Rounded n r r' → Rounded n (.fork l r) (.fork l' r')

theorem round_exists (h : 0 < n) (r : Ready t) : ∃ t', Rounded n t t' := by
  induction t with
  | stop => exact ⟨.stop,.stop⟩
  | take A t ih =>
    obtain ⟨B,q⟩ := reduce_row r.1 h
    obtain ⟨t',f⟩ := ih r.2
    exact ⟨.take B t',.step q f⟩
  | fork l u i j =>
    obtain ⟨l',a⟩ := i r.1
    obtain ⟨u',b⟩ := j r.2
    exact ⟨.fork l' u',.fork a b⟩

theorem round_prepared (g : Rounded n t t') : Ready t' ∧ cells (slots J n) t' := by
  induction g with
  | stop => exact ⟨trivial,trivial⟩
  | step q _ ih => exact ⟨⟨q.good.1,ih.1⟩,⟨q.cells,ih.2⟩⟩
  | fork _ _ i j => exact ⟨⟨i.1,j.1⟩,⟨i.2,j.2⟩⟩

theorem inside {I : Type} [Fintype I] (g : Rounded n t t')
    {w : Play I} (a : Valid Certified t' w) : Valid Certified t w := by
  induction g generalizing w with
  | stop => exact a
  | step q _ ih =>
    cases w with
    | stop => exact False.elim a
    | see A k =>
      exact ⟨⟨a.1.1,fun x h => (a.1.2 x h).trans (q.good.2 x h)⟩,fun i => ih (a.2 i)⟩
  | fork _ _ i j =>
    rcases a with a|a
    · exact Or.inl (i a)
    · exact Or.inr (j a)

theorem round_credit (h : 0 < n) (g : Rounded n t t')
    {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) :
    (keep J n)^(depth t) * credit t u v ≤ credit t' u v := by
  have c := (keep_pos J h).le
  have e := keep_le J h
  induction g generalizing u v with
  | stop => simp only [depth,pow_zero,one_mul,le_refl]
  | @step A B t t' q _ ih =>
    rw [depth,pow_succ,node_credit,node_credit,mul_sum]
    apply sum_le_sum
    intro i _
    have z : keep J n * (u * A.left.p i) ≤ u * B.left.p i := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (q.first.1 i) a
    have w : keep J n * (v * A.right.p i) ≤ v * B.right.p i := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (q.second.1 i) b
    rw [mul_assoc,← credit_scale t c]
    exact (mul_le_mul_of_nonneg_left (credit_mono t z w) (pow_nonneg c _)).trans
      (ih (mul_nonneg a (B.left.nn i)) (mul_nonneg b (B.right.nn i)))
  | @fork l r l' r' _ _ i j =>
    rw [depth,branch_credit,branch_credit]
    rcases le_total (credit l u v) (credit r u v) with k|k
    · rw [max_eq_right k]
      exact le_max_of_le_right ((mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one c e (le_max_right (depth l) (depth r)))
        (credit_range _ a b).1).trans (j a b))
    · rw [max_eq_left k]
      exact le_max_of_le_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one c e (le_max_left (depth l) (depth r)))
        (credit_range _ a b).1).trans (i a b))

theorem rounded_loss (h : 0 < n) (g : Rounded n t t')
    {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) :
    limit t u v - limit t' u v ≤ (u+v)*(1-(keep J n)^(depth t)) := by
  have k := round_credit h g a b
  have m : keep J n ^ depth t ≤ 1 := pow_le_one₀ (keep_pos J h).le (keep_le J h)
  have q := mul_le_mul_of_nonneg_right (credit_range t a b).2 (sub_nonneg.mpr m)
  unfold credit at k q
  linarith

end Carry

#print axioms Carry.terminal_credit
#print axioms Carry.node_credit
#print axioms Carry.branch_credit
#print axioms Carry.credit_scale
#print axioms Carry.credit_mono
#print axioms Carry.credit_range
#print axioms Carry.round_exists
#print axioms Carry.round_prepared
#print axioms Carry.inside
#print axioms Carry.round_credit
#print axioms Carry.rounded_loss
