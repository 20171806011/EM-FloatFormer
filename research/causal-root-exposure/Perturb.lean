import Threshold
noncomputable section
namespace Recovery

variable {H A O W : Type}

open scoped Classical

def tax (o : O) (x : ℝ) : Tariff A O :=
  stitch (fun _ => 0) (fun _ z => if z=o then top x else free)

theorem taxed {o z : O} (u : z=o) (x : ℝ) (a : A) :
    child (tax o x) a z=top x := by simp [tax,below,u]

theorem untaxed {o z : O} (u : z ≠ o) (x : ℝ) (a : A) :
    child (tax o x) a z=free := by simp [tax,below,u]

variable [Fintype O] [Fintype A]
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

def cap (h : H) (a : A) := max 0 (amount r l n h free a)

def gate (h : H) (a : A) (o : O) :=
  if 0 < cap r l n h a ∧ 0 < gain h (n a o) free then l.q h a o else 0

theorem free_cap (h : H) :
    gain h (.ask r l n) free=best (cap r l n h) := by
  rw [bellman]
  have f : bid r l n h free=amount r l n h free := by
    funext a; rw [bid,price_free,sub_zero]
  rw [f]
  exact (best_clamp _).symm

theorem cap_tax (h : H) (a : A) (o : O) {x : ℝ} (p : 0 ≤ x)
    (v : x ≤ gain h (n a o) free) :
    amount r l n h (tax o x) a=amount r l n h free a-l.q h a o*x := by
  have e : (∑ z, l.q h a z * (risk (desk (n a z)) h-gain h (n a z) (child (tax o x) a z))) -
      (∑ z, l.q h a z * (risk (desk (n a z)) h-gain h (n a z) free)) = l.q h a o*x := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single o]
    · rw [taxed rfl,shift_gain h _ p,max_eq_right (sub_nonneg.mpr v)]
      ring
    · intro z _ f
      rw [untaxed f,sub_self]
    exact fun g => False.elim (g (Finset.mem_univ _))
  have no (z : O) : child (free : Tariff A O) a z=free := rfl
  unfold amount
  simp only [no]
  linarith

theorem positive_tax (h : H) (a : A) (o : O) {x : ℝ}
    (p : 0 < x) (s : x < cap r l n h a) (v : x ≤ gain h (n a o) free) :
    max 0 (amount r l n h (tax o x) a)=cap r l n h a-l.q h a o*x := by
  rw [cap_tax _ _ _ h a o p.le v]
  have z := clip_pos (p.trans s)
  rw [cap,max_eq_right z.le] at s ⊢
  exact max_eq_right (sub_nonneg.mpr
    ((mul_le_of_le_one_left p.le (prob_le l h a o)).trans s.le))

theorem gate_needed {S : Set H} (e : localWin S (.ask r l n)) {h k : H}
    (u : h ∈ S) (v : k ∈ S) (a : A) (o : O)
    (sub : gain h (n a o) free=gain k (n a o) free) :
    gate r l n h a o=gate r l n k a o := by
  have f : cap r l n h a=cap r l n k a := local_threshold _ _ _ e u v free a
  unfold gate
  rw [← f,← sub]
  split
  next t =>
    obtain ⟨x,p,d⟩ := exists_between (lt_min t.1 t.2)
    obtain ⟨c,b⟩ := lt_min_iff.mp d
    have w := local_threshold _ _ _ e u v (tax o x) a
    rw [positive_tax _ _ _ h a o p c b.le,
      positive_tax _ _ _ k a o p (c.trans_eq f) (b.le.trans_eq sub),f] at w
    exact mul_right_cancel₀ p.ne' (sub_right_inj.mp w)
  rfl

end Recovery

#print axioms Recovery.taxed
#print axioms Recovery.untaxed
#print axioms Recovery.free_cap
#print axioms Recovery.cap_tax
#print axioms Recovery.positive_tax
#print axioms Recovery.gate_needed
