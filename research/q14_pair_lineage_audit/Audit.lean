import OneBit

namespace Q14PairAudit
noncomputable section

def pm (b : Bool) : ℝ := if b then 1 else -1
def replyMeanU (a b : ℝ) (u v j : Bool) : ℝ := a*pm u+pm j*b*pm v
def replyMeanV (a b : ℝ) (u v j : Bool) : ℝ := b*pm u+pm j*a*pm v

theorem raw_reply_means_equal_on_agreement (a b : ℝ) (u v j : Bool)
    (h : pm u=pm j*pm v) :
    replyMeanU a b u v j=replyMeanV a b u v j := by
  cases u <;> cases v <;> cases j <;> norm_num [pm,replyMeanU,replyMeanV] at * <;> linarith

theorem clean_audit_agreement (a b : ℝ) (u v j : Bool) (h : pm u=pm j*pm v) :
    pm u * replyMeanU a b u v j=a+b ∧ pm u * replyMeanV a b u v j=a+b := by
  cases u <;> cases v <;> cases j <;> norm_num [pm,replyMeanU,replyMeanV] at * <;> linarith

theorem clean_audit_disagreement (a b : ℝ) (u v j : Bool) (h : pm u=-(pm j*pm v)) :
    pm u * replyMeanU a b u v j=a-b ∧ pm u * replyMeanV a b u v j=-(a-b) := by
  cases u <;> cases v <;> cases j <;> norm_num [pm,replyMeanU,replyMeanV] at * <;> constructor <;> linarith

theorem majorities_are_exact_likelihood_order {p q : ℝ} (hq : 0<q) (hpq : q<p) (k l : ℕ) :
    q^k*p^l ≤ p^k*q^l ↔ l≤k := by
  have h1 : 1<p/q := (one_lt_div hq).2 hpq
  have qk : q^k ≠ 0 := pow_ne_zero _ hq.ne'
  have ql : q^l ≠ 0 := pow_ne_zero _ hq.ne'
  have f : q^k*p^l=(p/q)^l*(q^k*q^l) := by
    rw [div_pow]
    field_simp
  have g : p^k*q^l=(p/q)^k*(q^k*q^l) := by
    rw [div_pow]
    field_simp
  rw [f,g,mul_le_mul_iff_of_pos_right (mul_pos (pow_pos hq _) (pow_pos hq _))]
  exact pow_le_pow_iff_right₀ h1

theorem no_finite_zero_error_with_full_support (d : ℝ) (h : -1<d ∧ d<1) (k l : ℕ) :
    0 < (high d)^k*(low d)^l ∧ 0 < (low d)^k*(high d)^l := by
  have p : 0<high d := by unfold high; linarith [h.1]
  have q : 0<low d := by unfold low; linarith [h.2]
  exact ⟨mul_pos (pow_pos p _) (pow_pos q _),mul_pos (pow_pos q _) (pow_pos p _)⟩

theorem strict_counterexample_fit (eps : ℝ) (hes : (1:ℝ)/7<eps) :
    ∃ (k : ℝ) (q e f : Table), 0<k ∧
      FitTable (cleanU (4/5) (2/5)) q e ∧ FitTable (cleanV (4/5) (2/5)) q f ∧
      e.mass≤eps ∧ f.mass≤eps ∧ ((4/5-k)/2)^2<((4/5+k)/2)^2 := by
  let k : ℝ := min (2/5) (eps-1/7)
  have kp : 0<k := lt_min (by norm_num) (by linarith)
  have kh : k≤2/5 := min_le_left _ _
  have ke : k≤eps-1/7 := min_le_right _ _
  obtain ⟨_,_,E,hu,hv⟩ := strict_shortcut_common_law (4/5) (2/5) k
    (by norm_num) (by norm_num) ⟨kp.le,kh⟩
  have b : (2/5+k)/(2*(1+2/5))≤eps := by
    norm_num at *
    linarith
  exact ⟨k,_,_,_,kp,hu,hv,E.le.trans b,E.le.trans b,polluted_row_favors_V _ _ (by norm_num) kp⟩

#print axioms raw_reply_means_equal_on_agreement
#print axioms clean_audit_agreement
#print axioms clean_audit_disagreement
#print axioms majorities_are_exact_likelihood_order
#print axioms no_finite_zero_error_with_full_support
#print axioms strict_counterexample_fit
end
end Q14PairAudit
