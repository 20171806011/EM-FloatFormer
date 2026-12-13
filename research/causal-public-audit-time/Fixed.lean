import Launch
noncomputable section
namespace Transcript

theorem mix_sum (t : ℕ) (f : ℕ → Bool → Bool → ℝ) :
    mix (fun a z => ∑ j ∈ Finset.range t, f j a z)=
      ∑ j ∈ Finset.range t, mix (f j) := by
  simp only [mix,div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul]

theorem earlier {t j : ℕ} (a : j<t) : schedule (exactAt j) t=.skip := by
  cases t
  · omega
  simp [schedule,exactAt,ne_of_gt a]

theorem today (t : ℕ) : schedule (exactAt t) t=.must := by
  cases t <;> simp [schedule,exactAt]

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

-- Present a counterfactual pair at each visited node, then continue with
-- the same reference query, regardless of which question would be audited.
def panel (w : Ω → ℝ) (g : ℝ → ℝ → ℝ) :
    {n : ℕ} → Finset Ω → Plan Ω n → Ask n → ℝ
  | 0,_,.done,.done => 0
  | _+1,S,.act f k,.play q d =>
    g (bias w S (f false)) (bias w S (f true))+
      mix fun a z => panel w g (cut S (f q) a) (k q a z) (d a z)

def follow : {n : ℕ} → Plan Ω n → Ask n → Plan Ω n
  | 0,.done,.done => .done
  | _+1,.act f k,.play q d =>
    .act (fun _ => f q) (fun _ a z => follow (k q a z) (d a z))

def greedy (w : Ω → ℝ) (h : World) : {n : ℕ} → Finset Ω → Plan Ω n → Ask n
  | 0,_,.done => .done
  | _+1,S,.act f k =>
    let q := decide (-dir (h false)*bias w S (f false) ≤ -dir (h true)*bias w S (f true))
    .play q (fun a z => greedy w h (cut S (f q) a) (k q a z))

variable (P : Plan Ω n)

theorem panel_budget (g : ℝ → ℝ → ℝ) (A : Ask n) :
    panel w g s P A ≤ ∑ j ∈ Finset.range n, risk w g (exactAt j) s P := by
  induction P generalizing s with
  | done => cases A; simp [panel]
  | @act t f k ih =>
    cases A with
    | play q d =>
      rw [panel,Finset.sum_range_succ,add_comm]
      apply add_le_add
      · have v := mix_le (fun a z => ih q a z (cut s (f q) a) (d a z))
        apply v.trans
        rw [mix_sum]
        apply Finset.sum_le_sum
        intro j hj
        conv_rhs => rw [risk,earlier (Finset.mem_range.mp hj)]
        cases q
        · exact le_max_left _ _
        exact le_max_right _ _
      rw [risk,today,pick]

theorem panel_four (A : Ask n) :
    four (fun h => panel w (adverse h) s P A) = 2 * panel w wide s P A := by
  induction P generalizing s with
  | done => cases A; simp [panel,four]
  | act f k ih =>
    cases A with
    | play q d =>
      have a (x z : Bool) := ih q x z (cut s (f q) x) (d x z)
      have t := four_adverse (bias w s (f false)) (bias w s (f true))
      simp only [panel,four,mix] at a t ⊢
      linarith only [a true true,a true false,a false true,a false false,t]

theorem panel_var (A : Ask n) :
    variation w s (follow P A) ≤ panel w wide s P A := by
  induction P generalizing s with
  | done => cases A; simp [variation,follow,panel]
  | act f k ih =>
    cases A with
    | play q d =>
      rw [follow,variation,panel]
      apply add_le_add _ (mix_le fun a z => ih q a z _ (d a z))
      cases q
      · exact le_max_left _ _
      exact le_max_right _ _

theorem panel_entropy (nw : ∀ i, 0 ≤ w i) (A : Ask n) {r : ℝ}
    (b : sourceInfo w s ≤ r*mass w s*Real.log 2) :
    (n-r)*mass w s ≤ panel w wide s P A := by
  apply le_trans _ (panel_var w s P A)
  apply le_of_mul_le_mul_right _ (show 0 < Real.log 2 from Real.log_pos (by norm_num))
  linarith only [b,reveal_floor w s nw (follow P A),reveal_ceiling w s nw (follow P A)]

theorem panel_edge (h : World) (A : Ask n) :
    -edge w h s P A ≤ panel w (adverse h) s P A := by
  induction P generalizing s with
  | done => cases A; simp [edge,panel]
  | act f k ih =>
    cases A with
    | play q d =>
      have t : -dir (h q)*bias w s (f q) ≤ adverse h (bias w s (f false)) (bias w s (f true)) := by
        cases q
        · exact le_max_left _ _
        exact le_max_right _ _
      have a (x z : Bool) := ih q x z (cut s (f q) x) (d x z)
      simp only [edge,panel,Fintype.sum_bool,mix]
      linarith only [t,a true true,a true false,a false true,a false false]

theorem greedy_now (h : World) (x y : ℝ) :
    let q := decide (-dir (h false)*x ≤ -dir (h true)*y);
    -dir (h q)*(if q then y else x)=adverse h x y := by
  by_cases g : -dir (h false)*x ≤ -dir (h true)*y
  · simp only [adverse,decide_eq_true g,max_eq_right g,ite_true]
  simp only [adverse,decide_eq_false g,max_eq_left (le_of_not_ge g),Bool.false_eq_true,ite_false]

theorem greedy_eq (h : World) :
    -edge w h s P (greedy w h s P) = panel w (adverse h) s P (greedy w h s P) := by
  induction P generalizing s with
  | done => simp [edge,panel,greedy]
  | act f k ih =>
    let q := decide (-dir (h false)*bias w s (f false) ≤ -dir (h true)*bias w s (f true))
    have b : (if q then bias w s (f true) else bias w s (f false))=bias w s (f q) := by
      cases q <;> rfl
    have t : -dir (h q)*bias w s (f q)=adverse h (bias w s (f false)) (bias w s (f true)) := by
      rw [← b]; exact greedy_now h _ _
    have a (x z : Bool) := ih q x z (cut s (f q) x)
    rw [greedy]
    simp only [edge,panel,Fintype.sum_bool,mix]
    unfold q at t a
    linarith only [t,a true true,a true false,a false true,a false false]

end Transcript
end

#print axioms Transcript.mix_sum
#print axioms Transcript.earlier
#print axioms Transcript.today
#print axioms Transcript.panel_budget
#print axioms Transcript.panel_four
#print axioms Transcript.panel_var
#print axioms Transcript.panel_entropy
#print axioms Transcript.panel_edge
#print axioms Transcript.greedy_now
#print axioms Transcript.greedy_eq
