import ShortCuts
noncomputable section
namespace Reference

variable {K : ℕ} {w d t : ℝ} {x y z : XY}

theorem close_add (a : Close x y d) (b : Close y z t) : Close x z (d+t) :=
  ⟨(abs_sub_le _ _ _).trans (add_le_add a.1 b.1),
   (abs_sub_le _ _ _).trans (add_le_add a.2 b.2)⟩

theorem close_step (o : Letter) (a : Close x y d) : Close (step o x) (step o y) (d/2) := by
  obtain ⟨b,c⟩ := abs_le.mp a.1
  obtain ⟨e,f⟩ := abs_le.mp a.2
  simp only [Close,step,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem close_suffix (v : Word) (a : Close x y d) : Close (drive x v) (drive y v) (d/scale v) := by
  induction v with
  | nil => simpa [drive,scale] using a
  | cons o v ih =>
    have h := close_step o ih
    rw [show d/scale v/2=d/scale (o::v) by simp [scale,pow_succ,div_div]] at h
    exact h

def approx (w : ℝ) (K : ℕ) := current w (view w K)

theorem error_now (w : ℝ) (k : 0 < K) (a : Word) :
    Close (state (approx w K a)) (state a) (2/K) := by
  have p : (0:ℝ) < K := by exact_mod_cast k
  induction a with
  | nil =>
    have m := grid_close k (current_initial w (view w K))
    have t : 1/(K:ℝ) ≤ 2/K := by field_simp; norm_num
    exact ⟨m.1.trans t,m.2.trans t⟩
  | cons o a ih =>
    have m := grid_close k (current_step w (view w K) a o)
    have v := close_step o ih
    have h := close_add m v
    rw [show 1/(K:ℝ)+2/K/2=2/K by ring] at h
    exact h

theorem decision_bound (h : Cal w) (e : Close x y d) (r j : Bool) (p : 0 ≤ d) :
    atomGap w x (answer w y) r j ≤ d := by
  have v : |readAt w x r-readAt w y r| ≤ d := projected h e r false
  obtain ⟨a,b⟩ := abs_le.mp v
  unfold atomGap
  split
  · exact p
  next q =>
    by_cases k : threshold j ≤ readAt w x r
    · have t : readAt w y r < threshold j := by
        by_contra! z
        exact q (by simp only [answer,act,decide_eq_true k,decide_eq_true z])
      rw [abs_of_nonneg (sub_nonneg.mpr k)]
      linarith
    have t : threshold j ≤ readAt w y r := by
      by_contra z
      exact q (by simp only [answer,act,decide_eq_false k,decide_eq_false z])
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge k))]
    linarith

theorem long_suffix (h : Cal w) (k : 0 < K) (a v : Word) (m : K < scale v) (r j : Bool) :
    atomGap w (state (v++a)) (answer w (state (v++approx w K a))) r j ≤ 2/(K:ℝ)^2 := by
  have p : (0:ℝ) < K := by exact_mod_cast k
  have f : (K:ℝ) < scale v := by exact_mod_cast m
  have positive := p.trans f
  have u := error_now w k a
  have b : Close (state a) (state (approx w K a)) (2/K) :=
    ⟨by rw [abs_sub_comm]; exact u.1,by rw [abs_sub_comm]; exact u.2⟩
  have g := close_suffix v b
  have l : 2/(K:ℝ)/scale v ≤ 2/(K:ℝ)^2 := by field_simp; linarith
  simp only [state,drive_cons]
  exact (decision_bound h g r j (by positivity)).trans l

theorem error_every_suffix (h : Cal w) (k : 0 < K) (a v : Word) (r j : Bool) :
    atomGap w (state (v++a)) (answer w (state (v++approx w K a))) r j ≤ 2/(K:ℝ)^2 := by
  induction a generalizing v with
  | nil =>
    rcases le_or_gt (scale v) K with e|e
    · have t := short_same h (current_initial w (view w K)) v e
      have d : answer w (state (v++approx w K []))=answer w (state (v++[])) := by
        simp only [state,drive_cons]; exact t
      rw [d,atomGap,ite_eq_left rfl]
      positivity
    exact long_suffix h k [] v e r j
  | cons o a ih =>
    rcases le_or_gt (scale v) K with e|e
    · have t := short_same h (current_step w (view w K) a o) v e
      have d : answer w (state (v++approx w K (o::a)))=answer w (state (v++(o::approx w K a))) := by
        simp only [state,drive_cons]; exact t
      rw [d]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (v++[o])
    exact long_suffix h k (o::a) v e r j

theorem approx_upper (h : Cal w) (k : 0 < K) :
    Works (compile w (view w K)) w (1/(K:ℝ)^2) := by
  intro a
  rw [table_compiled]
  apply capped
  intro r j
  rw [show 2*(1/(K:ℝ)^2)=2/(K:ℝ)^2 by ring]
  exact error_every_suffix h k a [] r j

end Reference

#print axioms Reference.close_add
#print axioms Reference.close_step
#print axioms Reference.close_suffix
#print axioms Reference.error_now
#print axioms Reference.decision_bound
#print axioms Reference.long_suffix
#print axioms Reference.error_every_suffix
#print axioms Reference.approx_upper
