import Rigidity
noncomputable section
namespace Transcript

variable {Ω : Type} {n r : ℕ} (w : Ω → ℝ) (s : Finset Ω)

theorem on_uniform {a : ℝ} (g : ∀ i ∈ s, w i=a) : mass w s=s.card*a := by
  rw [mass,Finset.sum_congr rfl g,Finset.sum_const,nsmul_eq_mul]

theorem cell_last (e : exactCell w s .done r) (b : s ≠ ∅) : r=0 := by
  obtain ⟨sh,card,a,p,g⟩ := e
  have u := uniform_info w s p (card.resolve_right b) g
  have t := sh .done
  simp only [slack,Nat.cast_zero,zero_mul,panel,sub_zero] at t
  have c : 0 < mass w s := by
    rw [on_uniform w s g,card.resolve_right b]
    positivity
  by_contra h
  have z : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have y := mul_pos (mul_pos z c) (Real.log_pos (by norm_num : (1:ℝ)<2))
  linarith only [y,t,u]

variable (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n)

theorem cut_uniform {a : ℝ} (g : ∀ i ∈ s, w i=a) (q b : Bool) :
    ∀ i ∈ cut s (f q) b, w i=a :=
  fun i hi => g i (Finset.mem_filter.mp hi).1

theorem fair_children (nw : ∀ i, 0 ≤ w i) (e : exactCell w s (.act f k) r)
    (nz : s ≠ ∅) (b : extent w s f=0) :
    ∃ m, r=m+1 ∧ ∀ q x z, exactCell w (cut s (f q) x) (k q x z) m := by
  obtain ⟨sh,card,a,p,g⟩ := e
  have j (q x : Bool) : (cut s (f q) x).card*2=2^r := by
    have y := halves w s (f q) (abs_eq_zero.mp ((hard_node w s f k nw sh q).1.symm.trans b)) x
    rw [on_uniform w _ (cut_uniform w s f g q x),on_uniform w s g,card.resolve_right nz] at y
    have t : ((cut s (f q) x).card:ℝ)*2=↑((2:ℕ)^r) := by
      apply mul_right_cancel₀ p.ne'
      linarith only [y]
    exact_mod_cast t
  cases r with
  | zero => have y := j false false; rw [pow_zero] at y; omega
  | succ m =>
    refine ⟨m,rfl,fun q x z => ⟨(sharp_step w s f k nw sh q).2 x z,Or.inl ?_,a,p,
      cut_uniform w s f g q x⟩⟩
    have t := j q x
    rw [pow_succ] at t
    omega

theorem pure_children (nw : ∀ i, 0 ≤ w i) (e : exactCell w s (.act f k) r)
    (nz : s ≠ ∅) (b : extent w s f=mass w s) (q x z : Bool) :
    exactCell w (cut s (f q) x) (k q x z) r := by
  obtain ⟨sh,card,a,p,g⟩ := e
  refine ⟨(sharp_step w s f k nw sh q).2 x z,?_,a,p,cut_uniform w s f g q x⟩
  have h := (hard_node w s f k nw sh q).1.symm.trans b
  have y := split_mass w s (f q)
  unfold bias at h
  have j : mass w (cut s (f q) x)=mass w s ∨ mass w (cut s (f q) x)=0 := by
    rcases le_total (mass w (cut s (f q) false)) (mass w (cut s (f q) true)) with u|u
    · rw [abs_of_nonneg (sub_nonneg.mpr u)] at h
      cases x
      · right; linarith only [h,y]
      left; linarith only [h,y]
    rw [abs_of_nonpos (sub_nonpos.mpr u)] at h
    cases x
    · left; linarith only [h,y]
    right; linarith only [h,y]
  rw [on_uniform w _ (cut_uniform w s f g q x),on_uniform w s g,card.resolve_right nz] at j
  rcases j with d|d
  · left; exact_mod_cast (mul_right_cancel₀ p.ne' d)
  right
  apply Finset.card_eq_zero.mp
  exact_mod_cast (mul_eq_zero.mp d).resolve_right p.ne'

theorem risk_empty (P : Plan Ω n) (d : ℕ → Door) (g : ℝ → ℝ → ℝ)
    (e : g 0 0=0) : risk w g d ∅ P=0 := by
  induction P with
  | done => rfl
  | @act t f k ih =>
    rw [risk]
    have z (q x : Bool) : cut (∅ : Finset Ω) (f q) x=∅ := by simp [cut]
    cases schedule d t <;> simp [pick,bias,z,mass,e,mix,ih]

theorem adverse_empty (P : Plan Ω n) (d : ℕ → Door) (h : World) :
    risk w (adverse h) d ∅ P=0 := risk_empty w P d _ (by simp [adverse])

theorem wide_empty (P : Plan Ω n) (d : ℕ → Door) :
    risk w wide d ∅ P=0 := risk_empty w P d _ (by simp [wide])

end Transcript
end

#print axioms Transcript.on_uniform
#print axioms Transcript.cell_last
#print axioms Transcript.cut_uniform
#print axioms Transcript.fair_children
#print axioms Transcript.pure_children
#print axioms Transcript.risk_empty
#print axioms Transcript.adverse_empty
#print axioms Transcript.wide_empty
