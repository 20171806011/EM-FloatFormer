import Frontier
noncomputable section
namespace Transcript
open Real

theorem tangent_strict {a b : ℝ} (p : 0<a) (q : 0<b) (d : a ≠ b) :
    b*(log a-log b) < a-b := by
  have t := log_lt_sub_one_of_pos (div_pos p q)
    (show a/b ≠ 1 by intro e; exact d ((div_eq_one_iff_eq q.ne').mp e))
  rw [log_div p.ne' q.ne'] at t
  have v : b*(a/b)=a := by field_simp
  linarith only [mul_lt_mul_of_pos_left t q,v]

theorem chord_strict (a b : ℝ) (p : 0<b) (g : b<a) :
    2*b*log 2 < localInfo a b := by
  have q := p.trans g
  have m : 0 < a+b := by positivity
  have x := log_tangent a (a+b) q m
  have y := log_tangent (2*a) (a+b) (by positivity) m
  rw [log_mul (by norm_num) q.ne'] at y
  have t : b*log 2 ≤ a*(log (a+b)-log a) := by
    apply le_of_mul_le_mul_left _ m
    linarith only [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr g.le),
      mul_le_mul_of_nonneg_left y p.le]
  have u := log_lt_log (show 0 < 2*b by positivity) (show 2*b < a+b by linarith)
  rw [log_mul (by norm_num) p.ne'] at u
  unfold localInfo xlogx
  linarith only [t,mul_lt_mul_of_pos_left u p]

theorem exact_chord {a b x : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (e : |a-b| ≤ x)
    (s : localInfo a b ≤ (a+b-x)*log 2) :
    x=|a-b| ∧ (a=b ∨ a=0 ∨ b=0) := by
  have g := binary_gap _ _ p q
  have u : x=|a-b| := by
    apply le_antisymm _ e
    apply le_of_mul_le_mul_right _ (show 0 < log 2 from log_pos (by norm_num))
    linarith
  refine ⟨u,?_⟩
  rw [u] at s
  by_contra! d
  rcases lt_or_gt_of_ne d.1 with h|h
  · have l := chord_strict b a (lt_of_le_of_ne p (Ne.symm d.2.1)) h
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at s
    unfold localInfo at s l
    rw [add_comm b a] at l
    linarith
  have l := chord_strict a b (lt_of_le_of_ne q (Ne.symm d.2.2)) h
  rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at s
  linarith

variable {Ω : Type} (w : Ω → ℝ) (s : Finset Ω)

theorem tangent_ceiling (nw : ∀ i, 0 < w i) (a : ℝ) (p : 0 < a) :
    mass w s * log a - mass (fun i => xlogx (w i)) s ≤ s.card*a-mass w s := by
  have t := Finset.sum_le_sum (s:=s) (fun i _ => log_tangent a (w i) p (nw i))
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at t
  exact t

theorem tangent_eq (nw : ∀ i, 0 < w i) (a : ℝ) (p : 0 < a)
    (e : s.card*a-mass w s ≤ mass w s*log a-mass (fun i => xlogx (w i)) s) :
    ∀ i ∈ s, w i=a := by
  intro i hi
  by_contra d
  have u := Finset.sum_lt_sum (s:=s)
    (fun j _ => log_tangent a (w j) p (nw j))
    ⟨i,hi,tangent_strict p (nw i) (Ne.symm d)⟩
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at u
  exact (not_lt_of_ge e) u

theorem source_cap (r : ℕ) (nw : ∀ i, 0 < w i) (pos : 0 < mass w s)
    (c : s.card ≤ 2^r) :
    sourceInfo w s ≤ r*mass w s*log 2 ∧
    (sourceInfo w s = r*mass w s*log 2 →
      s.card=2^r ∧ ∀ i ∈ s, w i=mass w s/2^r) := by
  let a := mass w s/2^r
  have p : 0 < a := by unfold a; positivity
  have h : log a=log (mass w s)-r*log 2 := by
    unfold a
    rw [log_div pos.ne' (by positivity),log_pow]
  have z : (2:ℝ)^r*a=mass w s := by unfold a; field_simp
  have b : (s.card:ℝ) ≤ 2^r := by exact_mod_cast c
  have q := mul_le_mul_of_nonneg_right b p.le
  rw [z] at q
  have t := tangent_ceiling w s nw a p
  rw [h] at t
  rw [sourceInfo,xlogx]
  constructor
  · linarith only [q,t]
  intro e
  constructor
  · have j : (s.card:ℝ)=2^r := by
      apply mul_right_cancel₀ p.ne'
      linarith only [q,t,z,e]
    exact_mod_cast j
  apply tangent_eq w s nw a p
  rw [h]
  linarith only [q,e]

theorem uniform_info {r : ℕ} {a : ℝ} (p : 0 < a)
    (c : s.card=2^r) (g : ∀ i ∈ s, w i=a) :
    sourceInfo w s = r*mass w s*log 2 := by
  have h : mass w s=(2:ℝ)^r*a := by
    rw [mass,Finset.sum_congr rfl g,Finset.sum_const,nsmul_eq_mul,c]
    norm_num
  have t : mass (fun i => xlogx (w i)) s=(2:ℝ)^r*xlogx a := by
    rw [mass,Finset.sum_congr rfl (fun i hi => congrArg xlogx (g i hi)),
      Finset.sum_const,nsmul_eq_mul,c]
    norm_num
  rw [sourceInfo,h,t,xlogx,log_mul (by positivity) p.ne',log_pow,xlogx]
  ring

end Transcript
end

#print axioms Transcript.tangent_strict
#print axioms Transcript.chord_strict
#print axioms Transcript.exact_chord
#print axioms Transcript.tangent_ceiling
#print axioms Transcript.tangent_eq
#print axioms Transcript.source_cap
#print axioms Transcript.uniform_info
