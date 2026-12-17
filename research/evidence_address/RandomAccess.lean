import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open Real
open scoped BigOperators
namespace EvidenceRAC

abbrev Bits (M : ℕ) := Fin M→Bool

def spin (x : Bool) : ℝ := if x then 1 else -1

def score {M : ℕ} (x w : Bits M) : ℝ := ∑j,spin (x j)*spin (w j)

def average {M : ℕ} (f : Bits M→ℝ) : ℝ := (∑x,f x)/(2:ℝ)^M

theorem bit_score_error (x w : Bool) : spin x*spin w=1-2*(if x=w then (0:ℝ) else 1) := by
  cases x <;> cases w <;> norm_num [spin]

theorem score_error_identity {M : ℕ} (x w : Bits M) :
    score x w=(M:ℝ)-2*∑j,(if x j=w j then (0:ℝ) else 1) := by
  simp_rw [score,bit_score_error,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp

theorem spin_mgf (lambda : ℝ) (w : Bool) :
    (∑x:Bool,exp (lambda*spin x*spin w))=2*cosh lambda := by
  cases w <;> simp [spin,cosh_eq] <;> ring

/-- The actual finite uniform Rademacher product MGF, for every decoder word. -/
theorem codeword_mgf {M : ℕ} (lambda : ℝ) (w : Bits M) :
    average (fun x => exp (lambda*score x w))=(cosh lambda)^M := by
  have hp : ∀x:Bits M,exp (lambda*score x w)=∏j,exp (lambda*spin (x j)*spin (w j)) := by
    intro x
    unfold score
    rw [Finset.mul_sum,exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    congr 1
    ring
  unfold average
  simp_rw [hp]
  rw [←Fintype.prod_sum (fun j:Fin M => fun x:Bool => exp (lambda*spin x*spin (w j)))]
  simp_rw [spin_mgf]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  field_simp

theorem codeword_mgf_bound {M : ℕ} (lambda : ℝ) (w : Bits M) :
    average (fun x => exp (lambda*score x w))≤exp ((M:ℝ)*lambda^2/2) := by
  rw [codeword_mgf]
  have hh := pow_le_pow_left₀ (cosh_pos lambda).le (cosh_le_exp_half_sq lambda) M
  have he : (exp (lambda^2/2))^M=exp ((M:ℝ)*lambda^2/2) := by
    rw [←exp_nat_mul]
    congr 1
    ring
  exact hh.trans_eq he

/-- A selected message is bounded by the sum over ALL messages, even if it depends on X. -/
theorem selected_mgf_bound {M B : ℕ} (lambda : ℝ) (words : Fin B→Bits M)
    (encoder : Bits M→Fin B) :
    average (fun x => exp (lambda*score x (words (encoder x))))≤
      (B:ℝ)*exp ((M:ℝ)*lambda^2/2) := by
  have hpoint : ∀x:Bits M,exp (lambda*score x (words (encoder x)))≤
      ∑c:Fin B,exp (lambda*score x (words c)) := by
    intro x
    exact Finset.single_le_sum (fun (c:Fin B) hc => (exp_pos (lambda*score x (words c))).le) (Finset.mem_univ (encoder x))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun x hx => hpoint x)
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : (0:ℝ)≤2^M)
  calc
    _ ≤ (∑x:Bits M,∑c:Fin B,exp (lambda*score x (words c)))/(2:ℝ)^M := hdiv
    _ = ∑c:Fin B,average (fun x => exp (lambda*score x (words c))) := by
      rw [Finset.sum_comm,Finset.sum_div]
      rfl
    _ ≤ ∑c:Fin B,exp ((M:ℝ)*lambda^2/2) := by
      apply Finset.sum_le_sum
      intro c hc
      exact codeword_mgf_bound lambda (words c)
    _ = _ := by simp

/-- Actual finite Jensen inequality with the uniform bit-string weights. -/
theorem jensen_average_exp {M : ℕ} (f : Bits M→ℝ) :
    exp (average f)≤average (fun x => exp (f x)) := by
  have hw : (∑x:Bits M,1/(2:ℝ)^M)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hh := convexOn_exp.map_sum_le (t:=Finset.univ)
    (w:=fun _x:Bits M => (1/(2:ℝ)^M)) (p:=f)
    (by intros;positivity) hw (by intros;trivial)
  simp only [smul_eq_mul,←Finset.mul_sum] at hh
  simpa [average,div_eq_mul_inv,mul_comm] using hh

theorem average_const_mul {M : ℕ} (lambda : ℝ) (f : Bits M→ℝ) :
    average (fun x => lambda*f x)=lambda*average f := by
  unfold average
  rw [←Finset.mul_sum]
  ring

theorem selected_log_mgf {M B : ℕ} (hB : 0<B) (lambda : ℝ)
    (words : Fin B→Bits M) (encoder : Bits M→Fin B) :
    lambda*average (fun x => score x (words (encoder x)))≤
      log (B:ℝ)+(M:ℝ)*lambda^2/2 := by
  have hj := jensen_average_exp (fun x => lambda*score x (words (encoder x)))
  rw [average_const_mul] at hj
  have hh := hj.trans (selected_mgf_bound lambda words encoder)
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hl := log_le_log (exp_pos _) hh
  rw [log_exp,log_mul (ne_of_gt hB') (ne_of_gt (exp_pos _)),log_exp] at hl
  exact hl

/-- Optimize without a separate log B=0 limiting argument. -/
theorem subgaussian_selection_bound {S M L : ℝ} (hM : 0<M) (hL : 0≤L)
    (h : ∀lambda:ℝ,0<lambda → lambda*S≤L+M*lambda^2/2) : S≤sqrt (2*M*L) := by
  by_cases hS : S≤0
  · exact hS.trans (sqrt_nonneg _)
  · have hS' : 0<S := by linarith
    have hh := h (S/M) (div_pos hS' hM)
    have hid : (S/M)*S-M*(S/M)^2/2=S^2/(2*M) := by field_simp;ring
    have hsq : S^2≤2*M*L := by
      have hh' : S^2/(2*M)≤L := by linarith [hid]
      have hh'' := (div_le_iff₀ (by positivity : 0<2*M)).mp hh'
      nlinarith
    have hsqrt := sq_sqrt (show 0≤2*M*L by positivity)
    have hn := sqrt_nonneg (2*M*L)
    nlinarith

/-- Full finite-source random-access correlation bound for an arbitrary X-dependent encoder. -/
theorem random_access_score_bound {M B : ℕ} (hM : 0<M) (hB : 0<B)
    (words : Fin B→Bits M) (encoder : Bits M→Fin B) :
    average (fun x => score x (words (encoder x)))≤sqrt (2*(M:ℝ)*log (B:ℝ)) := by
  apply subgaussian_selection_bound (by exact_mod_cast hM)
  · apply log_nonneg
    exact_mod_cast hB
  · intro lambda hl
    exact selected_log_mgf hB lambda words encoder

/-- Algebraic conversion to the displayed random-access error term. -/
theorem error_from_correlation {M L e S : ℝ} (hM : 0<M) (hL : 0≤L)
    (he : S=M*(1-2*e)) (hb : S≤sqrt (2*M*L)) :
    1/2-sqrt (L/(2*M))≤e := by
  have hr : sqrt (2*M*L)=2*M*sqrt (L/(2*M)) := by
    have hid : 2*M*L=(2*M)^2*(L/(2*M)) := by field_simp <;> ring
    rw [hid,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0≤2*M)]
  rw [hr,he] at hb
  nlinarith


def distortion {M B : ℕ} (words : Fin B→Bits M) (encoder : Bits M→Fin B) : ℝ :=
  average (fun x => ∑j:Fin M,if x j=(words (encoder x)) j then (0:ℝ) else 1)/(M:ℝ)

theorem average_score_error {M B : ℕ} (hM : 0<M)
    (words : Fin B→Bits M) (encoder : Bits M→Fin B) :
    average (fun x => score x (words (encoder x)))=(M:ℝ)*(1-2*distortion words encoder) := by
  have hM' : (M:ℝ)≠0 := by exact_mod_cast ne_of_gt hM
  unfold distortion average
  simp_rw [score_error_identity,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  <;> ring

theorem random_access_error_bound {M B : ℕ} (hM : 0<M) (hB : 0<B)
    (words : Fin B→Bits M) (encoder : Bits M→Fin B) :
    1/2-sqrt (log (B:ℝ)/(2*(M:ℝ)))≤distortion words encoder := by
  apply error_from_correlation (by exact_mod_cast hM)
    (log_nonneg (by exact_mod_cast hB)) (average_score_error hM words encoder)
  exact random_access_score_bound hM hB words encoder

theorem capacity_log_bound {B b : ℕ} (hB : 0<B) (hc : B≤2^b) :
    log (B:ℝ)≤(b:ℝ)*log 2 := by
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hc' : (B:ℝ)≤(2:ℝ)^b := by exact_mod_cast hc
  simpa only [log_pow] using log_le_log hB' hc'

theorem bits_random_access_bound {M B b : ℕ} (hM : 0<M) (hB : 0<B) (hc : B≤2^b)
    (words : Fin B→Bits M) (encoder : Bits M→Fin B) :
    1/2-sqrt ((b:ℝ)*log 2/(2*(M:ℝ)))≤distortion words encoder := by
  have hh := capacity_log_bound hB hc
  have hs := sqrt_le_sqrt (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ)≤2*(M:ℝ)))
  exact (by linarith : 1/2-sqrt ((b:ℝ)*log 2/(2*(M:ℝ)))≤1/2-sqrt (log (B:ℝ)/(2*(M:ℝ)))).trans
    (random_access_error_bound hM hB words encoder)

theorem zero_read_linear_cost {b M e : ℝ} (hb : 0≤b) (hM : 0<M) (he : e≤1/4)
    (hrac : 1/2-sqrt (b*log 2/(2*M))≤e) : M/(8*log 2)≤b := by
  have hl : 0<log (2:ℝ) := log_pos (by norm_num)
  have hnon : 0≤b*log 2/(2*M) := by positivity
  have hs := sq_sqrt hnon
  have hlower : (1/4:ℝ)≤sqrt (b*log 2/(2*M)) := by linarith
  have hp : (1/16:ℝ)≤b*log 2/(2*M) := by nlinarith
  have hm := (le_div_iff₀ (by positivity : 0<2*M)).mp hp
  apply (div_le_iff₀ (by positivity : 0<8*log (2:ℝ))).mpr
  nlinarith

end EvidenceRAC
#print axioms EvidenceRAC.bit_score_error
#print axioms EvidenceRAC.score_error_identity
#print axioms EvidenceRAC.spin_mgf
#print axioms EvidenceRAC.codeword_mgf
#print axioms EvidenceRAC.codeword_mgf_bound
#print axioms EvidenceRAC.selected_mgf_bound
#print axioms EvidenceRAC.jensen_average_exp
#print axioms EvidenceRAC.average_const_mul
#print axioms EvidenceRAC.selected_log_mgf
#print axioms EvidenceRAC.subgaussian_selection_bound
#print axioms EvidenceRAC.random_access_score_bound
#print axioms EvidenceRAC.error_from_correlation

#print axioms EvidenceRAC.average_score_error
#print axioms EvidenceRAC.random_access_error_bound
#print axioms EvidenceRAC.capacity_log_bound
#print axioms EvidenceRAC.bits_random_access_bound
#print axioms EvidenceRAC.zero_read_linear_cost
