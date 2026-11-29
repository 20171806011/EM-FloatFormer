import Backtracking
import GaussianProbe
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace NoiseScale
open Real ProbeBacktracking

def bad : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 0 else 1) + bad w

def moment (a : ℝ) (w : List Bool) : ℝ := exp (a * bad w)

theorem score_bad (w : List Bool) : score w = (w.length:ℤ)-2*(bad w:ℤ) := by
  induction w with
  | nil => simp [score,bad]
  | cons b w ih => cases b <;> simp [score,bad,ih] <;> omega

theorem moment_cons (a : ℝ) (b : Bool) (w : List Bool) :
    moment a (b::w) = (if b then 1 else exp a)*moment a w := by
  cases b <;> simp [moment,bad,mul_add,exp_add]

theorem avg_mono_length (p : List Bool → ℝ) (hp : ∀h,0≤p h ∧ p h≤1)
    (h : List Bool) (n : ℕ) {f g : List Bool → ℝ}
    (hfg : ∀w,w.length=n → f w≤g w) : avg p h n f≤avg p h n g := by
  induction n generalizing h f g with
  | zero => simpa [avg] using hfg [] rfl
  | succ n ih =>
    rw [avg,avg]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (hp h).1
      apply ih
      intro w hw
      exact hfg (true::w) (by simp [hw])
    · apply mul_le_mul_of_nonneg_left _ (by linarith [(hp h).2])
      apply ih
      intro w hw
      exact hfg (false::w) (by simp [hw])

/-- All-history moment induction, allowing history-dependent error probabilities. -/
theorem conditional_moment (p : List Bool → ℝ) (hp : ∀h,0≤p h ∧ p h≤1)
    (a M : ℝ) (hM : 0≤M) (hstep : ∀h,p h+(1-p h)*exp a≤M)
    (h : List Bool) (n : ℕ) : avg p h n (moment a)≤M^n := by
  induction n generalizing h with
  | zero => simp [avg,moment,bad]
  | succ n ih =>
    rw [avg]
    simp only [moment_cons,ite_true,ite_false,one_mul]
    rw [avg_scale]
    calc
      _ ≤ p h*M^n+(1-p h)*(exp a*M^n) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (ih _) (hp h).1
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le) (by linarith [(hp h).2])
      _ = (p h+(1-p h)*exp a)*M^n := by ring
      _ ≤ M*M^n := mul_le_mul_of_nonneg_right (hstep h) (pow_nonneg hM _)
      _ = M^(n+1) := by rw [pow_succ];ring

/-- Retain the actual Gaussian exponent instead of flooring it at constant confidence. -/
theorem local_moment {a p : ℝ} (ha : 16≤a) (hp : p≤1)
    (herr : 1-p≤2*exp (-a)) : p+(1-p)*exp (a/2)≤2 := by
  have he : exp (-a/2)≤1/16 :=
    (exp_le_exp.mpr (by linarith)).trans ProbeGaussian.exp_neg_four_le
  have hprod : (2*exp (-a))*exp (a/2)=2*exp (-a/2) := by
    rw [mul_assoc,←exp_add]
    congr 2
    ring
  have hh := mul_le_mul_of_nonneg_right herr (exp_pos (a/2)).le
  rw [hprod] at hh
  linarith

/-- Failure at horizon T>=2m requires more than T/4 bad moves. -/
theorem failure_bad {m T : ℕ} {w : List Bool} (hw : w.length=T)
    (hT : 2*m≤T) (hf : score w<(m:ℤ)) : (T:ℝ)/4<(bad w:ℝ) := by
  rw [score_bad,hw] at hf
  have hnat : T<4*bad w := by omega
  have hh : (T:ℝ)<4*(bad w:ℝ) := by exact_mod_cast hnat
  linarith

theorem pointwise_failure {a : ℝ} (ha : 0≤a) (m T : ℕ) (hT : 2*m≤T)
    (w : List Bool) (hw : w.length=T) :
    (if score w<(m:ℤ) then (1:ℝ) else 0) ≤ exp (-a*T/8)*moment (a/2) w := by
  split_ifs with hf
  · have hh := failure_bad hw hT hf
    have he : 0≤-a*T/8+(a/2)*bad w := by nlinarith
    simpa only [moment,←exp_add,exp_zero] using exp_le_exp.mpr he
  · unfold moment;positivity

/-- Uniform finite-history confidence exponent, valid for all real noise exponents a>=16. -/
theorem uniform_error (p : List Bool → ℝ) (hp : ∀h,0≤p h ∧ p h≤1)
    (a : ℝ) (ha : 16≤a) (herr : ∀h,1-p h≤2*exp (-a))
    (m T : ℕ) (hT : 2*m≤T) :
    avg p [] T (fun w => if score w<(m:ℤ) then 1 else 0) ≤ exp (-a*T/16) := by
  have hl := conditional_moment p hp (a/2) 2 (by norm_num)
    (fun h => local_moment ha (hp h).2 (herr h)) [] T
  have htwo : (2:ℝ)≤exp (a/16) := by
    have he := add_one_le_exp (a/16)
    linarith
  have hpow : (2:ℝ)^T≤exp ((a/16)*T) := by
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) htwo T
  calc
    _ ≤ avg p [] T (fun w => exp (-a*T/8)*moment (a/2) w) :=
      avg_mono_length p hp [] T (pointwise_failure (by linarith) m T hT)
    _ = exp (-a*T/8)*avg p [] T (moment (a/2)) := avg_scale p [] T _ _
    _ ≤ exp (-a*T/8)*(2:ℝ)^T := mul_le_mul_of_nonneg_left hl (exp_pos _).le
    _ ≤ exp (-a*T/8)*exp ((a/16)*T) := mul_le_mul_of_nonneg_left hpow (exp_pos _).le
    _ = exp (-a*T/16) := by rw [←exp_add];congr 1;ring

def batch (v : ℝ) : ℕ := max 1 ⌈128*v⌉₊
def horizon (m : ℕ) (v L : ℝ) : ℕ := max (2*m) ⌈128*v/(batch v)*L⌉₊

theorem batch_bounds {v : ℝ} (hv : 0<v) :
    1≤batch v ∧ 128*v≤(batch v:ℝ) ∧ (batch v:ℝ)≤1+128*v := by
  have hc : 128*v≤(⌈128*v⌉₊:ℝ) := Nat.le_ceil _
  have hu := (Nat.ceil_lt_add_one (by positivity : 0≤128*v)).le
  constructor
  · exact le_max_left _ _
  constructor
  · exact hc.trans (by exact_mod_cast le_max_right 1 ⌈128*v⌉₊)
  · simp only [batch,Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (by linarith)

/-- Integer-safe horizon and total physical-call bound; v=tau^2, L=ln(1/delta). -/
theorem schedule_bounds {v L : ℝ} (hv : 0<v) (hL : 0≤L) (m : ℕ) (hm : 1≤m) :
    2*m≤horizon m v L ∧
    16≤(batch v:ℝ)/(8*v) ∧
    L≤(batch v:ℝ)*(horizon m v L:ℝ)/(128*v) ∧
    (batch v:ℝ)*(horizon m v L:ℝ)≤384*((m:ℝ)+v*m+v*L) := by
  obtain ⟨hq,hql,hqu⟩ := batch_bounds hv
  have hqpos : (0:ℝ)<batch v := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have hx : 0≤128*v/(batch v)*L := by positivity
  have htlow : 128*v/(batch v)*L≤(horizon m v L:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (2*m) ⌈128*v/(batch v)*L⌉₊)
  have htup : (horizon m v L:ℝ)≤2*m+128*v/(batch v)*L+1 := by
    have hc := (Nat.ceil_lt_add_one hx).le
    simp only [horizon,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
    apply max_le <;> nlinarith
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  constructor
  · exact le_max_left _ _
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<8*v)).mpr
    nlinarith
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<128*v)).mpr
    have hh := mul_le_mul_of_nonneg_left htlow hqpos.le
    have he : (batch v:ℝ)*(128*v/batch v*L)=128*v*L := by field_simp
    rw [he] at hh
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left htup hqpos.le
    have he : (batch v:ℝ)*(2*m+128*v/batch v*L+1)=
        (batch v:ℝ)*(2*m+1)+128*v*L := by field_simp;ring
    rw [he] at hh
    have hu := mul_le_mul_of_nonneg_right hqu (by positivity : (0:ℝ)≤2*m+1)
    have hvm : 0≤v*((m:ℝ)-1) := mul_nonneg hv.le (by linarith)
    have hvL : 0≤v*L := mul_nonneg hv.le hL
    nlinarith

/-- Direct confidence consequence for the integer schedule. -/
theorem scheduled_confidence (p : List Bool → ℝ) (hp : ∀h,0≤p h ∧ p h≤1)
    (m : ℕ) (hm : 1≤m) (v delta : ℝ) (hv : 0<v) (hd : 0<delta) (hd1 : delta≤1)
    (herr : ∀h,1-p h≤2*exp (-(batch v:ℝ)/(8*v))) :
    avg p [] (horizon m v (log (1/delta)))
      (fun w => if score w<(m:ℤ) then 1 else 0) ≤ delta := by
  have hL : 0≤log (1/delta) := log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hd1))
  obtain ⟨hT,ha,hconf,hcost⟩ := schedule_bounds hv hL m hm
  have hh := uniform_error p hp ((batch v:ℝ)/(8*v)) ha (by simpa only [neg_div] using herr)
    m (horizon m v (log (1/delta))) hT
  apply hh.trans
  have he : -((batch v:ℝ)/(8*v))*(horizon m v (log (1/delta)):ℝ)/16 =
      -((batch v:ℝ)*(horizon m v (log (1/delta)):ℝ)/(128*v)) := by ring
  rw [he]
  calc
    _ ≤ exp (-log (1/delta)) := exp_le_exp.mpr (by linarith)
    _ = delta := by rw [one_div,log_inv,neg_neg,exp_log hd]

/-- Conditional Gaussian capacity plus Fano gives the high-noise depth term for m>=2.
The entropy/channel and Fano hypotheses are proved in the written theorem, not here. -/
theorem fano_depth {I K v m : ℝ} (hv : 0<v) (hm : 2≤m)
    (hf : ((3/4)*m-1)*log 2≤I) (hc : I≤K/(2*v)) :
    v*m*log 2/2≤K := by
  have hl : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have hh := (le_div_iff₀ (by positivity : (0:ℝ)<2*v)).mp (hf.trans hc)
  have ht : 0≤(m-2)*log 2 := mul_nonneg (by linarith) hl
  have hvht : 0≤v*((m-2)*log 2) := mul_nonneg hv.le ht
  nlinarith

/-- Combining three uniform lower bounds never hides a noise-dependent constant. -/
theorem combine_lower {K m v L : ℝ}
    (hm : m/8≤K) (hvm : v*m/8≤K) (hvL : v*L/8≤K) :
    (m+v*m+v*L)/24≤K := by linarith

end NoiseScale
#print axioms NoiseScale.score_bad
#print axioms NoiseScale.moment_cons
#print axioms NoiseScale.avg_mono_length
#print axioms NoiseScale.conditional_moment
#print axioms NoiseScale.local_moment
#print axioms NoiseScale.failure_bad
#print axioms NoiseScale.pointwise_failure
#print axioms NoiseScale.uniform_error
#print axioms NoiseScale.batch_bounds
#print axioms NoiseScale.schedule_bounds
#print axioms NoiseScale.fano_depth
#print axioms NoiseScale.combine_lower

#print axioms NoiseScale.scheduled_confidence
