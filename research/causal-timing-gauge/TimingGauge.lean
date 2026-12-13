import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace TimingGauge
open Real MeasureTheory Set


/- Absent requests are padded by the idle symbol. A private seed is
   conditioned on before this recursion; no data-dependent restart. -/
section Feedback
variable {S : Type*}
def tape (ask : List S → Option ℕ) (X : Option ℕ → S) : ℕ → List S
  | 0 => []
  | i+1 => let h := tape ask X i; X (ask h) :: h

def idleTime (ask : List S → Option ℕ) (z : S) (i : ℕ) :=
    ask (tape ask (fun _=>z) i)

theorem idle_prefix (ask : List S → Option ℕ) (z : S)
    (X : Option ℕ → S) (r : ℕ)
    (hx : ∀ i<r, X (idleTime ask z i)=z) :
    tape ask X r=tape ask (fun _=>z) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hh := hx r (by omega)
    unfold idleTime at hh
    simp only [tape,ih (fun i h=>hx i (by omega)),hh]

theorem last_read (ask : List S → Option ℕ) (z : S)
    (X Y : Option ℕ → S) (r : ℕ)
    (hx : ∀ i<r, X (idleTime ask z i)=z)
    (hy : ∀ i<r, Y (idleTime ask z i)=z)
    (ht : X (idleTime ask z r)=Y (idleTime ask z r)) :
    tape ask X (r+1)=tape ask Y (r+1) := by
  unfold idleTime at ht
  simp only [tape,idle_prefix ask z X r hx,idle_prefix ask z Y r hy,ht]
end Feedback

def band (j : ℕ) (x : Option ℕ) (a b : ℕ) : ℝ :=
  match x with
  | none => 0
  | some t => if j+a≤t ∧ t<j+a+b then 1 else 0

theorem band_nonneg (j : ℕ) (x : Option ℕ) (a b : ℕ) :
    0≤band j x a b := by
  cases x <;> simp [band]
  split <;> simp

theorem band_count (N a b : ℕ) (x : Option ℕ) :
    ∑ j ∈ Finset.range N, band j x a b ≤ b := by
  cases x with
  | none => simp [band]
  | some t =>
    let H := (Finset.range N).filter (fun j=> j+a≤t ∧ t<j+a+b)
    have h : H.card≤(Finset.range b).card := by
      apply Finset.card_le_card_of_injOn (fun j=>t-(j+a))
      · intro j hj
        have hx := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_coe,Finset.mem_range]
        omega
      · intro i hi j hj eq
        have h₁ := (Finset.mem_filter.mp hi).2
        have h₂ := (Finset.mem_filter.mp hj).2
        dsimp at eq
        omega
    rw [Finset.card_range] at h
    simp only [band,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h

theorem one_hint (N a b J : ℕ) (g : ℕ→ℕ) (hg : ∀ j<N,g j<J)
    (T : ℕ→Option ℕ) :
    ∑ j ∈ Finset.range N, band j (T (g j)) a b ≤ (J:ℝ)*b := by
  have h (j : ℕ) (hj : j ∈ Finset.range N) :
      band j (T (g j)) a b ≤ ∑ k ∈ Finset.range J, band j (T k) a b :=
    Finset.single_le_sum (fun k _=>band_nonneg _ (T k) _ _)
      (Finset.mem_range.mpr (hg j (Finset.mem_range.mp hj)))
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_comm]
  have hx := Finset.sum_le_sum (s:=Finset.range J) (fun k _=>band_count N a b (T k))
  simpa using hx

def probes (r j a b : ℕ) (T : ℕ→ℕ→Option ℕ) (g : ℕ→ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, band j (T (g j) i) a b

theorem all_hints (N a b J r : ℕ) (g : ℕ→ℕ) (hg : ∀ j<N,g j<J)
    (T : ℕ→ℕ→Option ℕ) :
    ∑ j ∈ Finset.range N, probes r j a b T g ≤ (J:ℝ)*r*b := by
  unfold probes
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s:=Finset.range r) (fun i _=>one_hint N a b J g hg (fun k=>T k i))
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at h
  linarith only [h]


def preCharge (r j x b : ℕ) (d : ℝ) (T : ℕ→ℕ→Option ℕ) (g : ℕ→ℕ) :=
  probes r j x b T g + 2*d*probes r j 0 x T g

theorem list_charge (N x b J r : ℕ) (d : ℝ) (hd : 0≤d)
    (g : ℕ→ℕ) (hg : ∀ j<N,g j<J) (T : ℕ→ℕ→Option ℕ) :
    ∑ j ∈ Finset.range N, preCharge r j x b d T g ≤
      (J:ℝ)*r*(b+2*d*x) := by
  unfold preCharge
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [all_hints N x b J r g hg T,mul_le_mul_of_nonneg_left
    (all_hints N 0 x J r g hg T) (show 0≤2*d by positivity)]

def rxCharge (r j x b : ℕ) (T : ℕ→ℕ→Option ℕ) (g : ℕ→ℕ) :=
  probes r j 0 (x+b) T g + band j (T (g j) r) x b

theorem feedback_charge (N x b J r : ℕ)
    (g : ℕ→ℕ) (hg : ∀ j<N,g j<J) {S : Type*} (z : S)
    (ask : ℕ→List S→Option ℕ) :
    ∑ j ∈ Finset.range N, rxCharge r j x b (fun k=>idleTime (ask k) z) g ≤
      (J:ℝ)*((r:ℝ)*(x+b)+b) := by
  unfold rxCharge
  rw [Finset.sum_add_distrib]
  have h := all_hints N 0 (x+b) J r g hg (fun k=>idleTime (ask k) z)
  rw [Nat.cast_add] at h
  linarith only [h,one_hint N x b J g hg (fun k=>idleTime (ask k) z r)]

theorem seed_charge {Ω : Type*} [Fintype Ω] (N : ℕ) (p : Ω→ℝ) (hp : ∀ i,0≤p i)
    (hn : ∑ i,p i=1) (cost : Ω→ℕ→ℝ)
    {B E v : ℝ}
    (h : ∀ i, ∑ j ∈ Finset.range N, cost i j≤B)
    (h' : ∀ j<N, v≤E+∑ i,p i*cost i j) :
    N*(v-E) ≤ B := by
  have h₁ := Finset.sum_le_sum (s:=Finset.range N) (fun j hj=>
    show v-E≤∑ i,p i*cost i j from by linarith only [h' j (Finset.mem_range.mp hj)])
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_comm] at h₁
  refine h₁.trans ((Finset.sum_le_sum (fun i _=>
    show ∑ j ∈ Finset.range N,p i*cost i j ≤ p i*B from by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h i) (hp i))).trans ?_)
  rw [←Finset.sum_mul,hn,one_mul]

/- Common seed, coupled comparison observations. On the matched part, the
   estimated value is identical. This statement does not need a linear
   decoder assumption. -/
theorem coupled_pair (x y a b : ℝ) :
    (if x=y then (b-a)^2 else 0) ≤ 2*((x-a)^2+(y-b)^2) := by
  split
  · rename_i h
    rw [h]
    linarith only [sq_nonneg (2*y-a-b)]
  · positivity

theorem test_threshold {K D E v : ℝ} (hk : 0<K) (hd : 0<D)
    (hr : E≤1/(8*K^2))
    (ht : (1-v)*(D/K)^2≤4*E) :
    1-1/(2*D^2)≤v := by
  field_simp at ht hr ⊢
  linarith only [hr,ht]


theorem all_idle_or_matched {S : Type*} (z : S) (ask : ℕ→List S→Option ℕ)
    (g : ℕ→ℕ) (r j x b : ℕ) (X Y : Option ℕ → S)
    (h : ∀ y, band j y 0 (x+b)=0 → X y=z ∧ Y y=z)
    (h' : let y := idleTime (ask (g j)) z r; band j y x b=0 → X y=Y y) :
    tape (ask (g j)) X (r+1)=tape (ask (g j)) Y (r+1) ∨
      1≤rxCharge r j x b (fun k=>idleTime (ask k) z) g := by
  let T := fun k=>idleTime (ask k) z
  suffices hh : rxCharge r j x b T g<1 →
      tape (ask (g j)) X (r+1)=tape (ask (g j)) Y (r+1) from
    or_iff_not_imp_right.mpr (fun hc=>hh (not_le.mp hc))
  intro hc
  unfold rxCharge probes at hc
  have h₀ : 0≤∑ i ∈ Finset.range r, band j (T (g j) i) 0 (x+b) :=
    Finset.sum_nonneg (fun _ _=>band_nonneg _ _ _ _)
  have zband (a d : ℕ) (y : Option ℕ) (hh : band j y a d<1) : band j y a d=0 := by
    cases y with
    | none => rfl
    | some t =>
      simp only [band] at hh ⊢
      split <;> rename_i hb <;> simp [hb] at hh ⊢
  have h₁ (i : ℕ) (hi : i<r) :
      X (T (g j) i)=z ∧ Y (T (g j) i)=z := by
    refine h _ (zband _ _ _ ?_)
    have hs : band j (T (g j) i) 0 (x+b) ≤
        ∑ k ∈ Finset.range r, band j (T (g j) k) 0 (x+b) :=
      Finset.single_le_sum (fun k _=>band_nonneg _ _ _ _) (Finset.mem_range.mpr hi)
    linarith only [hs,hc,band_nonneg j (T (g j) r) x b]
  exact last_read _ z _ _ _ (fun i hi=>(h₁ i hi).1) (fun i hi=>(h₁ i hi).2)
    (h' (zband _ _ _ (by change band j (T (g j) r) x b < 1; linarith only [hc,h₀])))


/- An external observer can aim for the frozen absolute deadline without
   learning the unknown age; all arithmetic here is on integer symbols. -/
theorem trigger_capture {P F V a d Δ t : ℕ}
    (hp : a≤P+d) (hp' : P≤a+d) (hf : F≤d)
    (hv : 8*Δ≤V+d) (hv' : V≤8*Δ+d) :
    (a+2*d≤t → t+2*d<a+8*Δ → P+F≤t ∧ t<P+F+V) ∧
    (t+d<a → t<P) ∧ (a+8*Δ+3*d≤t → P+F+V≤t) := by
  omega

theorem reaction {d Δ a P F V t : ℕ} (_hd : 0<d) (h : d≤Δ)
    (hp : a≤P+d) (hp' : P≤a+d) (hf : F≤d)
    (hv : 8*Δ≤V+d) (ht : P≤t) (ht' : t<P+F) :
    t<t+3*d ∧ a+2*d≤t+3*d ∧ t+3*d+2*d<a+8*Δ ∧ t+3*d<P+F+V := by
  omega

theorem direct_age {u j t d Δ a : ℕ}
    (hl : u≤j) (hr : j+4*d<u+8*Δ) (ht : t+4*d+1=u+8*Δ+a+2*d) :
    j+a+2*d≤t ∧ t+2*d<j+a+8*Δ := by
  omega

theorem grid_start {T k j r H n B K a Δ : ℕ}
    (ht : T=j+k*H+r) (hr : r<H) (h : 0<K) (hb : 0<B)
    (ha : a=n*H*B) (hh : Δ=K*H*B)
    {y : ℕ} (hy : y<n) :
    T<T-r+(n-y+3*K)*H*B ∧
    T-r+(n-y+3*K)*H*B+y*B*H = j+(a+3*Δ)+k*H := by
  have hsum : n-y+3*K+y=n+3*K := by omega
  have hg : 1≤n-y+3*K := by omega
  have hi : H≤(n-y+3*K)*H*B :=
    calc
      H=1*H*1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) hb
  constructor
  · omega
  · rw [Nat.sub_eq_of_eq_add ht,ha,hh]
    rw [Nat.add_assoc (j+k*H),show (n-y+3*K)*H*B+y*B*H=(n+3*K)*H*B by
      rw [←hsum];ring]
    ring

theorem lock_age {a Δ d j x y t last : ℕ} (hd : d≤Δ) (ht : 0<Δ)
    (he : t+y=j+(a+3*Δ)+x) (hx : x≤y+d) (hy : y≤x+d)
    (hl : j+a+3*Δ≤last) :
    j+a+2*d ≤ min t last ∧ min t last+2*d<j+a+8*Δ := by
  omega

theorem count_error {H k j B h : ℕ} (hx : k≤j*B+h*B) (hy : j*B≤k+h*B) :
    k*H≤j*B*H+h*H*B ∧ j*B*H≤k*H+h*H*B := by
  constructor
  · simpa [add_mul,mul_add,mul_right_comm, mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right H hx
  · simpa [add_mul,mul_add,mul_right_comm, mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right H hy


/- Product gaps are charged once per independent parity segment, never
   multiplied by the number of snapshots that re-use that segment. -/
theorem parity_gap {d : ℝ} (hd : 0≤d) (hu : d≤1/2) (j : ℕ) :
    |(1-(1-2*(1/2+d))^(j+1))/2-(1/2:ℝ)| ≤ d := by
  rw [show (1-(1-2*(1/2+d))^(j+1))/2-(1/2:ℝ) =
    -((-2*d)^(j+1))/2 by rw [show 1-2*(1/2+d)= -2*d by ring]; ring]
  rw [abs_div,abs_neg,abs_pow,abs_mul,abs_of_nonneg hd,abs_neg,
    abs_of_pos (show (0:ℝ)<2 by norm_num),pow_succ]
  have h := pow_le_one₀ (show 0≤2*d by linarith) (show 2*d≤1 by linarith) (n:=j)
  linarith only [mul_le_mul_of_nonneg_right h hd]

theorem split_segments {ι : Type*} [Fintype ι]
    (cuts : ι→ℕ) (h : ∀ i,0<cuts i) (visits : ℕ)
    (hc : ∑ i,cuts i≤visits) :
    ∑ i,(cuts i+1)≤2*visits := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show cuts i+1≤2*cuts i by
    have := h i; omega)
  rw [←Finset.mul_sum] at hh
  omega

theorem hybrid {a : ℕ→ℝ} {d : ℝ} (h : a 0=0)
    (hh : ∀ i, a (i+1)≤a i+d) (j : ℕ) :
    a j≤j*d := by
  induction j with
  | zero => simp [h]
  | succ j ih => rw [Nat.cast_succ];linarith only [ih,hh j]

theorem tilt {a z μ n : ℝ} (hn : 0<n)
    (hz : 0<z) (hz' : z≤3/2) (hm : μ≤2*n) (hr : 0≤μ+a)
    (he : z=1+a/(4*n)) :
    μ*(z-1)-(μ+a)*log z ≤ -(a^2)/(12*n) := by
  have h := log_le_sub_one_of_pos (one_div_pos.mpr hz)
  rw [log_div one_ne_zero hz.ne',log_one] at h
  have hi := mul_le_mul_of_nonneg_left h hr
  have ht : (μ+a)*(1/z-1)=(μ+a)*(-(z-1)/z) := by field_simp; ring
  rw [ht] at hi
  have hh : μ*(z-1)+(μ+a)*(-(z-1)/z)=(μ-4*n)*a^2/(16*n^2*z) := by
    have h₁ : z-1=a/(4*n) := by rw [he];ring
    have h₂ : 4*n*z=4*n+a := by rw [he]; field_simp
    rw [h₁]
    field_simp
    linarith only [congrArg (fun x:ℝ=> x*μ*a) h₂]
  apply le_trans (b:= (μ-4*n)*a^2/(16*n^2*z))
  · linarith only [hi,hh]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg a),
      mul_le_mul_of_nonneg_right hz' (mul_nonneg hn.le (sq_nonneg a))]

theorem common_bin {μ z p η : ℝ} {N : ℕ} (hp : 0<p) (hp' : p<1)
    (hz : 0<z) (he : (N:ℝ)*p=μ) :
    (1+p*(z-1))^N/exp ((μ+η)*log z) ≤ exp (μ*(z-1)-(μ+η)*log z) := by
  have hx : 0<1+p*(z-1) := by nlinarith
  rw [exp_sub]
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  rw [←Real.log_le_iff_le_exp (by positivity),log_pow,←he]
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) (Nat.cast_nonneg (α:=ℝ) N)]


/- Conditional comparison-duration moments, finite truncations only. -/
theorem scaled {j : ℕ} :
    (3/2:ℝ)^j ≤ 1+∑ i ∈ Finset.range j, (1/2:ℝ)*(3/2:ℝ)^i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,pow_succ]; linarith only [ih]

theorem mgf_sum {P : ℕ→ℝ} (tail : ∀ i, P i≤(1/2:ℝ)^i) (N : ℕ) :
    1+∑ i ∈ Finset.range N, (1/2:ℝ)*(3/2:ℝ)^i*P i ≤ 3 := by
  have h (i : ℕ) :
      (1/2:ℝ)*(3/2:ℝ)^i*P i ≤ 2*(3/4:ℝ)^i-2*(3/4:ℝ)^(i+1) := by
    refine (mul_le_mul_of_nonneg_left (tail i) (by positivity : (0:ℝ)≤1/2*(3/2:ℝ)^i)).trans ?_
    rw [mul_assoc,←mul_pow,show (3/2:ℝ)*(1/2)=3/4 by norm_num,pow_succ]
    linarith
  have hh := Finset.sum_le_sum (s:=Finset.range N) (fun i _=>h i)
  rw [Finset.sum_range_sub' (fun i=>2*(3/4:ℝ)^i),pow_zero] at hh
  linarith only [hh,show (0:ℝ)≤(3/4:ℝ)^N by positivity]

theorem composed_moment {M : ℕ→ℝ} (h₀ : M 0=1)
    (hh : ∀ j, M (j+1)≤3*M j) (D : ℕ) :
    M (2*D)*(2/3:ℝ)^(32*D) ≤ 1/((2:ℝ)^D)^10 := by
  have h (n : ℕ) : M n≤(3:ℝ)^n := by
    induction n with
    | zero => simp [h₀]
    | succ j ih => rw [pow_succ]; linarith only [hh j,ih]
  refine (mul_le_mul_of_nonneg_right (h _) (by positivity :
     (0:ℝ)≤(2/3:ℝ)^(32*D))).trans ?_
  rw [pow_mul,pow_mul,←mul_pow,←pow_mul (2:ℝ),Nat.mul_comm D 10,pow_mul,one_div,←inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) D

theorem exponent {D K n h : ℝ} (hd : 0<D) (hn : 0<n)
    (hu : n*D^2 ≤ K^2) (hh : 256*K^2≤h^2*D) :
    10*D ≤ h^2/(12*n) := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [hu,hh,sq_nonneg K, mul_pos hn (sq_pos_of_pos hd)]

theorem hold_exponent {D A K h : ℝ} (hd : 0<D) (ha : D^3≤A) (hd' : 4≤D)
    (hk : A^2=K) (hh : 256*K^2≤h^2*D) :
    10*D ≤ (h/A)^2/(12*(8*A)) := by
  have ha' : 0<A := by linarith [pow_pos hd 3]
  rw [←hk] at hh
  field_simp
  apply le_of_mul_le_mul_right _ hd
  have hu : 4*D^2≤A := by nlinarith only [ha,mul_le_mul_of_nonneg_right hd' (sq_nonneg D)]
  linarith only [hh,mul_le_mul_of_nonneg_right hu (pow_pos ha' 3).le,pow_pos ha' 4]


/- Lead terms are uniform in the read budget.  r is the number of reads
   that still leave another read available. -/
theorem bleed {D K x Δ : ℝ}
    (hd : 0<D) (hk : 0<K) (hx : x*D^2≤Δ*K) :
    2*(D/K)*x≤2*Δ/D := by
  field_simp
  linarith only [hx]

theorem uniform_rx {A B d u : ℝ} (r : ℕ)
    (hu : 0≤u) (hd : 0≤d) (ha : 4*d≤u*A) (hb : A≤B) :
    (1-u)*(r*B+A)≤r*(B-2*d)+(A-4*d) ∧
    r*(B+3*d)+(A+4*d)≤(1+u)*(r*B+A) := by
  have hh : 3*d≤u*B := by linarith only [hd,ha,mul_le_mul_of_nonneg_left hb hu]
  constructor <;> linarith only [ha,mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (α:=ℝ) r),mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hd]

theorem uniform_list {d Δ A u ε : ℝ} (ha : 4*d≤u*A) (he : ε≤u*A)
    (hΔ : A=8*Δ) :
    (1-u)*A≤8*Δ-4*d ∧ 8*Δ+4*d+ε≤(1+2*u)*A := by
  constructor <;> linarith only [ha,he,hΔ]

theorem ratio {N A u b : ℝ} (ha : 0≤A) (hu : 0≤u) (hu' : u≤1/4)
    (hb : b≤u) (hn : 0≤N) (h : N*(1-b)≤(1+2*u)*A) :
    N≤(1+4*u)*A := by
  have h₁ : N*(1-u)≤(1+2*u)*A := by
    linarith only [h,mul_le_mul_of_nonneg_left hb hn]
  apply le_of_mul_le_mul_right _ (show 0<1-u by linarith)
  have he : (1+2*u)≤(1+4*u)*(1-u) := by nlinarith
  linarith only [h₁,mul_le_mul_of_nonneg_right he ha]

end TimingGauge
end
#print axioms TimingGauge.idle_prefix
#print axioms TimingGauge.last_read
#print axioms TimingGauge.band_nonneg
#print axioms TimingGauge.band_count
#print axioms TimingGauge.one_hint
#print axioms TimingGauge.all_hints
#print axioms TimingGauge.list_charge
#print axioms TimingGauge.feedback_charge
#print axioms TimingGauge.seed_charge
#print axioms TimingGauge.coupled_pair
#print axioms TimingGauge.test_threshold
#print axioms TimingGauge.all_idle_or_matched
#print axioms TimingGauge.trigger_capture
#print axioms TimingGauge.reaction
#print axioms TimingGauge.direct_age
#print axioms TimingGauge.grid_start
#print axioms TimingGauge.lock_age
#print axioms TimingGauge.count_error
#print axioms TimingGauge.parity_gap
#print axioms TimingGauge.split_segments
#print axioms TimingGauge.hybrid
#print axioms TimingGauge.tilt
#print axioms TimingGauge.common_bin
#print axioms TimingGauge.scaled
#print axioms TimingGauge.mgf_sum
#print axioms TimingGauge.composed_moment
#print axioms TimingGauge.exponent
#print axioms TimingGauge.hold_exponent
#print axioms TimingGauge.bleed
#print axioms TimingGauge.uniform_rx
#print axioms TimingGauge.uniform_list
#print axioms TimingGauge.ratio
