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
namespace TransientGauge
open Real MeasureTheory Set


/- The parity register contains the parity, not the number of ones. -/
def oddMass (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => oddMass p j*(1-p)+(1-oddMass p j)*p

theorem bias (p : ℝ) (j : ℕ) : 1-2*oddMass p j=(1-2*p)^j := by
  induction j with
  | zero => simp [oddMass]
  | succ j ih => rw [oddMass,pow_succ,←ih]; ring

theorem residual (p : ℝ) (j : ℕ) :
    oddMass (1-p) j-oddMass p j=(1-(-1:ℝ)^j)*(1-2*p)^j/2 := by
  have h := bias (1-p) j
  rw [show 1-2*(1-p)= -1*(1-2*p) by ring,mul_pow] at h
  linarith only [h,bias p j]

theorem mirror (p : ℝ) (j : ℕ) : oddMass (1-p) (2*j)=oddMass p (2*j) := by
  have h := residual p (2*j)
  rw [pow_mul (-1:ℝ),show (-1:ℝ)^2=1 by norm_num,one_pow] at h
  linarith only [h]

theorem partial_bias {p : ℝ} (hp : |1-2*p|≤1/8) (j : ℕ) :
    |oddMass (1-p) j-oddMass p j|≤1/8 := by
  cases j with
  | zero => norm_num [oddMass]
  | succ j =>
    have h : |(1-2*p)^(j+1)|≤1/8 := by
      rw [abs_pow,pow_succ]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (by linarith : |1-2*p|≤1))).trans hp
    have h₁ := abs_sub (1:ℝ) ((-1:ℝ)^(j+1))
    rw [abs_pow,abs_neg,abs_one,one_pow] at h₁
    rw [residual,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul h₁ h (abs_nonneg _) (by norm_num)]

theorem full {p : ℝ} (hp : |1-2*p|≤1/8) (D : ℕ) :
    |oddMass p (4*D)-1/2|≤1/(2*((2:ℝ)^D)^12) := by
  rw [show oddMass p (4*D)-1/2= -((1-2*p)^(4*D))/2 by
    linarith only [bias p (4*D)],abs_div,abs_neg,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := pow_le_pow_left₀ (abs_nonneg _) hp (4*D)
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [one_div,inv_pow,show (8:ℝ)=2^3 by norm_num,←pow_mul,←pow_mul,
    show 3*(4*D)=D*12 by omega]
  exact le_of_eq (by field_simp)

theorem hybrid {e : ℕ → ℝ} {a : ℝ} (he : e 0=0)
    (hs : ∀ i, e (i+1) ≤ e i+a) (N : ℕ) :
    e N≤N*a := by
  induction N with
  | zero => simp [he]
  | succ j ih => rw [Nat.cast_succ]; linarith only [ih,hs j]

theorem timer_horizon {D K n B : ℝ} (hd : 128≤D) (hk : 2^128≤K)
    (hn : 128*K≤n) (hn' : n*D^2≤K^2) (hb : B=2^40*K) :
    2*D*(n+12*K)*B*(1/(2*K^12)) ≤ 1/K^8 := by
  have hd' : 0<D := by linarith
  have hk' : 0<K := by linarith
  rw [hb]
  field_simp
  have hx : D*(n+12*K) ≤ 2*K^2 := by
    have h : 0≤n := by linarith
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1≤D by linarith) (mul_nonneg h hd'.le),
      mul_le_mul_of_nonneg_left (show 12*K≤n by linarith) hd'.le]
  linarith only [hx,mul_le_mul_of_nonneg_right
    (show 2^41≤K by linarith) (sq_nonneg K)]


/- Finite generating-function tail, in either direction. Event indicator
   is a nonnegative weight Z, at most 1 on the chosen tail and zero outside. -/
theorem mgf {N : ℕ} {p z : ℝ} :
    ∑ i ∈ Finset.range (N+1),
      ((N.choose i : ℝ)*p^i*(1-p)^(N-i))*z^i =
      (1+p*(z-1))^N := by
  rw [show 1+p*(z-1)=p*z+(1-p) by ring,add_pow]
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [mul_pow]
  ring

theorem weighted {N r : ℕ} {p z : ℝ} (hp : 0≤p) (hp' : p≤1)
    (hz : 0<z) (Z : ℕ → ℝ)
    (he : ∀ i, i≤N → Z i*z^r≤z^i) :
    ∑ i ∈ Finset.range (N+1), ((N.choose i : ℝ)*p^i*(1-p)^(N-i))*Z i
      ≤ (1+p*(z-1))^N/z^r := by
  rw [le_div_iff₀ (by positivity),Finset.sum_mul,←mgf]
  refine Finset.sum_le_sum (fun i hi=>?_)
  rw [mul_assoc]
  have hn := Finset.mem_range.mp hi
  have h₁ : 0≤1-p := by linarith
  exact mul_le_mul_of_nonneg_left (he i (by omega)) (by positivity)

theorem log_factor {x : ℝ} (hx : 0<x) :
    (x-1)/x≤log x := by
  have h := log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [log_div one_ne_zero hx.ne',log_one] at h
  rw [show (x-1)/x=1-1/x by field_simp]
  linarith only [h]

theorem tilt_tail {N r : ℕ} {p z μ v : ℝ} (hp : 0<p) (hp' : p<1)
    (hz : 0<z) (hz' : z≤3/2) (hm : 0<μ)
    (he : N*p=μ) (hh : (r:ℝ)=μ+v) (h : z=1+v/(2*μ)) :
    (1+p*(z-1))^N/z^r ≤ exp (-(v^2)/(6*μ)) := by
  have ht : 0<1+p*(z-1) := by nlinarith
  have h₁ := log_le_sub_one_of_pos ht
  have h₂ := log_factor hz
  have h₃ : μ*(z-1)-(r:ℝ)*((z-1)/z)= -(v^2)/(4*μ*z) := by
    rw [hh]
    have heq : z*(2*μ)=2*μ+v := by rw [h];field_simp
    have hx : z-1=v/(2*μ) := by rw [h];ring
    rw [hx]
    field_simp
    linarith only [congrArg (fun (a:ℝ)=>a*v) heq]
  have h₄ : -(v^2)/(4*μ*z)≤ -(v^2)/(6*μ) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hz' hm.le])
  refine (Real.log_le_iff_le_exp (by positivity)).mp ?_
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]
  apply le_trans _ h₄
  rw [←h₃,←he]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) r)]

theorem prefix_cost {K D n μ : ℝ} (hd : 128≤D)
    (hn : n*D^2≤K^2) (hmu : 0<μ) (hh : μ≤2*n) :
    -(K^2)/(6*μ)≤ -(10*D) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show 120≤D by linarith)
    (mul_nonneg (show 0≤n by linarith) (show 0≤D by linarith)),
    mul_le_mul_of_nonneg_left hh (show 0≤D by linarith)]

theorem hold_cost {A D μ : ℝ} (ha : 150*D≤A)
    (hmu : 0<μ) (hh : μ≤10*A) :
    -((2*A)^2)/(6*μ)≤ -(10*D) := by
  rw [div_le_iff₀ (by positivity)]
  have h₀ : 0<A := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ha hmu.le,
    mul_le_mul_of_nonneg_left hh h₀.le]


theorem per_stage {D K : ℕ} (hk : K=2^D) :
    (Real.exp (-(10*(D:ℝ)))) ≤ 1/((K:ℝ)^10) := by
  rw [hk, Nat.cast_pow, Nat.cast_ofNat,←pow_mul, exp_neg, ←one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show 10*(D:ℝ)= ((D*10:ℕ):ℝ)*1 by push_cast;ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (show 2≤exp 1 by linarith [Real.add_one_le_exp 1]) _

/- Positions of activation, first report, and final erasure use actual paid
   pilot symbols, not attempts. E is the first time the blank has returned. -/
theorem plateau {a Δ P run hold t : ℕ}
    (hΔ : 0<Δ) (hp : a≤P+Δ) (hp' : P≤a+Δ) (hr : run≤Δ)
    (hh : 6*Δ≤hold) (hh' : hold≤10*Δ) :
    (a+2*Δ≤t → t≤a+4*Δ → P+run≤t ∧ t<P+run+hold) ∧
    (t+Δ<a → t<P) ∧
    (a+12*Δ<t → P+run+hold≤t) := by
  omega

theorem inventory {D K n A H : ℝ} (hk : 1≤K)
    (ha : D^2≤A) (haa : A^2=K)
    (hn : n*D^2≤K^2) (hh : H=8*D^2) :
    4*H*n+12288*K^2+4*H*(8*A)*(2*K)+1 ≤ 2^14*K^2 := by
  rw [hh]
  have h₁ := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (show 0≤A by linarith [sq_nonneg D]) (show 0≤K by linarith))
  nlinarith only [h₁,congrArg (fun x:ℝ=>x*K) haa,hn,one_le_pow₀ hk (n:=2)]

theorem dwell {D K n B H m Δ : ℝ} (hd : 128≤D) (hk : 1≤K)
    (hn : 128*K≤n) (hn' : n*D^2≤K^2) (hb : 0<B) (hh : 0<H)
    (hm : m=(n+3*K)*H*B) (ht : Δ=K*H*B) :
    131*Δ≤m ∧ 9*D/K ≤ Δ/(3*m) := by
  have hk' : 0<K := by linarith
  have hn₁ : 0<n := by linarith
  rw [hm,ht]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hn (mul_pos hh hb).le]
  · field_simp
    have h : (n+3*K)*D≤2*n*D := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 3*K≤n by linarith)
        (show 0≤D by linarith)]
    linarith only [h,hn',mul_le_mul_of_nonneg_left
      (show 54≤D by linarith) (mul_pos hn₁ (show 0<D by linarith)).le]


theorem geometric_density {s : ℝ} (hs : 0≤s) (hs' : s≤1)
    (j : ℕ) : ((j:ℝ)+1)*((1-s)*s^j) ≤ 1 := by
  have h := Finset.sum_le_sum (s:=Finset.range (j+1))
    (fun i hi=>mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs hs' (show i≤j from Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (sub_nonneg.mpr hs'))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at h
  have hh (i : ℕ) : (1-s)*s^i=s^i-s^(i+1) := by rw [pow_succ];ring
  simp_rw [hh] at h
  rw [Finset.sum_range_sub',pow_zero] at h
  rw [hh]
  linarith only [h,pow_nonneg hs (j+1)]

theorem geometric_atom {s : ℝ} (hs : 0≤s) (hs' : s≤1)
    {m t : ℕ} (ht : t≤m) (hm : 1≤m) (h : 2*(m:ℝ)*(1-s)=1) :
    1/(4*(m:ℝ)) ≤ (1-s)*s^t := by
  have hp : 0<(m:ℝ) := by exact_mod_cast hm
  have h₁ : 1+(m:ℝ)*(s-1) ≤ s^m := by
    simpa using one_add_mul_le_pow (show -2≤s-1 by linarith) m
  have h₂ := pow_le_pow_of_le_one hs hs' ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_left
    (show 1/2≤s^t by linarith) (mul_nonneg hp.le (sub_nonneg.mpr hs'))]

theorem broad {m Δ : ℝ} (hh : 131*Δ≤m) (hm : 0<m) (hd : 1≤Δ) :
    (13*Δ+1)/(m-4*Δ)≤15*Δ/m := by
  rw [div_le_div_iff₀ (by linarith) hm]
  linarith only [sq_nonneg Δ,mul_le_mul_of_nonneg_right hh (show 0≤Δ by linarith),
    mul_le_mul_of_nonneg_right hd hm.le]

theorem small_fraction {m Δ : ℝ} (hh : 131*Δ≤m) (hm : 0<m) :
    15*Δ/m≤1/8 := by
  rw [div_le_iff₀ hm]
  linarith

theorem uniform_tail {J Δ : ℝ} (hd : 1≤Δ) (hj : 64*Δ≤J) :
    (13*Δ+1)/(2*J+1) ≤ 1/8 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem uniform_mass {J Δ m : ℝ} (hd : 1≤Δ) (hj : 0≤J) (hj' : J≤m)
    (hh : 131*Δ≤m) :
    Δ/(3*m) ≤ min 1 (Δ/(2*J+1)) ∧
    min 1 ((13*Δ+1)/(2*J+1)) ≤ 14*(min 1 (Δ/(2*J+1))) := by
  have ht : 0<2*J+1 := by linarith
  constructor
  · exact le_min ((div_le_iff₀ (by linarith : 0<3*m)).mpr (by linarith))
      (div_le_div_of_nonneg_left (by linarith) ht (by linarith))
  · rcases le_total 1 (Δ/(2*J+1)) with h|h
    · rw [min_eq_left h]; linarith only [min_le_left (1:ℝ) ((13*Δ+1)/(2*J+1))]
    · rw [min_eq_right h,←mul_div_assoc]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith) ht.le)


/- A one-time randomized terminal relabeling is allowed. Each comparison
   uses one and the same map across parameters. -/
section Relabel
variable {ι ο : Type*} [Fintype ι] [Fintype ο]

def applyK (a : ι→ℝ) (U : ι→ο→ℝ) (y : ο) : ℝ := ∑ i, a i*U i y

theorem spread (a : ι→ℝ) (U : ι→ο→ℝ) (h : ∀ i, ∑ y, U i y=1) :
    ∑ y, applyK a U y=∑ i, a i := by
  unfold applyK
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,h,mul_one]

theorem postprocess (a b : ι→ℝ) (U : ι→ο→ℝ) (hu : ∀ i y,0≤U i y)
    (h : ∀ i, ∑ y, U i y=1) :
    ∑ i, min (a i) (b i)≤∑ y, min (applyK a U y) (applyK b U y) := by
  rw [←spread (fun i=>min (a i) (b i)) U h]
  refine Finset.sum_le_sum (fun y _=>le_min ?_ ?_)
  · exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (min_le_left _ _) (hu i y))
  · exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (min_le_right _ _) (hu i y))

theorem dominated (a b : ι→ℝ) (U : ι→ο→ℝ)
    (hu : ∀ i y,0≤U i y) (h : ∀ i, ∑ y, U i y=1)
    (q : ο→ℝ) (hq : ∀ y, 0≤q y) (hq' : ∀ y, q y≤1) :
    ∑ y,applyK a U y*q y ≤
    ∑ y,applyK b U y*q y + ∑ i,max (a i-b i) 0 := by
  rw [←spread (fun i=>max (a i-b i) 0) U h,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun y _=>?_)
  unfold applyK
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _=>?_)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left (a i-b i) 0) (hu i y)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (hq y)
  have h₃ := mul_le_of_le_one_right (mul_nonneg (le_max_right (a i-b i) 0)
    (hu i y)) (hq' y)
  linarith only [h₂,h₃]

theorem few_residuals {F : Type*} [Fintype F]
    (b : ι→ℝ) (U : ι×F→ο→ℝ) (h : ∀ i, ∑ y, U i y=1)
    (hb : ∑ i, b i=1) :
    ∑ y, applyK (fun x=>b x.1) U y = Fintype.card F := by
  rw [spread _ _ h,Fintype.sum_prod_type]
  simp [← Finset.mul_sum,hb]

theorem coverage_min (a b : ο→ℝ) (q : ο→ℝ)
    (hq : ∀ y, 0≤q y) (hq' : ∀ y,q y≤1) :
    ∑ y, min (a y) (b y) ≤ ∑ y,b y*q y+∑ y,a y*(1-q y) := by
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _=>?_)
  linarith only [mul_le_mul_of_nonneg_right (min_le_right (a i) (b i)) (hq i),
    mul_le_mul_of_nonneg_right (min_le_left (a i) (b i)) (sub_nonneg.mpr (hq' i))]

theorem average_window (b q : ο→ℝ) (hb : ∀ i,0≤b i) {r : ℝ}
    (hm : ∑ i,b i=4) (hq : ∀ i,q i≤16*r) :
    ∑ i, b i*q i ≤ 64*r := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (hq i) (hb i))
  rw [←Finset.sum_mul,hm] at h
  linarith only [h]

theorem pair_penalty (a b z : ο→ℝ)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i)
    (h : 1/2≤∑ y, min (a y) (b y)) :
    1/512≤max (∑ i, a i*(z i-7/16)^2) (∑ i, b i*(z i-9/16)^2) := by
  have hh (i : ο) : min (a i) (b i)/128≤
      a i*(z i-7/16)^2+b i*(z i-9/16)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left (a i) (b i)) (sq_nonneg (z i-7/16)),
      mul_le_mul_of_nonneg_right (min_le_right (a i) (b i)) (sq_nonneg (z i-9/16)),
      mul_nonneg (le_min (ha i) (hb i)) (sq_nonneg (z i-1/2))]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hh i)
  rw [←Finset.sum_div,Finset.sum_add_distrib] at h₁
  linarith only [h,h₁,le_max_left (∑ i, a i*(z i-7/16)^2) (∑ i, b i*(z i-9/16)^2),
    le_max_right (∑ i, a i*(z i-7/16)^2) (∑ i, b i*(z i-9/16)^2)]
end Relabel


theorem alias_window {r v u c b : ℝ}
    (h : 64*r+c≤u) (hv : v≤b+64*r+c) (hb : b≤15*u) :
    v≤16*u ∧ v≤b+u := by
  constructor <;> linarith

theorem error_mse {K E : ℝ} (hk : 128≤K)
    (h : E≤(1+24/63)*(1/(16*K))^2+(1/64)*(1/K^6)) :
    16*E≤1/(8*K^2) := by
  have hx : 0<K := by linarith
  have ha : 16≤K^4 := by convert pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (show 2≤K by linarith) 4 using 1; norm_num
  have h₁ : 1/K^6 ≤ 1/(16*K^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [show K^6=K^4*K^2 by ring]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg K)
  calc
    16*E ≤ 16*((1+24/63)*(1/(16*K))^2+(1/64)*(1/(16*K^2))) := by linarith
    _ ≤ 1/(8*K^2) := by field_simp; nlinarith

theorem decoding_floor {a b z : ℝ}
    (ha : a≤1/8) (hb : b≤1/8) (hz : z≤1/8) :
    1/2≤1-(a+b+z) := by linarith

end TransientGauge
end
#print axioms TransientGauge.bias
#print axioms TransientGauge.residual
#print axioms TransientGauge.mirror
#print axioms TransientGauge.partial_bias
#print axioms TransientGauge.full
#print axioms TransientGauge.hybrid
#print axioms TransientGauge.timer_horizon
#print axioms TransientGauge.mgf
#print axioms TransientGauge.weighted
#print axioms TransientGauge.log_factor
#print axioms TransientGauge.tilt_tail
#print axioms TransientGauge.prefix_cost
#print axioms TransientGauge.hold_cost
#print axioms TransientGauge.per_stage
#print axioms TransientGauge.plateau
#print axioms TransientGauge.inventory
#print axioms TransientGauge.dwell
#print axioms TransientGauge.geometric_density
#print axioms TransientGauge.geometric_atom
#print axioms TransientGauge.broad
#print axioms TransientGauge.small_fraction
#print axioms TransientGauge.uniform_tail
#print axioms TransientGauge.uniform_mass
#print axioms TransientGauge.spread
#print axioms TransientGauge.postprocess
#print axioms TransientGauge.dominated
#print axioms TransientGauge.few_residuals
#print axioms TransientGauge.coverage_min
#print axioms TransientGauge.average_window
#print axioms TransientGauge.pair_penalty
#print axioms TransientGauge.alias_window
#print axioms TransientGauge.error_mse
#print axioms TransientGauge.decoding_floor
