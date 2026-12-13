import TwoResonance

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ResonantFamily

variable {s : Bool} {k : ℕ} {σ : ℝ}

/-- With c=2/3 this weight sets the angular slope exactly to σ. -/
def twoThirds (h : σ∈Set.Icc (1/3:ℝ) (1/2)) : Model where
  c := 2/3
  β := σ^2/9
  left := by norm_num
  right := by norm_num
  weight := by have hp : 0<σ := by linarith only [h.1]
               positivity
  small := by nlinarith only [h.1,h.2]

theorem two_thirds_period (h : σ∈Set.Icc (1/3:ℝ) (1/2)) :
    minimalPeriod (twoThirds h) 2 := by
  have he : stripDigit (2/3) 2=2/3 := digit_exact 2 (by norm_num) (by norm_num)
  have hf : stripDigit (2/3) 1=1/3 := digit_exact 1 (by norm_num) (by norm_num)
  refine ⟨⟨by decide,he⟩,?_⟩
  intro i j hij hj
  change stripDigit (2/3) i≠stripDigit (2/3) j
  rw [show i=0 by omega,show j=1 by omega,hf,digit_zero (by norm_num) (by norm_num)]
  norm_num

theorem tune_one (h : σ∈Set.Icc (1/3:ℝ) (1/2)) :
    pivotSlope (twoThirds h) double 1=σ := by
  have hh := pivot_sq (twoThirds h) double (by decide : 0<1)
  have hp := (pivot_range (twoThirds h) double (by decide : 0<1)).1
  have hu : dilation (twoThirds h) double*contact double.both 1=σ^2 := by
    norm_num [dilation,twoThirds,priceScale,Profile.mass,double,contact,
      vertical,denom,horizontal,swing]
    ring
  have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans hu)
  exact he.resolve_right (by linarith only [hp,h.1])

theorem tune_cost (h : σ∈Set.Icc (1/3:ℝ) (1/2)) (N : ℕ) :
    budgetAt (twoThirds h) double 1 N=σ^2/9*(1+(pix N)^2) := by
  norm_num [budgetAt,paidFloor,priceScale,Profile.mass,Profile.offset,double,
    twoThirds,floorCost,denom]
  ring

theorem tuned_class (h : σ∈Set.Icc (1/3:ℝ) (1/2)) :
    periodClass (twoThirds h) double 1 2 (if σ=1/3 then 1 else 0) := by
  unfold periodClass
  rw [tune_one h]
  split
  next he => rw [he];norm_num [pivotRatio]
  next he =>
    have h₀ : 2<pivotRatio σ := (lt_div_iff₀ (by linarith only [h.2] :
      0<1-σ)).mpr (by linarith only [h.1.lt_of_ne (Ne.symm he)])
    have h₁ : pivotRatio σ≤3 := (div_le_iff₀ (by linarith only [h.2] :
      0<1-σ)).mpr (by linarith only [h.2])
    norm_num
    constructor <;> nlinarith only [h₀,h₁]

theorem tuned_online (hQ : tightTier s double k 1) (h : σ∈Set.Icc (1/3:ℝ) (1/2)) :
    Tendsto (perUnit (leastNames true s (twoThirds h) double k 1) id) atTop
      (𝓝 (multiplicity s*(if σ=1/3 then 6 else 4))) := by
  have hh := period_one hQ (two_thirds_period h) (tuned_class h)
  by_cases he : σ=1/3
  · norm_num [he] at hh ⊢
    exact hh
  norm_num [he] at hh ⊢
  exact hh

theorem tuned_terminal (hQ : tightTier s double k 1) (h : σ∈Set.Icc (1/3:ℝ) (1/2)) :
    Tendsto (perUnit (leastNames false s (twoThirds h) double k 1) id) atTop
      (𝓝 (multiplicity (coupled s double k 1)*density σ)) := by
  simpa only [tune_one] using terminal_limit (twoThirds h) hQ

theorem density_third : density (1/3)=2 := by
  have he : pivotRatio (1/3)=2 := by norm_num [pivotRatio]
  rw [density,he,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

end ResonantFamily

section ApproxIndex

variable {x : ℝ} {n i k q : ℕ}

/-- Denominator complexity of an arbitrary rational approximation. -/
def nearFraction (x : ℝ) (n i : ℕ) :=
  ∃ q : ℕ,0<q ∧ q≤2^i ∧ ∃ z : ℤ,|x-(z:ℝ)/q|≤4*pix n

theorem fraction_error (hq : 0<q) (x : ℝ) (z : ℤ) :
    |x-(z:ℝ)/q|=|(q:ℝ)*x-z|/q := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  have he : x-(z:ℝ)/q=((q:ℝ)*x-z)/q := by field_simp
  rw [he,abs_div,abs_of_pos hp]

theorem basic_fraction (x : ℝ) (h : n≤ i) : nearFraction x n i := by
  have hp : 0<(2:ℕ)^n := by positivity
  refine ⟨2^n,hp,pow_le_pow_right₀ (by decide) h,⌊(2:ℝ)^n*x⌋,?_⟩
  rw [fraction_error hp]
  push_cast
  have hh : |(2:ℝ)^n*x-⌊(2:ℝ)^n*x⌋|≤4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one ((2:ℝ)^n*x)]
  rw [pix,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right hh (by positivity)

def denominatorBits (x : ℝ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ i,nearFraction x n i from ⟨n,basic_fraction _ le_rfl⟩)

theorem fraction_hits (x : ℝ) (n : ℕ) : nearFraction x n (denominatorBits x n) := by
  classical
  exact Nat.find_spec (show ∃ i,nearFraction x n i from ⟨n,basic_fraction _ le_rfl⟩)

theorem fraction_le (h : nearFraction x n i) : denominatorBits x n≤ i := by
  classical
  exact Nat.find_min' (show ∃ i,nearFraction x n i from ⟨n,basic_fraction _ le_rfl⟩) h

theorem fraction_cap (x : ℝ) (n : ℕ) : denominatorBits x n≤n :=
  fraction_le (basic_fraction _ le_rfl)

theorem fraction_mono (x : ℝ) : Monotone (denominatorBits x) := by
  intro n m h
  obtain ⟨q,hq,hq',z,hz⟩ := fraction_hits x m
  exact fraction_le ⟨q,hq,hq',z,hz.trans
    (mul_le_mul_of_nonneg_left (pix_le h) (by norm_num))⟩

end ApproxIndex

section FractionBirth

variable {x : ℝ} {n i k : ℕ}

theorem reserve_fraction (hx : ¬∃ u : ℚ,(u:ℝ)=x) (h : n≤ i+recordLag x i) :
    denominatorBits x n≤ i := by
  by_cases hu : n≤ i
  · exact (fraction_cap x n).trans hu
  have hi : 0< i := by
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,record_zero] at h
    omega
  obtain ⟨k,hk,z,hz⟩ := record_hit hx hi
  let q := (2:ℕ)^i-2^k
  have hp : (2:ℕ)^k<2^i := pow_lt_pow_right₀ (by decide) hk
  have hq : 0<q := Nat.sub_pos_of_lt hp
  refine fraction_le ⟨q,hq,Nat.sub_le _ _,z,?_⟩
  have h₀ : (0:ℝ)<q := by exact_mod_cast hq
  have h₁ : (q:ℝ)=2^i-2^k := by unfold q;rw [Nat.cast_sub hp.le];push_cast;rfl
  have hw : (2:ℝ)^i≤2*q := by
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k+1≤ i from hk)
    rw [pow_succ] at he
    linarith only [he,h₁]
  rw [fraction_error hq,div_le_iff₀ h₀,h₁,sub_mul]
  refine hz.trans ?_
  have hh := (pix_shift i (recordLag x i)).symm.trans_le
    (mul_le_mul_of_nonneg_left (pix_le h) (by positivity))
  linarith only [hh,mul_le_mul_of_nonneg_right hw (pix_pos n).le,
    congrArg (fun a : ℝ => a*pix n) h₁]

theorem record_increment (hx : ¬∃ u : ℚ,(u:ℝ)=x) (n : ℕ) :
    recordSum (recordLag x) n+denominatorBits x (n+1)≤recordSum (recordLag x) (n+1) := by
  let b := denominatorBits x (n+1)
  have hh := Finset.sum_le_sum (s:=Finset.range (n+1))
    (f:=fun i => (n-i-recordLag x i)+(if i<b then 1 else 0))
    (g:=fun i => n+1-i-recordLag x i) (by
      intro i _
      split
      next hi =>
        have hf : i+recordLag x i<n+1 :=
          lt_of_not_ge (fun h => hi.not_ge (reserve_fraction hx h))
        omega
      omega)
  have hb : (Finset.range (n+1)).filter (fun i => i<b)=Finset.range b := by
    ext i
    have ht : b≤n+1 := fraction_cap _ _
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [Finset.sum_add_distrib,Finset.sum_boole,hb,Finset.card_range,Finset.sum_range_succ] at hh
  simpa only [tsub_self,zero_tsub,add_zero,b,recordSum,Nat.cast_id] using hh

end FractionBirth

section RationalJump

variable {x : ℝ} {i j q r n : ℕ} {u v : ℤ}

theorem fraction_separation (h₀ : 0<q) (h₁ : q≤2^i)
    (h₂ : 0<r) (h₃ : r≤2^j) (he : (u:ℝ)/q≠(v:ℝ)/r) :
    pix (i+j)≤ |(u:ℝ)/q-(v:ℝ)/r| := by
  have hq : (0:ℝ)<q := by exact_mod_cast h₀
  have hr : (0:ℝ)<r := by exact_mod_cast h₂
  have hn : u*r-v*q≠(0:ℤ) := by
    intro h
    apply he
    rw [div_eq_div_iff hq.ne' hr.ne']
    exact_mod_cast sub_eq_zero.mp h
  have hh : (1:ℝ)≤ |(u:ℝ)*r-v*q| := by exact_mod_cast Int.one_le_abs hn
  rw [mul_comm (v:ℝ)] at hh
  have hw : (q:ℝ)*r≤2^(i+j) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul h₁ h₃
  rw [div_sub_div _ _ hq.ne' hr.ne',abs_div,abs_of_pos (mul_pos hq hr)]
  exact (one_div_le_one_div_of_le (mul_pos hq hr) hw).trans
    (div_le_div_of_nonneg_right hh (mul_pos hq hr).le)

theorem jump_cost (h : denominatorBits x n<denominatorBits x (n+1)) :
    n≤denominatorBits x n+denominatorBits x (n+1)+3 := by
  let a:=denominatorBits x n
  let b:=denominatorBits x (n+1)
  obtain ⟨q,hq,hq',u,hu⟩ := fraction_hits x n
  obtain ⟨r,hr,hr',v,hv⟩ := fraction_hits x (n+1)
  have he : (u:ℝ)/q≠(v:ℝ)/r := fun hh => h.not_ge
    (fraction_le ⟨q,hq,hq',u,by rwa [hh]⟩)
  have hh := (fraction_separation hq hq' hr hr' he).trans (abs_sub_le _ x _)
  rw [abs_sub_comm _ x] at hh
  by_contra! hf
  have hp := pix_le (show a+b+4≤n by omega)
  rw [zoom_add] at hp
  have ht : pix (a+b)*pix 4≥pix n := by
    exact hp
  rw [show pix 4=1/16 by norm_num [pix]] at ht
  have hz := pix_le (Nat.le_succ n)
  change pix (a+b)≤_ at hh
  linarith only [hh,hu,hv,ht,hz,pix_pos n]

theorem fraction_grows (hx : ¬∃ u : ℚ,(u:ℝ)=x) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,B<denominatorBits x n := by
  have hh : ∀ᶠ n : ℕ in atTop,∀ q : Fin (2^B+1),0<q.val → ∀ z : ℤ,
      4*pix n< |x-(z:ℝ)/q.val| := by
    refine eventually_all.mpr ?_
    intro q
    by_cases hq : 0<q.val
    · have hp : (0:ℝ)<q.val := by exact_mod_cast hq
      have he : ¬∃ z : ℤ,(q.val:ℝ)*x=z := by
        rintro ⟨z,h⟩
        refine hx ⟨(z:ℚ)/q.val,?_⟩
        push_cast
        rw [div_eq_iff hp.ne',mul_comm]
        exact h.symm
      obtain ⟨δ,hδ,hz⟩ := integer_distance he
      obtain ⟨N,hN⟩ := pick_depth (div_pos hδ
        (show 0<4*(q.val:ℝ) by positivity))
      refine (eventually_ge_atTop N).mono ?_
      intro n hn _ z
      rw [fraction_error hq,lt_div_iff₀ hp]
      exact lt_of_lt_of_le (by
        linarith only [(lt_div_iff₀ (by positivity : 0<4*(q.val:ℝ))).mp
          ((pix_le hn).trans_lt hN)] : 4*pix n*q.val<δ) (hz z)
    exact Eventually.of_forall (fun _ h => (hq h).elim)
  refine hh.mono ?_
  intro n hn
  by_contra! he
  obtain ⟨q,hq,hq',z,hz⟩ := fraction_hits x n
  have hu := hq'.trans (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) he)
  exact (hn ⟨q,by omega⟩ hq z).not_ge hz

end RationalJump

section Peaks

variable {x : ℝ} {n m : ℕ}

theorem slope_break (hx : ¬∃ u : ℚ,(u:ℝ)=x) (B : ℕ) :
    ∃ n,denominatorBits x n≤B ∧ B<denominatorBits x (n+1) := by
  have h := (fraction_grows hx B).exists
  have hh := Nat.find_spec h
  have hc := fraction_cap x (Nat.find h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h≠0 by omega)
  exact ⟨n,not_lt.mp (Nat.find_min h (by omega : n<Nat.find h)),by rw [show n+1=Nat.find h from hn.symm];exact hh⟩

theorem peak_account (hx : ¬∃ u : ℚ,(u:ℝ)=x) (n : ℕ) :
    n*denominatorBits x n≤recordSum (recordLag x) n+
      denominatorBits x n*(denominatorBits x n+3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := fraction_mono x (Nat.le_succ n)
    have hr := record_increment hx n
    rcases hm.eq_or_lt with he|he
    · rw [←he] at hr ⊢
      nlinarith only [ih,hr]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le he.le
    have hu := Nat.mul_le_mul_left d (jump_cost he)
    rw [hd] at hr hu ⊢
    nlinarith only [hr,hu,ih]

theorem peak_propagate (hx : ¬∃ u : ℚ,(u:ℝ)=x) (h : n≤m) :
    m*denominatorBits x n≤recordSum (recordLag x) m+
      denominatorBits x n*(denominatorBits x n+3) := by
  induction m,h using Nat.le_induction with
  | base => exact peak_account hx _
  | succ m h ih =>
    nlinarith only [record_increment hx m,ih,fraction_mono x (Nat.le_succ_of_le h)]

/-- Every irrational pivot has infinitely many quadratic-cost resolutions. -/
theorem record_peak (hx : ¬∃ u : ℚ,(u:ℝ)=x) (B : ℕ) :
    ∃ b : ℕ,B<b ∧ b^2≤recordSum (recordLag x) (2*b+4) := by
  obtain ⟨n,hl,hr⟩ := slope_break hx B
  have hh := jump_cost (hl.trans_lt hr)
  let b := denominatorBits x (n+1)
  refine ⟨b,hr,?_⟩
  have hu := peak_propagate hx (show n+1≤2*b+4 by unfold b;omega)
  change (2*b+4)*b≤recordSum (recordLag x) (2*b+4)+b*(b+3) at hu
  nlinarith only [hu,Nat.zero_le b]

theorem record_maximum (L : ℕ → ℕ) (N : ℕ) :
    2*recordSum L N≤N*(N+1) := by
  have hh : recordSum L N≤∑ i∈Finset.range N,(N-i) :=
    Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
  rw [←Finset.sum_range_reflect] at hh
  have he : (∑ i∈Finset.range N,(N-(N-1-i)))=∑ i∈Finset.range N,(i+1) :=
    Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi;omega
  have hu : 2*(∑ i∈Finset.range N,(i+1))=N*(N+1) := by
    clear hh he
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith only [ih]
  rw [he] at hh
  exact (Nat.mul_le_mul_left _ hh).trans_eq hu

end Peaks

end Feedback

#print axioms Feedback.two_thirds_period
#print axioms Feedback.tune_one
#print axioms Feedback.tune_cost
#print axioms Feedback.tuned_class
#print axioms Feedback.tuned_online
#print axioms Feedback.tuned_terminal
#print axioms Feedback.density_third
#print axioms Feedback.fraction_error
#print axioms Feedback.basic_fraction
#print axioms Feedback.fraction_hits
#print axioms Feedback.fraction_le
#print axioms Feedback.fraction_cap
#print axioms Feedback.fraction_mono
#print axioms Feedback.reserve_fraction
#print axioms Feedback.record_increment
#print axioms Feedback.fraction_separation
#print axioms Feedback.jump_cost
#print axioms Feedback.fraction_grows
#print axioms Feedback.slope_break
#print axioms Feedback.peak_account
#print axioms Feedback.peak_propagate
#print axioms Feedback.record_peak
#print axioms Feedback.record_maximum
