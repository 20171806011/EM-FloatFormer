import SmoothClock

namespace Q2PhaseClock
open Set MeasureTheory intervalIntegral

structure Clock where
  stamp : ℝ → ℝ
  speed : ℝ → ℝ

def Certified (X : Clock) (K lo hi : ℝ) : Prop :=
  (∀ u, HasDerivAt X.stamp (X.speed u) u) ∧
  (∀ u, lo≤X.speed u ∧ X.speed u≤hi) ∧
  (∀ u v, |X.speed u-X.speed v|≤K*|u-v|)

theorem timestamp_taylor (X : Clock) (K lo hi u : ℝ) (h : Certified X K lo hi) :
    |X.stamp u-X.stamp 0-X.speed 0*u|≤K*u^2/2 := by
  have vcont : Continuous X.speed := by
    rw [Metric.continuous_iff]
    intro a e ep
    refine ⟨e/(|K|+1),by positivity,?_⟩
    intro b D
    rw [Real.dist_eq] at D ⊢
    have k : K*|b-a|≤(|K|+1)*|b-a| :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (abs_nonneg _)
    have q := (lt_div_iff₀ (show 0 < |K|+1 by positivity)).mp D
    have S := h.2.2 b a
    nlinarith
  have t := Taylor_from_clock_speed X.speed K u vcont
    (fun y _ => by simpa using h.2.2 y 0)
  rw [integral_eq_sub_of_hasDerivAt (fun a _ => h.1 a) (vcont.intervalIntegrable 0 u)] at t
  exact t

noncomputable def supportedWidth (r lo hi : ℝ) : ℝ := min r ((hi-lo)/2)

theorem decode_two_stamps (X : Clock) (K lo hi eta h yp ym : ℝ) (hX : Certified X K lo hi)
    (hh : 0<h) (hp : |yp-X.stamp h|≤eta) (hm : |ym-X.stamp (-h)|≤eta) :
    |(yp-ym)/(2*h)-X.speed 0|≤secRisk K eta h := by
  let bp := X.stamp h-X.stamp 0-X.speed 0*h
  let bm := X.stamp (-h)-X.stamp 0+X.speed 0*h
  let ep := yp-X.stamp h
  let em := ym-X.stamp (-h)
  have b1 : |bp|≤K*h^2/2 := timestamp_taylor X K lo hi h hX
  have b2 : |bm|≤K*h^2/2 := by
    simpa only [bm,mul_neg,sub_neg_eq_add,neg_sq] using timestamp_taylor X K lo hi (-h) hX
  have w := symmetric_estimate_bound K eta h (X.speed 0) bp bm ep em hh b1 b2 hp hm
  have e : (X.speed 0*h+bp+ep)-(-X.speed 0*h+bm+em)=yp-ym := by
    dsimp [bp,bm,ep,em]; ring
  rwa [e] at w

theorem clipped_inverse_decoder (lo hi r c s : ℝ) (hl : 0<lo) (hr : 0≤r) (hprior : lo≤s ∧ s≤hi)
    (hc : |c-s|≤r) :
    let a := max lo (c-r)
    let b := min hi (c+r)
    let q := supportedWidth r lo hi
    |1/s-(1/a+1/b)/2|≤q/(lo*(lo+2*q)) := by
  dsimp only
  have e := abs_le.mp hc
  have l : max lo (c-r)≤s := max_le hprior.1 (by linarith [e.2])
  have u : s≤min hi (c+r) := le_min hprior.2 (by linarith [e.1])
  have bb : min hi (c+r)-max lo (c-r)≤2*supportedWidth r lo hi := by
    have b1 : min hi (c+r)-max lo (c-r)≤2*r := by
      linarith [min_le_right hi (c+r),le_max_right lo (c-r)]
    have b2 : min hi (c+r)-max lo (c-r)≤2*((hi-lo)/2) := by
      linarith [min_le_left hi (c+r),le_max_left lo (c-r)]
    unfold supportedWidth
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min b1 b2
  exact reciprocal_midpoint_amplitude _ _ _ _ _ hl (le_max_left _ _) ⟨l,u⟩
    (le_min hr (by linarith [hprior.1,hprior.2])) bb

/-- Both clocks satisfy the same pointwise speed guard and produce the *same*
calibrated report at every queryable index. The old private phase bytes can be
realized under either chart as explained in the observation model. -/
theorem pair_against_entire_timestamp_oracle (K eta L lo hi : ℝ)
    (hK : 0<K) (he : 0<eta) (hL : 0<L) (_hl : 0<lo) (hih : lo≤hi) :
    let r := secRisk K eta (optH K eta L)
    let w := supportedWidth r lo hi
    ∃ A B : Clock, Certified A K lo hi ∧ Certified B K lo hi ∧
      A.speed 0=lo ∧ B.speed 0=lo+2*w ∧
      (∀ x, |x|≤L → |A.stamp x-(lo+w)*x|≤eta ∧ |B.stamp x-(lo+w)*x|≤eta) := by
  dsimp only
  let h := optH K eta L
  let r := secRisk K eta h
  let w := supportedWidth r lo hi
  have p := extremizer_parameters K eta L hK he hL
  change 0<h ∧ h≤L ∧ K*h≤r ∧ r*h-K*h^2/2=eta ∧ (h=L ∨ r=K*h) at p
  obtain ⟨hh,_,ht,ha,hb⟩ := p
  have hr : 0<r := (mul_pos hK hh).trans_le ht
  have hw : 0≤w := le_min hr.le (by linarith)
  have hlw : lo+2*w≤hi := by
    have q : w≤(hi-lo)/2 := min_le_right _ _
    linarith
  let z := w/r
  have hz : 0≤z := div_nonneg hw hr.le
  have h1 : z≤1 := (div_le_one₀ hr).mpr (min_le_left _ _)
  have zr : z*r=w := div_mul_cancel₀ _ hr.ne'
  let c := lo+w
  let A : Clock := ⟨fun x => c*x-z*timeBump K r x,fun x => c-z*velocityBump K r x⟩
  let B : Clock := ⟨fun x => c*x+z*timeBump K r x,fun x => c+z*velocityBump K r x⟩
  have access (x : ℝ) : 0≤z*velocityBump K r x ∧ z*velocityBump K r x≤w := by
    have p := velocity_bounds K r x hK.le hr.le
    exact ⟨mul_nonneg hz p.1,(mul_le_mul_of_nonneg_left p.2 hz).trans_eq zr⟩
  have lip (x y : ℝ) : |z*(velocityBump K r x-velocityBump K r y)|≤K*|x-y| := by
    rw [abs_mul,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left (velocity_lipschitz K r x y hK.le) hz).trans
      (mul_le_of_le_one_left (mul_nonneg hK.le (abs_nonneg _)) h1)
  have sA : Certified A K lo hi := by
    unfold Certified
    refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_⟩
    · simpa only [A,Pi.sub_def,id_eq,mul_one] using ((hasDerivAt_id x).const_mul c).sub ((timeBump_derivative K r x).const_mul z)
    · change lo≤c-z*velocityBump K r x ∧ c-z*velocityBump K r x≤hi
      exact ⟨by linarith [(access x).2],by linarith [(access x).1,hw,hlw]⟩
    · simp only [A]
      have eq : c-z*velocityBump K r x-(c-z*velocityBump K r y) = -(z*(velocityBump K r x-velocityBump K r y)) := by ring
      rw [eq,abs_neg]
      exact lip x y
  have sB : Certified B K lo hi := by
    unfold Certified
    refine ⟨fun x => ?_,fun x => ?_,fun x y => ?_⟩
    · simpa only [B,Pi.add_def,id_eq,mul_one] using ((hasDerivAt_id x).const_mul c).add ((timeBump_derivative K r x).const_mul z)
    · change lo≤c+z*velocityBump K r x ∧ c+z*velocityBump K r x≤hi
      exact ⟨by linarith [(access x).1,hw],by linarith [(access x).2,hlw]⟩
    · simp only [B]
      have eq : c+z*velocityBump K r x-(c+z*velocityBump K r y) = z*(velocityBump K r x-velocityBump K r y) := by ring
      rw [eq]
      exact lip x y
  refine ⟨A,B,sA,sB,?_,?_,?_⟩
  · simp only [A,velocityBump,abs_zero,mul_zero,sub_zero,max_eq_right hr.le,zr,c,add_sub_cancel_right]
  · simp only [B,velocityBump,abs_zero,mul_zero,sub_zero,max_eq_right hr.le,zr,c]
    ring
  · intro x hX
    have vv := bump_matches_all_timestamps K r h L eta x hK.le hh.le ht ha hb hX
    have pp : |z*timeBump K r x|≤eta := by
      rw [abs_mul,abs_of_nonneg hz]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans vv
    constructor
    · have eq : A.stamp x-c*x=-(z*timeBump K r x) := by simp [A]
      change |A.stamp x-c*x|≤eta
      rwa [eq,abs_neg]
    · change |B.stamp x-c*x|≤eta
      have eq : B.stamp x-c*x=z*timeBump K r x := by simp [B]
      rwa [eq]

/-- Same common reporter works on the complete deterministic adaptive path. -/
def path (choose : List ℝ→ℝ) (answer : ℝ→ℝ) (past : List ℝ) : ℕ→List ℝ
  | 0 => past
  | n+1 => let obs := path choose answer past n; obs ++ [answer (choose obs)]

theorem same_oracle_path (choose : List ℝ→ℝ) (P Q : ℝ→ℝ) (past : List ℝ)
    (h : ∀ x, P x=Q x) (n : ℕ) : path choose P past n=path choose Q past n := by
  exact congrArg (fun f => path choose f past n) (funext h)

#print axioms timestamp_taylor
#print axioms decode_two_stamps
#print axioms clipped_inverse_decoder
#print axioms pair_against_entire_timestamp_oracle
#print axioms same_oracle_path
end Q2PhaseClock
