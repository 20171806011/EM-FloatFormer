import TwoBarriers
import TwoBoundary
import TwoResolution

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Stress

variable {M : Type} {I : Panel M} {s e f : Bool} {R x h A a b : ℝ} {m : M} {N i : ℕ}

/-- An open annulus wider than the prescribed ratio cannot fit one input row. -/
def stressed (I : Panel M) (e : Bool) (x R lo hi : ℝ) :=
  ∀ σ : Bool, ∀ u v : ℝ, 0<u → lo≤u → v≤hi → R*u<v →
    ∀ m,holds I m e (radPt x σ u) → holds I m e (radPt x σ v) → False

theorem end_between [Fintype M] (hI : spans I s) (he : enabled s e)
    (h₀ : 0≤a) (h₁ : a<b) (h₂ : b≤1)
    (hb : ∀ m,holds I m e a → holds I m e b → False) :
    ∃ y ∈ Set.Ioo a b,y∈ends I e := by
  obtain ⟨m,hm,hl,hr⟩ := right_room hI he h₀ (h₁.trans_le h₂)
  exact ⟨_,⟨hr,lt_of_not_ge (fun hu =>
    hb _ ⟨hm,hl,hr.le⟩ ⟨hm,hl.trans h₁.le,hu⟩)⟩,end_present hm⟩

theorem stress_hit [Fintype M] (hI : spans I s) (he : enabled s e)
    (hl : h≤x) (hr : h≤1-x) (hR : 1≤R)
    (hs : stressed I e x R A h) : RingHits (ends I e) x R A h := by
  intro σ u v hu hw hv hk
  have h₀ : u<v := (le_mul_of_one_le_left hu.le hR).trans_lt hk
  have hb := hs σ u v hu hw hv hk
  cases σ
  · simp only [radPt,sg,Bool.false_eq_true,ite_false,neg_one_mul] at hb ⊢
    obtain ⟨y,⟨h₁,h₂⟩,h₃⟩ := end_between hI he (a:=x+-v) (b:=x+-u)
      (by linarith only [hl,hv]) (by linarith only [h₀]) (by linarith only [h₀,hv,hr,hu])
      (fun m h₁ h₂ => hb m h₂ h₁)
    exact ⟨x-y,⟨by linarith only [h₂],by linarith only [h₁]⟩,by simpa using h₃⟩
  simp only [radPt,sg,ite_true,one_mul] at hb ⊢
  obtain ⟨y,⟨h₁,h₂⟩,h₃⟩ := end_between hI he (a:=x+u) (b:=x+v)
    (by linarith only [hl,hu,h₀,hv]) (by linarith only [h₀]) (by linarith only [hv,hr]) hb
  exact ⟨y-x,⟨by linarith only [h₁],by linarith only [h₂]⟩,by simpa using h₃⟩

theorem pull_radius (hI : stable I s) (he : enabled s e)
    (hc : i=0 → f=e) (σ : Bool)
    (ha : holds I m f (radPt (stripDigit x i) σ a))
    (hb : holds I m f (radPt (stripDigit x i) σ b)) :
    ∃ n,holds I n e (radPt (stripDigit x 0) σ (a*pix i)) ∧
      holds I n e (radPt (stripDigit x 0) σ (b*pix i)) := by
  induction i generalizing m f a b with
  | zero =>
    rw [hc rfl] at ha hb
    simp only [pix,pow_zero,div_one,mul_one]
    exact ⟨m,ha,hb⟩
  | succ i ih =>
    obtain ⟨l,hl,_⟩ := step_preimage (digit_bounds x i).1 (digit_bounds x i).2
    obtain ⟨n,hn⟩ := hI m (l,e)
    have hh {y : ℝ} (h : holds I m f (radPt (stripDigit x (i+1)) σ y)) :
        holds I n e (radPt (stripDigit x i) σ (y/2)) := by
      have he' := forward_holds hn h
      simp only [valid_method he,←strip_twice] at he'
      have hj : step (radPt (twice (stripDigit x i)) σ y) l=
          radPt (stripDigit x i) σ (y/2) := by
        unfold step at hl
        unfold step radPt
        linarith only [hl]
      rwa [hj] at he'
    have hj (t : ℝ) : t*pix (i+1)=t/2*pix i := by
      rw [zoom_add];norm_num [pix];ring
    rw [hj,hj]
    exact ih (fun _ => rfl) (hh ha) (hh hb)

theorem stress_orbit [Fintype M] (hI : spans I s) (ht : stable I s)
    (he : enabled s e) (hf : enabled s f) (hx : 0≤x) (hx' : x<1)
    (hR : 1≤R) (hs : stressed I e x R (A*pix N) h) :
    orbitRings (ends I f) x R A h N := by
  intro i hi hi' t hh hl hr
  apply stress_hit hI hf hl hr hR
  intro σ u v hu hw hv hk m h₀ h₁
  obtain ⟨n,hn,hn'⟩ := pull_radius ht he (fun h => (hi.ne' h).elim) σ h₀ h₁
  rw [digit_zero hx hx'] at hn hn'
  have hp := pix_pos i
  have h₂ : A*pix N≤u*pix i := by
    rw [show pix N=pix (N-i)*pix i by rw [←zoom_add,Nat.sub_add_cancel hi'.le],←mul_assoc]
    exact mul_le_mul_of_nonneg_right hw hp.le
  have hv' : 0<v := (mul_pos (zero_lt_one.trans_le hR) hu).trans hk
  have h₃ := (mul_le_of_le_one_right hv'.le (pix_zero i)).trans (hv.trans hh)
  exact hs σ _ _ (mul_pos hu hp) h₂ h₃ (by rw [←mul_assoc];exact mul_lt_mul_of_pos_right hk hp) n hn hn'

end Stress

section PivotModel

variable {P : Model} {d : Profile} {n N : ℕ} {x t : ℝ}

/-- Cost at effective resolution 2^(-N). -/
def budgetAt (P : Model) (d : Profile) (n N : ℕ) :=
  paidFloor P d n+priceScale P d*(pix N)^2

def dilation (P : Model) (d : Profile) := 4*priceScale P d/P.c^2
def pivotSlope (P : Model) (d : Profile) (n : ℕ) :=
  √(dilation P d*contact d.both n)
def pivotRatio (t : ℝ) := (1+t)/(1-t)

theorem dilation_range (P : Model) (d : Profile) :
    0<dilation P d ∧ dilation P d≤1/4 := by
  have hh := sq_pos_of_pos (pivot_pos P)
  exact ⟨div_pos (mul_pos (by norm_num) (price_pos _ _)) hh,
    (div_le_iff₀ hh).mpr (by linarith only [price_small P d])⟩

theorem pivot_sq (P : Model) (d : Profile) (hn : 0<n) :
    (pivotSlope P d n)^2=dilation P d*contact d.both n :=
  Real.sq_sqrt (mul_pos (dilation_range P d).1 (contact_pos _ hn)).le

theorem pivot_range (P : Model) (d : Profile) (hn : 0<n) :
    0<pivotSlope P d n ∧ pivotSlope P d n≤1/2 := by
  have h := Real.sqrt_pos.mpr (mul_pos (dilation_range P d).1 (contact_pos d.both hn))
  refine ⟨h,?_⟩
  have hh := mul_le_of_le_one_right (dilation_range P d).1.le (cap_contact d.both hn)
  nlinarith only [pivot_sq P d hn,hh,(dilation_range P d).2]

theorem opening_large (ht : 0<t) (hu : t<1) : 1<pivotRatio t := by
  rw [pivotRatio,lt_div_iff₀ (by linarith only [hu])]
  linarith only [ht]

theorem opening_order (ht : t<1) {u v : ℝ} :
    pivotRatio t*u<v ↔ t*(u+v)<v-u := by
  rw [pivotRatio,div_mul_eq_mul_div,div_lt_iff₀ (by linarith only [ht])]
  constructor <;> intro h <;> linarith only [h]

theorem budget_ceiling (P : Model) (d : Profile) (n N : ℕ) :
    ceilingAt P d (budgetAt P d n N)=floorCost d.both n+(pix N)^2 := by
  rw [ceilingAt,div_eq_iff (price_pos P d).ne',budgetAt,paidFloor]
  ring

theorem budget_small (P : Model) (d : Profile) (hn : 0<n) (N : ℕ) :
    budgetAt P d n N<d.offset+1/2 := by
  have hh := mul_le_of_le_one_right (price_pos P d).le
    (show (pix N)^2≤1 by nlinarith only [pix_pos N,pix_zero N])
  unfold budgetAt
  linarith only [hh,price_cap P d,floor_cap P d hn]

theorem budget_above (P : Model) (d : Profile) (n N : ℕ) :
    paidFloor P d n<budgetAt P d n N :=
  lt_add_of_pos_right _ (mul_pos (price_pos P d) (sq_pos_of_pos (pix_pos N)))

theorem budget_reaches {C : ℝ} (hc : paidFloor P d n<C) :
    ∃ N₀ : ℕ,∀ N≥N₀,budgetAt P d n N<C := by
  obtain ⟨N₀,h₀⟩ := pick_depth (sub_pos.mpr hc)
  refine ⟨N₀,fun N hN => ?_⟩
  have hp := pix_pos N
  have h₁ := mul_le_of_le_one_left (sq_nonneg (pix N))
    (show priceScale P d≤1 by linarith only [price_cap P d])
  have h₂ := mul_le_of_le_one_right hp.le (pix_zero N)
  unfold budgetAt
  linarith only [h₁,h₂,(pix_le hN).trans_lt h₀]

end PivotModel

section SupportCharge

variable {M K : Type} {I : Panel M} {s e : Bool} {B : Book M K} {m : M}
  {P : Model} {d : Profile} {n N : ℕ} {x v r : ℝ}

def drift (n : ℕ) := 2*(n:ℝ)+1

theorem drift_pos (n : ℕ) : 0<drift n := by unfold drift;positivity

theorem drift_upper (h : (v-contact d.both n)^2≤
    2*n*(ceilingAt P d (budgetAt P d n N)-floorCost d.both n)) :
    v≤contact d.both n+drift n*pix N := by
  rw [budget_ceiling,add_sub_cancel_left] at h
  have hp := pix_pos N
  have hw : 2*(n:ℝ)≤(drift n)^2 := by
    unfold drift
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hu : (v-contact d.both n)^2≤(drift n*pix N)^2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  have hh := (le_abs_self _).trans (sq_le_sq.mp hu)
  rw [abs_of_pos (mul_pos (drift_pos n) hp)] at hh
  linarith only [hh]

theorem supported [Fintype M] (h : spans I s)
    (hv : valid I B P d (budgetAt P d n N)) (he : enabled s e)
    (hn : 0<n) (hk : billWidth I B d e≤n) (hm : holds I m e x) :
    floorCost d.both n-2*n*(pix N)^2-
      2*(contact d.both n+drift n*pix N)*(1-P.shape x)≤realized P d B m x := by
  have hs := rack_sweep h hv he
  have hA := rack_same (d:=d) B h he
  have hB := (rack_size B d h he).trans hk
  have hh := drift_upper (cover_contact hn hs hA hB).2
  have hx := (shape_range P (holds_in hv hm)).2
  have hu := cover_support hn hs hA hB (actual_mem B h he hm.1 (d.lane false))
    (actual_mem B h he hm.1 (d.lane true)) hx hh
  rw [budget_ceiling,add_sub_cancel_left] at hu
  exact hu

theorem charge_radius [Fintype M] (h : spans I s)
    (hv : valid I B P d (budgetAt P d n N)) (he : enabled s e)
    (hn : 0<n) (hk : billWidth I B d e≤n) (hm : holds I m e x)
    (hr : (x-P.c)^2=r^2) :
    ((B.start m).val-x)^2≤(pivotSlope P d n)^2*r^2+
      drift n*pix N*(priceScale P d*pix N+dilation P d*r^2) := by
  have hh := supported h hv he hn hk hm
  have hj := (lens_price P d B m x e).trans (holds_pay hv hm)
  rw [Model.shape,hr] at hh
  rw [budgetAt,paidFloor] at hj
  rw [pivot_sq P d hn,dilation]
  unfold drift at *
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hj,mul_le_mul_of_nonneg_left hh (price_pos P d).le]

theorem charge_scale [Fintype M] (h : spans I s)
    (hv : valid I B P d (budgetAt P d n N)) (he : enabled s e)
    (hn : 0<n) (hk : billWidth I B d e≤n) (hm : holds I m e x)
    (hr : (x-P.c)^2=r^2) (hl : pix N≤r) (hu : r≤1) :
    ((B.start m).val-x)^2≤(pivotSlope P d n)^2*r^2+drift n*pix N*r := by
  refine (charge_radius h hv he hn hk hm hr).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (mul_pos (drift_pos n) (pix_pos _)).le) _)
  have hp := pix_pos N
  have h₀ := mul_le_mul (price_cap P d) hl hp.le (by norm_num)
  have h₁ := mul_le_mul (dilation_range P d).2
    (show r^2≤r by nlinarith only [hp,hl,hu]) (sq_nonneg _) (by norm_num)
  linarith only [h₀,h₁,hp,hl]

end SupportCharge

section PressurePrice

variable {M K : Type} [Fintype M] {I : Panel M} {s e : Bool} {B : Book M K} {m : M}
  {P : Model} {d : Profile} {n N : ℕ} {x t r : ℝ}

def barScale (P : Model) (d : Profile) (n : ℕ) (t : ℝ) :=
  1+drift n/(t^2-(pivotSlope P d n)^2)

theorem price_window (h : spans I s) (hv : valid I B P d (budgetAt P d n N))
    (he : enabled s e) (hn : 0<n) (hk : billWidth I B d e≤n)
    (ht : pivotSlope P d n<t) (σ : Bool)
    (hm : holds I m e (radPt P.c σ r))
    (hl : barScale P d n t*pix N≤r) (hu : r≤1) :
    |(B.start m).val-radPt P.c σ r|≤t*r := by
  have h₀ := (pivot_range P d hn).1
  have hδ : 0<t^2-(pivotSlope P d n)^2 := by nlinarith only [h₀,ht]
  have hp := pix_pos N
  have hr : pix N≤r := by
    unfold barScale at hl
    have hz := mul_pos (div_pos (drift_pos n) hδ) hp
    linarith only [hl,hz]
  have hh := charge_scale h hv he hn hk hm (by
    rw [radPt,add_sub_cancel_left,mul_pow,sg_sq,one_mul]) hr hu
  have h₁ : drift n*pix N≤(t^2-(pivotSlope P d n)^2)*r := by
    unfold barScale at hl
    rw [add_mul,one_mul,div_mul_eq_mul_div] at hl
    have hz := (div_le_iff₀ hδ).mp (show drift n*pix N/(t^2-(pivotSlope P d n)^2)≤r
      by linarith only [hp,hl])
    rwa [mul_comm (t^2-_)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (hp.le.trans hr)
  have h₃ : ((B.start m).val-radPt P.c σ r)^2≤(t*r)^2 := by linarith only [hh,h₂]
  exact (sq_le_sq.mp h₃).trans_eq (abs_of_pos (mul_pos (h₀.trans ht) (hp.trans_le hr)))

theorem price_stress (h : spans I s) (hv : valid I B P d (budgetAt P d n N))
    (he : enabled s e) (hn : 0<n) (hk : billWidth I B d e≤n)
    (ht : pivotSlope P d n<t) (hu : t<1) :
    stressed I e P.c (pivotRatio t) (barScale P d n t*pix N) (1-P.c) := by
  intro σ u v hu' hw hv' hk' m hm hm'
  have hR := opening_large ((pivot_range P d hn).1.trans ht) hu
  have hc : u<v := (le_mul_of_one_le_left hu'.le hR.le).trans_lt hk'
  have h₀ := price_window h hv he hn hk ht σ hm hw
    (by linarith only [hc,hv',P.left])
  have h₁ := price_window h hv he hn hk ht σ hm' (hw.trans hc.le)
    (by linarith only [hv',P.left])
  have h₂ := (opening_order hu).mp hk'
  have h₃ := abs_le.mp h₀
  have h₄ := abs_le.mp h₁
  cases σ <;> simp only [radPt,sg,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul]
    at h₃ h₄ <;> linarith only [h₂,h₃,h₄]

end PressurePrice

section TierModel

variable {M K L : Type} [Fintype M] [Fintype K] [Fintype L]
    {P : Model} {d : Profile} {s online e : Bool} {n N k m : ℕ} {C : ℝ}
    {B : Book M K} {I : Panel M}

def lateQuota (d : Profile) : ℕ := if d.both then 4 else 3

def hitsBudget (online s : Bool) (P : Model) (d : Profile) (m k : ℕ) (C : ℝ) :=
  ∃ (M K L : Type) (_ : Fintype M) (_ : Fintype K) (_ : Fintype L)
    (D : Device M K L),Fintype.card M≤m ∧ Fintype.card K≤k ∧
    Fintype.card L≤lateQuota d ∧ serves online s P C D

omit [Fintype M] [Fintype K] in
theorem pick_side (D : Device M K L) (hl : Fintype.card L≤lateQuota d) :
    ∃ z,compatible D ⟨d.both,z⟩ := by
  by_cases hh : d.both=true
  · exact ⟨true,Or.inl hh⟩
  simp [lateQuota,hh] at hl
  obtain ⟨z,hz⟩ := not_full D (by omega)
  exact ⟨z,Or.inr hz⟩

theorem hit_panel (h : hitsBudget online s P d m k C) (hc : C<31) :
    ∃ (M K : Type) (_ : Fintype M) (_ : Fintype K) (I : Panel M) (B : Book M K) (z : Bool),
      Fintype.card M≤m ∧ Fintype.card K≤k ∧ certified online s P C ⟨d.both,z⟩ I B := by
  obtain ⟨M,K,L,iM,iK,iL,D,hm,hk,hl,hh⟩ := h
  obtain ⟨z,hz⟩ := pick_side D hl
  obtain ⟨I,hI⟩ := build_certificate hh hz hc
  exact ⟨M,K,iM,iK,I,extract D,z,hm,hk,hI⟩

theorem hit_floor (h : hitsBudget online s P d m k C) (hn : 0<n)
    (hk : k<tier s d (n+1)) : paidFloor P d n≤C := by
  obtain ⟨M,K,L,iM,iK,iL,D,_,hk',hl,hh⟩ := h
  obtain ⟨z,hz⟩ := pick_side D hl
  exact device_floor (d:=⟨d.both,z⟩) hh hz hn (hk'.trans_lt hk)

theorem hit_scale (h : hitsBudget online s P d m k (budgetAt P d n N))
    (hn : 0<n) :
    ∃ (M K : Type) (_ : Fintype M) (_ : Fintype K) (I : Panel M) (B : Book M K) (z : Bool),
      Fintype.card M≤m ∧ Fintype.card K≤k ∧
      certified online s P (budgetAt P d n N) ⟨d.both,z⟩ I B :=
  hit_panel h (by linarith only [budget_small P d hn N,offset_le d])

/-- In split mode a spare tag can raise one quota by one. -/
def coupled (s : Bool) (d : Profile) (k n : ℕ) : Bool :=
  s && decide (k≤tier s d n)

theorem quota_reached (P : Model) (d : Profile) (hn : 0<n) :
    ∃ T : ℕ,∀ N≥T,∀ i : ℕ,0< i → paidFloor P d i≤budgetAt P d n N → n≤ i := by
  by_cases h : n=1
  · exact ⟨0,fun _ _ _ hi _ => h.symm ▸ hi⟩
  have h₀ : 0<n-1 := by omega
  have h₁ := floor_drops P d h₀
  rw [Nat.sub_add_cancel hn] at h₁
  obtain ⟨T,hT⟩ := budget_reaches h₁
  refine ⟨T,fun N hN i hi he => ?_⟩
  by_contra! hh
  exact (hT N hN).not_ge ((floor_order P d hi (show i≤n-1 by omega)).trans he)

theorem spend_quota (h : spans I s) (hv : valid I B P d (budgetAt P d n N))
    (hn : 0<n) (hk : Fintype.card K<tier s d (n+1)) :
    ∃ e,enabled s e ∧ billWidth I B d e≤n :=
  tier_room ((same_capacity h hv (budget_small P d hn N)).trans_lt hk)

theorem quota_all (h : spans I s) (hv : valid I B P d (budgetAt P d n N))
    (hn : 0<n) (hk : Fintype.card K≤tier s d n)
    (hN : ∀ i : ℕ,0< i → paidFloor P d i≤budgetAt P d n N → n≤ i)
    (he : enabled s e) : billWidth I B d e=n :=
  exhaust h hv (budget_small P d hn N) hk
    (fun _ he' => hN _ (bill_positive B d h he') (quota_floor h hv he' le_rfl)) he

omit [Fintype K] in
theorem budget_rows (hv : valid I B P d (budgetAt P d n N)) (hn : 0<n) :
    (rows I false).card+(rows I true).card≤Fintype.card M :=
  row_cap hv (by linarith only [budget_small P d hn N,(mass_pos d).2.2])

end TierModel

section RadialLower

variable {M : Type} [Fintype M] {I : Panel M} {P : Model} {d : Profile}
    {s b online : Bool} {n k m Q a j q : ℕ} {t : ℝ}

theorem price_copies (hc : (rows I false).card+(rows I true).card≤m)
    (h : ∃ e, Q≤a*(ends I e).card+j)
    (h' : b=true → ∀ e,Q≤a*(ends I e).card+j) :
    copies b Q≤a*m+2*j := by
  cases b
  · obtain ⟨e,h⟩ := h
    have hu : (rows I e).card≤m := by cases e <;> omega
    have hh := Nat.mul_le_mul_left a ((ends_cap I e).trans hu)
    change Q≤_
    omega
  have h₀ := h' rfl false
  have h₁ := h' rfl true
  have hh := Nat.mul_le_mul_left a ((Nat.add_le_add (ends_cap I false) (ends_cap I true)).trans hc)
  rw [Nat.mul_add] at hh
  change 2*Q≤_
  omega

theorem priced_terminal (P : Model) (ht : pivotSlope P d n<t) (hu : t<1)
    (hQ : tightTier s d k n) (hq : 0<q) (ha : 0<a)
    (hg : pivotRatio t<radBase q^a) :
    ∃ J : ℕ,∀ N m : ℕ,hitsBudget online s P d m k (budgetAt P d n N) →
      copies (coupled s d k n) (2*q*N)≤a*m+J := by
  have hn := hQ.1
  have hR := opening_large ((pivot_range P d hn).1.trans ht) hu
  obtain ⟨J,hJ⟩ := terminal_ring (barScale P d n t) P.c (sub_pos.mpr P.right) hq ha hR hg
  obtain ⟨T,hT⟩ := quota_reached P d hn
  refine ⟨2*J+2*(2*q*T),fun N m h => ?_⟩
  by_cases hN : N<T
  · have hh := Nat.mul_le_mul_left (2*q) hN.le
    unfold copies
    split <;> omega
  obtain ⟨M,K,iM,iK,I,B,z,hm,hk,hI,_,hv⟩ := hit_scale h hn
  let g : Profile := ⟨d.both,z⟩
  have hp (e : Bool) (he : enabled s e) (hc : billWidth I B g e≤n) :
      2*q*N≤a*(ends I e).card+J := by
    have hs := price_stress (d:=g) hI hv he hn hc ht hu
    exact hJ _ _ (stress_hit hI he (by linarith only [P.left]) le_rfl hR.le hs)
  refine le_trans (price_copies (j:=J) (a:=a) ((budget_rows (d:=g) hv hn).trans hm) ?_ ?_) ?_
  · obtain ⟨e,he,hc⟩ := spend_quota (d:=g) hI hv hn (hk.trans_lt hQ.2.2)
    exact ⟨e,hp e he hc⟩
  · intro hb e
    obtain ⟨hs,hk'⟩ := (show s=true ∧ k≤tier s d n from by simpa [coupled] using hb)
    have he : enabled s e := Or.inl hs
    exact hp e he (quota_all (d:=g) hI hv hn (hk.trans hk') (hT N (by omega)) he).le
  omega

theorem priced_online (P : Model) (hx : ¬∃ u : ℚ, (u:ℝ)=P.c)
    (ht : pivotSlope P d n<t) (hu : t<1) (hQ : tightTier s d k n)
    (hq : 0<q) (ha : 0<a) (hg : pivotRatio t<radBase q^a) :
    ∃ J : ℕ,∀ N m : ℕ,hitsBudget true s P d m k (budgetAt P d n N) →
      copies s (2*q*recordSum (recordLag P.c) N)≤a*m+J*N := by
  have hn := hQ.1
  have hR := opening_large ((pivot_range P d hn).1.trans ht) hu
  obtain ⟨J,hJ⟩ := multi_record_lower hx (barScale P d n t) (sub_pos.mpr P.right) hq ha hR hg
  refine ⟨2*J,fun N m h => ?_⟩
  obtain ⟨M,K,iM,iK,I,B,z,hm,hk,hI,hF,hv⟩ := hit_scale h hn
  let g : Profile := ⟨d.both,z⟩
  obtain ⟨e,he,hc⟩ := spend_quota (d:=g) hI hv hn (hk.trans_lt hQ.2.2)
  have hs := price_stress (d:=g) hI hv he hn hc ht hu
  have hp (f : Bool) (hf : enabled s f) :=
    hJ N _ (stress_orbit hI (hF rfl) he hf (pivot_pos P).le P.right hR.le hs)
  rw [mul_assoc 2 J]
  exact price_copies ((budget_rows (d:=g) hv hn).trans hm) ⟨_,hp _ he⟩
    (fun hs f => hp f (Or.inl hs))

end RadialLower

end Feedback

#print axioms Feedback.end_between
#print axioms Feedback.stress_hit
#print axioms Feedback.pull_radius
#print axioms Feedback.stress_orbit
#print axioms Feedback.dilation_range
#print axioms Feedback.pivot_sq
#print axioms Feedback.pivot_range
#print axioms Feedback.opening_large
#print axioms Feedback.opening_order
#print axioms Feedback.budget_ceiling
#print axioms Feedback.budget_small
#print axioms Feedback.budget_above
#print axioms Feedback.budget_reaches
#print axioms Feedback.drift_pos
#print axioms Feedback.drift_upper
#print axioms Feedback.supported
#print axioms Feedback.charge_radius
#print axioms Feedback.charge_scale
#print axioms Feedback.price_window
#print axioms Feedback.price_stress
#print axioms Feedback.pick_side
#print axioms Feedback.hit_panel
#print axioms Feedback.hit_floor
#print axioms Feedback.hit_scale
#print axioms Feedback.quota_reached
#print axioms Feedback.spend_quota
#print axioms Feedback.quota_all
#print axioms Feedback.budget_rows
#print axioms Feedback.price_copies
#print axioms Feedback.priced_terminal
#print axioms Feedback.priced_online
