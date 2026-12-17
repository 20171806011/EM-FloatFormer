import TwoFogDual

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RateChart

def rateParam (x : Action) := (2+x.val)/10

def rateDen (x : Action) := 1-rateParam x^2

def reliability (x : Action) := 8*rateParam x/(3*rateDen x)

def rateAmp (x : Action) := 4*(1+rateParam x^2)/rateDen x

theorem rate_param (x : Action) : 1/5≤rateParam x ∧ rateParam x≤3/10 := by
  unfold rateParam
  constructor <;> linarith only [x.property.1,x.property.2]

theorem rate_den (x : Action) : 9/10≤rateDen x ∧ rateDen x≤1 := by
  have he := rate_param x
  unfold rateDen
  constructor <;> nlinarith only [he.1,he.2,sq_nonneg (rateParam x)]

theorem rate_den_pos (x : Action) : 0<rateDen x := by linarith only [(rate_den x).1]

theorem reliability_range (x : Action) : 1/2≤reliability x ∧ reliability x<1 := by
  have hp := rate_den_pos x
  rw [reliability,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [rate_param x,rate_den x]

theorem reliability_pos (x : Action) : 0<reliability x := by
  linarith only [(reliability_range x).1]

theorem rate_amp_pos (x : Action) : 0<rateAmp x := by
  unfold rateAmp
  exact div_pos (by positivity) (rate_den_pos x)

theorem rate_amp_sq (x : Action) : rateAmp x^2=16+9*reliability x^2 := by
  rw [rateAmp,reliability]
  have he := rate_den_pos x
  field_simp
  unfold rateDen
  ring

theorem rate_product (x y : Action) :
    81/100≤rateDen x*rateDen y ∧ rateDen x*rateDen y≤1 := by
  have he := mul_le_mul (rate_den x).1 (rate_den y).1 (by norm_num) (rate_den_pos x).le
  exact ⟨by linarith only [he],(mul_le_of_le_one_left (rate_den_pos y).le (rate_den x).2).trans
    (rate_den y).2⟩

theorem rate_difference (x y : Action) :
    reliability x-reliability y=
      (x.val-y.val)*(8*(1+rateParam x*rateParam y)/(30*(rateDen x*rateDen y))) := by
  have hx := rate_den_pos x
  have hy := rate_den_pos y
  unfold reliability
  field_simp
  unfold rateDen rateParam
  ring

theorem amp_difference (x y : Action) :
    rateAmp x-rateAmp y=
      (x.val-y.val)*(8*(rateParam x+rateParam y)/(10*(rateDen x*rateDen y))) := by
  have hx := rate_den_pos x
  have hy := rate_den_pos y
  unfold rateAmp
  field_simp
  unfold rateDen rateParam
  ring

theorem rate_scales (x y : Action) :
    1/4≤8*(1+rateParam x*rateParam y)/(30*(rateDen x*rateDen y)) ∧
      8*(1+rateParam x*rateParam y)/(30*(rateDen x*rateDen y))≤1 := by
  have hx : 0≤rateParam x := by linarith only [rate_param x]
  have hy : 0≤rateParam y := by linarith only [rate_param y]
  have hg := mul_le_mul (rate_param x).2 (rate_param y).2 hy (by norm_num)
  have hp := rate_den_pos x
  have hq := rate_den_pos y
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [rate_product x y,hg,mul_nonneg hx hy]

theorem amp_scales (x y : Action) :
    1/4≤8*(rateParam x+rateParam y)/(10*(rateDen x*rateDen y)) ∧
      8*(rateParam x+rateParam y)/(10*(rateDen x*rateDen y))≤1 := by
  have hp := rate_den_pos x
  have hq := rate_den_pos y
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [rate_product x y,rate_param x,rate_param y]

end RateChart

section RateFog

variable {J : Type} [Fintype J]

theorem scale_pair (x : ℝ) {a : ℝ} (h : 1/4≤a ∧ a≤1) :
    |x|≤4*|x*a| ∧ |x*a|≤ |x| := by
  rw [abs_mul,abs_of_nonneg (by linarith only [h.1] : 0≤a)]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 (abs_nonneg x)],
    mul_le_of_le_one_right (abs_nonneg _) h.2⟩

theorem rate_pair (x y : Action) :
    |x.val-y.val|≤4*|reliability x-reliability y| ∧ |reliability x-reliability y|≤ |x.val-y.val| := by
  rw [rate_difference]
  exact scale_pair _ (rate_scales x y)

theorem amp_pair (x y : Action) :
    |x.val-y.val|≤4*|rateAmp x-rateAmp y| ∧ |rateAmp x-rateAmp y|≤ |x.val-y.val| := by
  rw [amp_difference]
  exact scale_pair _ (amp_scales x y)

def poleLaw (x : Action) (e : Bool) := (1+sg e*reliability x)/2

theorem pole_law_noise (x : Action) (e : Bool) : 0<poleLaw x e ∧ poleLaw x e<1 := by
  cases e <;> norm_num [poleLaw,sg] <;>
    constructor <;> linarith only [reliability_range x]

def rateFog (t : Facing J) (x : Action) : Fog J Bool where
  law := poleLaw x
  pmf := by
    refine ⟨fun e => (pole_law_noise x e).1.le,?_⟩
    rw [Fintype.sum_bool]
    norm_num [poleLaw,sg]
    ring
  pole e := if e then t else antipode t

def starVec (t : Facing J) (x : Action) := reliability x • t.v

theorem rate_mean (t : Facing J) (x : Action) : fogMean (rateFog t x)=starVec t x := by
  apply PiLp.ext
  intro i
  simp only [fogMean,Fintype.sum_bool,rateFog,starVec,antipode,poleLaw,
    Bool.false_eq_true,ite_false,ite_true,PiLp.add_apply,PiLp.smul_apply,
    PiLp.neg_apply,smul_eq_mul]
  norm_num [sg]
  ring

theorem rate_norm (t : Facing J) (x : Action) : ‖starVec t x‖=reliability x := by
  rw [starVec,norm_smul,t.norm,mul_one,Real.norm_eq_abs,abs_of_pos (reliability_pos x)]

theorem rate_score_equiv (t u : Facing J) (x y : Action) :
    (∀ a b q,fogScore (rateFog t x) a b q=fogScore (rateFog u y) a b q) ↔ x=y := by
  rw [fixed_norm_iff _ _ t,rate_mean,rate_mean,rate_norm,rate_norm]
  constructor
  · intro he
    have hh := (rate_pair x y).1
    rw [he,sub_self,abs_zero,mul_zero] at hh
    exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hh))
  exact fun he => by rw [he]

theorem star_metric (t u : Facing J) (x y : Action) :
    ‖starVec t x-starVec u y‖^2=
      (reliability x-reliability y)^2+reliability x*reliability y*‖t.v-u.v‖^2 := by
  rw [norm_sub_sq_real,rate_norm,rate_norm,norm_sub_sq_real,t.norm,u.norm,
    starVec,starVec,real_inner_smul_left,real_inner_smul_right]
  ring

end RateFog

section StarMetric

variable {J : Type} [Fintype J]

theorem star_uncover (t u : Facing J) (x y : Action) :
    ‖t.v-u.v‖≤2*‖starVec t x-starVec u y‖ ∧
      |x.val-y.val|≤4*‖starVec t x-starVec u y‖ := by
  have hp : 1/4≤reliability x*reliability y := by
    have he := mul_le_mul (reliability_range x).1 (reliability_range y).1
      (by norm_num) (reliability_pos x).le
    linarith only [he]
  have hh := star_metric t u x y
  have he := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖t.v-u.v‖)
  refine ⟨?_,(rate_pair x y).1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  · rw [←sq_le_sq₀ (norm_nonneg _) (by positivity)]
    linarith only [hh,he,sq_nonneg (reliability x-reliability y)]
  rw [←sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
  linarith only [hh,he,sq_nonneg ‖t.v-u.v‖]

theorem star_cover (t u : Facing J) (x y : Action) :
    ‖starVec t x-starVec u y‖^2≤(x.val-y.val)^2+‖t.v-u.v‖^2 := by
  have hp := (mul_le_of_le_one_left (reliability_pos y).le
    (reliability_range x).2.le).trans (reliability_range y).2.le
  rw [star_metric]
  exact add_le_add (sq_le_sq.mpr (rate_pair x y).2)
    (mul_le_of_le_one_left (sq_nonneg _) hp)

def flatLift (x : Plane J) := liftPlane 4 ((3:ℝ) • x)

theorem lift_difference (p q : ℝ) (x y : Plane J) :
    liftPlane p ((3:ℝ) • x)-liftPlane q ((3:ℝ) • y)=
      liftPlane (p-q) ((3:ℝ) • (x-y)) := by
  apply PiLp.ext
  rintro (_|i)
  · rfl
  change 3*x i-3*y i=3*(x i-y i)
  ring

theorem flat_lift_cost (x : Plane J) (s : Socket J) :
    flatBill x s=‖flatLift x-conePoint s‖^2+radialSpread s.p := by
  rw [flatLift,conePoint,lift_difference,lift_sq,norm_smul,Real.norm_eq_abs,flatBill]
  norm_num
  ring

theorem lift_amp (t : Facing J) (x : Action) : ‖flatLift (starVec t x)‖=rateAmp x := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (rate_amp_pos x).le,flatLift,lift_sq,norm_smul,
    rate_norm,Real.norm_eq_abs,rate_amp_sq]
  norm_num
  ring

end StarMetric

section StarBranch

variable {J : Type} [Fintype J]
variable {I M K L : Type}

theorem flat_nonnegative (x : Plane J) (s : Socket J) : 0≤flatBill x s := by
  unfold flatBill radialSpread
  positivity

theorem flat_close {t : Facing J} {x : Action} {s : Socket J} {ε : ℝ} (hp : 0≤ε)
    (h : flatBill (starVec t x) s≤2*ε^2) :
    ‖starVec t x-s.x‖≤ε ∧
      ∀ y,|s.p y-rateAmp x|≤4*ε := by
  have hr : 0≤radialSpread s.p := sq_nonneg _
  constructor
  · rw [flatBill] at h
    rw [←sq_le_sq₀ (norm_nonneg _) hp]
    linarith only [h,sq_nonneg (s.a-4),hr,sq_nonneg ε]
  rw [flat_lift_cost] at h
  have ha : ‖flatLift (starVec t x)-conePoint s‖≤2*ε := by
    rw [←sq_le_sq₀ (norm_nonneg _) (by positivity)]
    linarith only [h,hr,sq_nonneg ε]
  have hh := (abs_norm_sub_norm_le _ _).trans ha
  rw [lift_amp,cone_norm,radialMean,fair] at hh
  have he : |(s.p true-s.p false)/2|≤2*ε := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    rw [radialSpread] at h
    linarith only [h,sq_nonneg ‖flatLift (starVec t x)-conePoint s‖,sq_nonneg ε]
  intro y
  cases y <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp hh,abs_le.mp he]

def starFit (t : Facing J) (x : Action) (B : BallTables J M K L) (m : M) (ε : ℝ) :=
  ballWired B m ∧ fair (fun r => flatBill (starVec t x) (laneSlot B m r))≤ε^2

theorem star_runtime {t : Facing J} {x : Action} {B : BallTables J M K L}
    {m : M} {ε : ℝ} (hp : 0≤ε) (h : starFit t x B m ε) (r : Bool) :
    ‖starVec t x-(laneSlot B m r).x‖≤ε ∧
      ∀ y,|(laneSlot B m r).p y-rateAmp x|≤4*ε := by
  apply flat_close hp
  exact (fair_control (g:=fun a => flatBill (starVec t x) (laneSlot B m a))
    (fun _ => flat_nonnegative _ _) r).trans (mul_le_mul_of_nonneg_left h.2 (by norm_num))

variable {t u : Facing J} {x y : Action} {B : BallTables J M K L}
  {m n : M} {ε : ℝ} {a b : Bool}

theorem star_middle (hp : 0≤ε) (ht : starFit t x B m ε) (hu : starFit u y B n ε)
    (he : B.pick m a=B.pick n b) : a=b ∧ ‖t.v-u.v‖≤4*ε ∧ |x.val-y.val|≤8*ε := by
  have hs : laneSlot B m a=laneSlot B n b := congrArg B.slot he
  have ha := (star_runtime hp ht a).1
  rw [hs] at ha
  have hb := (star_runtime hp hu b).1
  have hh := dist_triangle (starVec t x) (laneSlot B n b).x (starVec u y)
  rw [dist_comm (laneSlot B n b).x (starVec u y)] at hh
  simp only [dist_eq_norm] at hh
  have hg := star_uncover t u x y
  refine ⟨(ht.1 a).1.symm.trans ((congrArg Socket.sign hs).trans (hu.1 b).1),?_,?_⟩ <;>
    linarith only [ha,hb,hh,hg.1,hg.2]

theorem star_last (hp : 0≤ε) (ht : starFit t x B m ε) (hu : starFit u y B n ε)
    {s r : Bool} (he : B.last (B.pick m a) s=B.last (B.pick n b) r) :
    a=b ∧ s=r ∧ |x.val-y.val|≤32*ε := by
  have hh := congrArg B.book he
  rw [(ht.1 a).2 s,(hu.1 b).2 r] at hh
  simp only [Prod.mk.injEq] at hh
  have ha := (star_runtime hp ht a).2 s
  have hb := (star_runtime hp hu b).2 r
  rw [hh.2.2] at ha
  have he' : |rateAmp x-rateAmp y|≤8*ε := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]
  exact ⟨hh.1,hh.2.1,by linarith only [(amp_pair x y).1,he']⟩

end StarBranch

section StarLower

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

variable {M K L : Type}

def starWorld (g : Fin d → Action) (r : ℕ) (w : List (BankBits d r)) :=
  rateFog (bankWorld g r w) (bankAt w).rate

def onStar (g : Fin d → Action) (k : ℕ) (B : BallTables (Option (Fin d)) M K L)
    (f : List (BankBits d r) → M) :=
  ∀ w,starFit (bankWorld g r w) (bankAt w).rate B (f w) (bankTol d k)

theorem star_on {B : BallTables (Option (Fin d)) M K L} {f : List (BankBits d r) → M}
    (h : ∀ w,ballWired B (f w) ∧ fair
      (fun a => flatBill (fogMean (starWorld g r w)) (laneSlot B (f w) a))≤bankTol d k^2) :
    onStar g k B f := by
  simpa only [onStar,starFit,starWorld,rate_mean] using h

abbrev StarBefore (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :=
  BankNames g r online k × Bin k

abbrev StarBetween (g : Fin d → Action) (k : ℕ) :=
  Bool × NowNames g k × Bin k

abbrev StarAfter (k : ℕ) := Bool × Bool × Bin k

def starWord (v : StarBefore g r online k) := bankWord v.1 v.2

variable {B : BallTables (Option (Fin d)) M K L} {f : List (BankBits d r) → M}

theorem star_memory [Fintype M] (h : onStar g k B f) (hf : writes online f) :
    2^(bankBits g r online k+k)≤Fintype.card M := by
  have hc : Fintype.card (StarBefore g r online k)=2^(bankBits g r online k+k) := by
    simp only [StarBefore,Fintype.card_prod,bank_card,Bin,Fintype.card_fin,pow_add]
  rw [←hc]
  refine Fintype.card_le_of_injective (fun v => f (starWord v)) ?_
  intro u v he
  have hh (s : List (BankBits d r)) (hs : online=true ∨ s=[]) :=
    (star_middle (bank_tol_pos d k).le (h (s++starWord u)) (h (s++starWord v))
      (a:=true) (b:=true) (by rw [write_extend hf he s hs])).2
  refine Prod.ext (bank_unique (u:=u.2) (v:=v.2) (bank_indist_criterion ?_))
    (rate_unique (m:=u.1) (n:=v.1) ?_)
  · intro s hs
    exact (hh s hs).1.trans (by linarith only [bank_tol_pos d k])
  have hp := (hh [] (Or.inr rfl)).2
  simp only [List.nil_append,starWord] at hp
  linarith only [hp,bank_tol_max d k,pix_pos k]

theorem star_keys [Fintype K] (h : onStar g k B f) :
    2^(presentBits g k+k+1)≤Fintype.card K := by
  have hc : Fintype.card (Bool × StarBefore g r false k)=2^(presentBits g k+k+1) := by
    simp only [StarBefore,Fintype.card_prod,bank_card,Bin,Fintype.card_fin,Fintype.card_bool,
      bankBits,presentBits,depth_terminal,pow_add]
    ring
  rw [←hc]
  refine Fintype.card_le_of_injective (fun v => B.pick (f (starWord v.2)) v.1) ?_
  intro u v he
  obtain ⟨hs,hg,hr⟩ := star_middle (bank_tol_pos d k).le (h (starWord u.2)) (h (starWord v.2)) he
  refine Prod.ext hs (Prod.ext (bank_unique (u:=u.2.2) (v:=v.2.2) (bank_indist_criterion ?_))
    (rate_unique (m:=u.2.1) (n:=v.2.1) ?_))
  · intro s hx
    rcases hx with hx|rfl
    · contradiction
    exact hg.trans (by linarith only [bank_tol_pos d k])
  unfold starWord at hr
  linarith only [hr,bank_tol_max d k,pix_pos k]

theorem star_outputs [Fintype L] (h : onStar g k B f) : 2^(k+2)≤Fintype.card L := by
  have hc : Fintype.card (StarAfter k)=2^(k+2) := by
    simp only [StarAfter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Bin,pow_add]
    ring
  let base : BankNames g r false k := fun _ _ => noBits _
  rw [←hc]
  refine Fintype.card_le_of_injective
    (fun v => B.last (B.pick (f (bankWord base v.2.2)) v.1) v.2.1) ?_
  intro u v he
  obtain ⟨ha,hb,hr⟩ := star_last (bank_tol_pos d k).le
    (h (bankWord base u.2.2)) (h (bankWord base v.2.2)) he
  exact Prod.ext ha (Prod.ext hb (rate_unique (m:=base) (n:=base)
    (hr.trans (by linarith only [bank_tol_max d k]))))

theorem star_necessary [Fintype M] [Fintype K] [Fintype L]
    (h : fogFits online (starWorld g r) M K L (bankTol d k^2)) :
    2^(bankBits g r online k+k)≤Fintype.card M ∧
    2^(presentBits g k+k+1)≤Fintype.card K ∧ 2^(k+2)≤Fintype.card L := by
  obtain ⟨f,B,hf,hb⟩ := (fog_budgets _ _ _ _ _ (bank_tol_sq d k)).mp h
  exact ⟨star_memory (star_on hb) hf,star_keys (star_on hb),star_outputs (star_on hb)⟩

end StarLower

section StarUpper

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

def starWriter (g : Fin d → Action) (r k : ℕ) :
    Writer (BankBits d r) (StarBefore g r true k) where
  start := ((bankWriter g r k).start,noBits _)
  move m a := ((bankWriter g r k).move m.1 a,slotStep m.2 a.2)

def starStored (x : Bank d r) (m : StarBefore g r online k) :=
  bankKept x m.1 ∧ inBin x.rate.val m.2

theorem star_stored (g : Fin d → Action) (k : ℕ) (w : List (BankBits d r)) :
    starStored (bankAt w) ((starWriter g r k).atWord w) := by
  induction w with
  | nil =>
    have hz (n : ℕ) : inBin 0 (noBits n) := by norm_num [inBin,noBits]
    exact ⟨fun _ _ => hz _,hz _⟩
  | cons a w ih =>
    exact ⟨fun j i => truncate_exact (index_shift i) (prepend_exact (ih.1 j (i+1)) _),
      slot_step ih.2 _⟩

def starEnd (g : Fin d → Action) (k : ℕ) (w : List (BankBits d r)) :
    StarBefore g r false k :=
  (bankEnd g k w,((starWriter g r k).atWord w).2)

theorem star_names (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    ∃ f : List (BankBits d r) → StarBefore g r online k,
      writes online f ∧ ∀ w,starStored (bankAt w) (f w) := by
  cases online
  · exact ⟨starEnd g k,fun he => (Bool.false_ne_true he).elim,fun w =>
      ⟨fun j i => rounded _ ⟨((bankAt w).slots j i).property.1,(bank_in w).2 j i⟩,
        (star_stored g k w).2⟩⟩
  exact ⟨(starWriter g r k).atWord,fun _ => ⟨_,rfl⟩,star_stored g k⟩

def starBall (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    BallTables (Option (Fin d)) (StarBefore g r online k) (StarBetween g k) (StarAfter k) where
  pick m a := (a,headCode m.1,m.2)
  last j y := (j.1,y,j.2.2)
  slot j := centerSocket j.1 (starVec (bankIdeal j.2.1) (binAim j.2.2))
  book l := (l.1,l.2.1,rateAmp (binAim l.2.2))

theorem star_amp (v : Facing (Option (Fin d))) (x : Action) :
    √(16+9*‖starVec v x‖^2)=rateAmp x := by
  rw [rate_norm,←rate_amp_sq,sqrt_sq (rate_amp_pos _).le]

theorem star_wires (m : StarBefore g r online k) :
    ballWired (starBall g r online k) m := by
  intro a
  refine ⟨rfl,fun y => ?_⟩
  simp only [starBall,laneSlot,centerSocket,star_amp]

theorem star_center_cost {J : Type} [Fintype J] (t u : Plane J) (a : Bool) :
    flatBill t (centerSocket a u)=9*‖t-u‖^2 := by
  simp [flatBill,centerSocket,radialSpread]

theorem star_sufficient (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    fogFits online (starWorld g r) (StarBefore g r online k) (StarBetween g k)
      (StarAfter k) (12*pix k^2) := by
  obtain ⟨f,hf,hk⟩ := star_names g r online k
  apply fog_deploy
  refine ⟨f,starBall g r online k,hf,fun w => ⟨star_wires _,fair_le (fun a => ?_)⟩⟩
  simp only [starWorld,rate_mean,laneSlot,starBall,star_center_cost]
  have hh := star_cover (bankWorld g r w) (bankIdeal (headCode (f w).1))
    (bankAt w).rate (binAim (f w).2)
  have he := bin_squared (hk w).2
  rw [←neg_sub,neg_sq] at he
  have hb := bank_precision (hk w).1
  unfold bankWorld at hh ⊢
  linarith only [he,hb,hh,sq_nonneg (pix k)]

end StarUpper

end Feedback

#print axioms Feedback.rate_param
#print axioms Feedback.rate_den
#print axioms Feedback.rate_den_pos
#print axioms Feedback.reliability_range
#print axioms Feedback.reliability_pos
#print axioms Feedback.rate_amp_pos
#print axioms Feedback.rate_amp_sq
#print axioms Feedback.rate_product
#print axioms Feedback.rate_difference
#print axioms Feedback.amp_difference
#print axioms Feedback.rate_scales
#print axioms Feedback.amp_scales
#print axioms Feedback.scale_pair
#print axioms Feedback.rate_pair
#print axioms Feedback.amp_pair
#print axioms Feedback.pole_law_noise
#print axioms Feedback.rate_mean
#print axioms Feedback.rate_norm
#print axioms Feedback.rate_score_equiv
#print axioms Feedback.star_metric
#print axioms Feedback.star_uncover
#print axioms Feedback.star_cover
#print axioms Feedback.lift_difference
#print axioms Feedback.flat_lift_cost
#print axioms Feedback.lift_amp
#print axioms Feedback.flat_nonnegative
#print axioms Feedback.flat_close
#print axioms Feedback.star_runtime
#print axioms Feedback.star_middle
#print axioms Feedback.star_last
#print axioms Feedback.star_on
#print axioms Feedback.star_memory
#print axioms Feedback.star_keys
#print axioms Feedback.star_outputs
#print axioms Feedback.star_necessary
#print axioms Feedback.star_stored
#print axioms Feedback.star_names
#print axioms Feedback.star_amp
#print axioms Feedback.star_wires
#print axioms Feedback.star_center_cost
#print axioms Feedback.star_sufficient
