import TwoThreeCells

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section CrossLevel

/-- Three contact amplitudes in the hidden-rate experiment. -/
def highRate : Action := ⟨1,zero_le_one,le_rfl⟩
def levelA : ℝ := 13/3
def levelB : ℝ := 436/91
def levelMid : ℝ := 2491/546
def levelHalf : ℝ := 125/546
def levelBill := levelHalf^2/2

def crossReal : ℝ := 10*√(307/4675)-2

theorem cross_range : 1/5≤crossReal ∧ crossReal≤4/5 := by
  have ha : (11:ℝ)/50≤√(307/4675) := by
    rw [←sq_le_sq₀ (by norm_num) (sqrt_nonneg _),sq_sqrt (by norm_num)]
    norm_num
  have hb : √(307/4675)≤(7:ℝ)/25 := by
    rw [←sq_le_sq₀ (sqrt_nonneg _) (by norm_num),sq_sqrt (by norm_num)]
    norm_num
  unfold crossReal
  constructor <;> linarith only [ha,hb]

def crossRate : Action :=
  ⟨crossReal,by linarith only [cross_range.1],by linarith only [cross_range.2]⟩

theorem level_a : rateAmp zeroCoordinate=levelA := by
  norm_num [rateAmp,rateDen,rateParam,zeroCoordinate,levelA]

theorem level_b : rateAmp highRate=levelB := by
  norm_num [rateAmp,rateDen,rateParam,highRate,levelB]

theorem level_c : rateAmp crossRate=levelMid := by
  have he : rateParam crossRate=√(307/4675) := by
    simp only [rateParam,crossRate,crossReal]
    ring
  rw [rateAmp,rateDen,he,sq_sqrt (by norm_num)]
  norm_num [levelMid]

theorem amp_order {x y : Action} (h : x.val≤y.val) :
    (y.val-x.val)/4≤rateAmp y-rateAmp x ∧ rateAmp y-rateAmp x≤y.val-x.val := by
  rw [amp_difference]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (amp_scales y x).1 (sub_nonneg.mpr h)],
    mul_le_of_le_one_right (sub_nonneg.mpr h) (amp_scales y x).2⟩

theorem amp_range (x : Action) : levelA≤rateAmp x ∧ rateAmp x≤levelB := by
  rw [←level_a,←level_b]
  have h (u v : Action) (hu : u.val≤v.val) : rateAmp u≤rateAmp v := by
    linarith only [(amp_order hu).1,hu]
  exact ⟨h _ _ x.property.1,h _ _ x.property.2⟩

theorem amp_clip (x : Action) : 4≤rateAmp x ∧ rateAmp x≤5 := by
  have ha := amp_range x
  norm_num [levelA,levelB] at ha
  constructor <;> linarith only [ha]

theorem small_tolerance {e : ℝ} (he : e≤1/64) (hl : 0≤e) :
    levelBill+e^2≤1/4 := by
  have h := (sq_le_sq₀ hl (by norm_num : (0:ℝ)≤1/64)).mpr he
  unfold levelBill levelHalf
  linarith only [h]

end CrossLevel

section AngleDebit

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {B : BallTables J M K L} {m n : M} {x : Action} {e E : ℝ}

def azimuth (t : Facing J) (x : Action) (s : Socket J) :=
  2*(rateAmp x*radialMean s.p-⟪flatLift (starVec t x),conePoint s⟫_ℝ)

def levelMark (B : BallTables J M K L) (m : M) (i : SignPair) :=
  (laneSlot B m i.1).p i.2

def rateDebit (B : BallTables J M K L) (m : M) (D : ℝ) :=
  fair fun r => chordPenalty (laneSlot B m r) D

def poleRow (B : BallTables J M K L) (m : M) (t : Facing J) (x : Action) :=
  fair fun r => flatBill (starVec t x) (laneSlot B m r)

theorem azimuth_nonnegative (t : Facing J) (x : Action) (s : Socket J) :
    0≤azimuth t x s := by
  have he := (le_abs_self _).trans
    (abs_real_inner_le_norm (flatLift (starVec t x)) (conePoint s))
  rw [lift_amp,cone_norm] at he
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr he)

theorem level_split (t : Facing J) (x : Action) (s : Socket J) :
    flatBill (starVec t x) s=chordPenalty s (rateAmp x)+azimuth t x s := by
  rw [flat_lift_cost,norm_sub_sq_real,lift_amp,cone_norm]
  unfold chordPenalty azimuth radialMean radialSpread fair
  ring

theorem rate_split (B : BallTables J M K L) (m : M) (t : Facing J) (x : Action) :
    poleRow B m t x=rateDebit B m (rateAmp x)+fair (fun r => azimuth t x (laneSlot B m r)) := by
  simp only [poleRow,rateDebit,fair,level_split]
  ring

theorem debit_lower (B : BallTables J M K L) (m : M) (t : Facing J) (x : Action) :
    rateDebit B m (rateAmp x)≤poleRow B m t x := by
  rw [rate_split]
  exact le_add_of_nonneg_right (le_fair fun _ => azimuth_nonnegative _ _ _)

theorem debit_sum (B : BallTables J M K L) (m : M) (D : ℝ) :
    (∑ i,(levelMark B m i-D)^2)=4*rateDebit B m D := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,levelMark,rateDebit,chordPenalty,fair]
  ring

theorem debit_choice (h : ballWired B m) (i : SignPair) :
    B.book (B.last (B.pick m i.1) i.2)=(i.1,i.2,levelMark B m i) :=
  (h i.1).2 i.2

theorem debit_required [Fintype L] (hl : Fintype.card L≤6) (hm : ballWired B m)
    (hn : ballWired B n) :
    2≤Fintype.card (tiedSides (levelMark B m) (levelMark B n)) := by
  have he := side_count B.book _ _ _ _ (debit_choice hm) (debit_choice hn)
  omega

theorem joint_charge [Fintype L] (hl : Fintype.card L≤6) (hm : ballWired B m)
    (hn : ballWired B n) :
    2*levelBill≤rateDebit B m levelA+rateDebit B n levelB := by
  have he : (2:ℝ)≤Fintype.card (tiedSides (levelMark B m) (levelMark B n)) := by
    exact_mod_cast debit_required hl hm hn
  have hh (i : SignPair) :
      tieTag (levelMark B m) (levelMark B n) i (2*levelHalf^2)≤
      (levelMark B m i-levelA)^2+(levelMark B n i-levelB)^2 := by
    unfold tieTag
    split
    · next h =>
      rw [h]
      unfold levelHalf levelA levelB
      linarith only [sq_nonneg (levelMark B n i-2491/546)]
    positivity
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  rw [tie_sum,Finset.sum_add_distrib,debit_sum,debit_sum] at hu
  unfold levelBill
  linarith only [hu,mul_le_mul_of_nonneg_right he (sq_nonneg levelHalf)]

end AngleDebit

section StarRated

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {M K L : Type} {B : BallTables (Option (Fin d)) M K L}
variable {f : List (BankBits d r) → M} {E e : ℝ}

def starRun (g : Fin d → Action) (f : List (BankBits d r) → M)
    (B : BallTables (Option (Fin d)) M K L) (E : ℝ) :=
  ∀ w,ballWired B (f w) ∧ poleRow B (f w) (bankWorld g r w) (bankAt w).rate≤E

theorem star_canonical (hE : E≤1/4) :
    fogFits online (starWorld g r) M K L E ↔
    ∃ (f : List (BankBits d r) → M) (B : BallTables (Option (Fin d)) M K L),
      writes online f ∧ starRun g f B E := by
  rw [fog_budgets _ _ _ _ _ hE]
  simp only [starWorld,rate_mean,flatBalls,starRun,poleRow]

theorem bank_amplitude_dense (r d : ℕ) (x : Action) {ε : ℝ} (he : 0<ε) :
    ∃ w : List (BankBits d r),dist (rateAmp x) (rateAmp (bankAt w).rate)<ε := by
  obtain ⟨k,hk⟩ := pick_depth he
  obtain ⟨w,_,hu,_⟩ := bank_near (d:=d) (r:=r) ⟨fun _ _ => zeroCoordinate,x⟩ k
  exact ⟨w,(Real.dist_eq _ _).trans_lt (((amp_pair _ _).2.trans hu).trans_lt hk)⟩

theorem rate_represented [Finite M] (h : starRun g f B E) (x : Action) :
    ∃ m,ballWired B m ∧ rateDebit B m (rateAmp x)≤E := by
  let A (m : {m // ballWired B m}) := {D | rateDebit B m.val D≤E}
  have hc : IsClosed (⋃ m,A m) := isClosed_iUnion_of_finite fun m => by
    apply isClosed_le _ continuous_const
    unfold rateDebit chordPenalty fair
    fun_prop
  have hx : rateAmp x∈closure (⋃ m,A m) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨w,hw⟩ := bank_amplitude_dense r d x he
    refine ⟨_,Set.mem_iUnion.mpr ⟨⟨f w,(h w).1⟩,?_⟩,hw⟩
    exact (debit_lower B _ _ _).trans (h w).2
  rw [hc.closure_eq] at hx
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  exact ⟨m.val,m.property,hm⟩

theorem debit_anchor [Finite M] [Fintype L] (hl : Fintype.card L≤6)
    (h : starRun g f B E) {m : M} (hm : ballWired B m) :
    2*levelBill-E≤rateDebit B m levelA := by
  obtain ⟨n,hn,hu⟩ := rate_represented h highRate
  rw [level_b] at hu
  linarith only [hu,joint_charge hl hm hn]

theorem star_floor [Finite M] [Fintype L] (hl : Fintype.card L≤6)
    (h : fogFits online (starWorld g r) M K L E) : levelBill≤E := by
  by_cases hh : E≤1/4
  · obtain ⟨f,B,_,hb⟩ := (star_canonical hh).mp h
    obtain ⟨m,hm,hu⟩ := rate_represented hb zeroCoordinate
    rw [level_a] at hu
    linarith only [hu,debit_anchor hl hb hm]
  unfold levelBill levelHalf
  linarith only [hh]

end StarRated

section ContactFocus

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {B : BallTables J M K L} {m n : M} {x : Action} {e E : ℝ}

def socketAim (s : Socket J) (D : ℝ) := (D/radialMean s.p) • conePoint s

theorem point_away (t : Facing J) (x : Action) (s : Socket J)
    (h : flatBill (starVec t x) s≤1) : 3≤radialMean s.p := by
  rw [flat_lift_cost] at h
  have he := abs_norm_sub_norm_le (flatLift (starVec t x)) (conePoint s)
  rw [lift_amp,cone_norm] at he
  have hh : ‖flatLift (starVec t x)-conePoint s‖≤1 := by
    rw [←sq_le_sq₀ (norm_nonneg _) zero_le_one]
    linarith only [h,show 0≤radialSpread s.p from sq_nonneg _]
  linarith only [(abs_le.mp he).2,hh,(amp_clip x).1]

theorem angular_chord (t : Facing J) (x : Action) (s : Socket J) :
    ‖flatLift (starVec t x)-socketAim s (rateAmp x)‖^2=
      rateAmp x/radialMean s.p*azimuth t x s := by
  have hp := s.positive
  have hx := rate_amp_pos x
  rw [socketAim,norm_sub_sq_real,lift_amp,norm_smul,cone_norm,Real.norm_eq_abs,
    abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne',real_inner_smul_right,azimuth]
  field_simp
  ring

theorem coherent_anchor (he : 0≤e) (hs : e≤1/64) (t : Facing J)
    (h : poleRow B m t zeroCoordinate≤levelBill+e^2)
    (hf : levelBill-e^2≤rateDebit B m levelA) (a : Bool) :
    ‖flatLift (starVec t zeroCoordinate)-socketAim (laneSlot B m a) levelA‖≤3*e := by
  let s := laneSlot B m a
  have hn : flatBill (starVec t zeroCoordinate) s≤2*poleRow B m t zeroCoordinate :=
    fair_control (g:=fun r => flatBill (starVec t zeroCoordinate) (laneSlot B m r))
      (fun _ => flat_nonnegative _ _) a
  have hu := point_away t zeroCoordinate s (by linarith only [hn,h,small_tolerance hs he])
  have ha : azimuth t zeroCoordinate s≤4*e^2 := by
    have hh := fair_control (g:=fun r => azimuth t zeroCoordinate (laneSlot B m r))
      (fun _ => azimuth_nonnegative _ _ _) a
    rw [rate_split,level_a] at h
    linarith only [h,hf,hh]
  have hp : rateAmp zeroCoordinate/radialMean s.p≤2 := by
    rw [div_le_iff₀ s.positive]
    linarith only [hu,(amp_clip zeroCoordinate).2]
  rw [←level_a,←sq_le_sq₀ (norm_nonneg _) (by positivity),angular_chord]
  have hc := mul_le_mul hp ha (azimuth_nonnegative _ _ _) (by norm_num)
  linarith only [hc,sq_nonneg e]

theorem star_chord (t u : Facing J) (x : Action) :
    ‖flatLift (starVec t x)-flatLift (starVec u x)‖=3*reliability x*‖t.v-u.v‖ := by
  have he := reliability_pos x
  rw [←sq_eq_sq₀ (norm_nonneg _) (by positivity),flatLift,flatLift,lift_difference,lift_sq,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,star_metric]
  ring

theorem near_contact (he : 0≤e) (hs : e≤1/64) (t u : Facing J)
    (hm : poleRow B m t zeroCoordinate≤levelBill+e^2)
    (hn : poleRow B n u zeroCoordinate≤levelBill+e^2)
    (hf : ∀ j,ballWired B j → levelBill-e^2≤rateDebit B j levelA)
    (ha : ballWired B m) (hb : ballWired B n) {a b : Bool}
    (hj : B.pick m a=B.pick n b) : a=b ∧ ‖t.v-u.v‖≤4*e := by
  have hl : laneSlot B m a=laneSlot B n b := congrArg B.slot hj
  have h₁ := coherent_anchor he hs t hm (hf m ha) a
  have h₂ := coherent_anchor he hs u hn (hf n hb) b
  rw [hl] at h₁
  have hh := norm_sub_le_norm_sub_add_norm_sub (flatLift (starVec t zeroCoordinate))
    (socketAim (laneSlot B n b) levelA) (flatLift (starVec u zeroCoordinate))
  rw [star_chord,norm_sub_rev _ (flatLift (starVec u zeroCoordinate))] at hh
  refine ⟨(ha a).1.symm.trans ((congrArg Socket.sign hl).trans (hb b).1),?_⟩
  linarith only [h₁,h₂,hh,mul_le_mul_of_nonneg_right
    (reliability_range zeroCoordinate).1 (norm_nonneg (t.v-u.v))]

end ContactFocus

section FreezeRate

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {M K L : Type} {B : BallTables (Option (Fin d)) M K L}
variable {f : List (BankBits d r) → M} {E e : ℝ}

def coldLetter (a : BankBits d r) : BankBits d r := (a.1,false)

def frozenWriter (P : Writer (BankBits d r) M) : Writer (BankBits d r) M :=
  ⟨P.start,fun m a => P.move m (coldLetter a)⟩

theorem freeze_exact (P : Writer (BankBits d r) M) (w : List (BankBits d r)) :
    (frozenWriter P).atWord w=P.atWord (w.map coldLetter) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Writer.atWord,List.map_cons,Writer.atWord,ih]
    rfl

theorem cold_map (hf : writes online f) :
    writes online (fun w => f (w.map coldLetter)) := by
  intro ho
  obtain ⟨P,rfl⟩ := hf ho
  exact ⟨frozenWriter P,funext (freeze_exact P)⟩

theorem cold_equations (w : List (BankBits d r)) :
    (bankAt (w.map coldLetter)).slots=(bankAt w).slots ∧
      (bankAt (w.map coldLetter)).rate=zeroCoordinate := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    simp only [List.map_cons,bankAt,bankUpdate,coldLetter,ih.1,ih.2,true_and]
    apply Subtype.ext
    norm_num [pushDigit,step,zeroCoordinate]

theorem cold_world (g : Fin d → Action) (w : List (BankBits d r)) :
    bankWorld g r (w.map coldLetter)=bankWorld g r w := by
  apply congrArg (bankRay g)
  funext j
  simp only [bankVisible,(cold_equations w).1]

theorem frozen_test (h : starRun g f B E) (w : List (BankBits d r)) :
    poleRow B (f (w.map coldLetter)) (bankWorld g r w) zeroCoordinate≤E := by
  have he := (h (w.map coldLetter)).2
  rwa [cold_world,(cold_equations w).2] at he

theorem tolerance_at (d k : ℕ) : bankTol d k≤1/64 := by
  linarith only [bank_tol_max d k,pix_zero k]

theorem contact_necessary [Fintype M] [Fintype K] [Fintype L] (hl : Fintype.card L≤6)
    (h : fogFits online (starWorld g r) M K L (levelBill+bankTol d k^2)) :
    2^bankBits g r online k≤Fintype.card M ∧ 2*2^presentBits g k≤Fintype.card K := by
  have he := (bank_tol_pos d k).le
  have hs := tolerance_at d k
  obtain ⟨f,B,hf,hb⟩ := (star_canonical (small_tolerance hs he)).mp h
  have ha (m : M) (hu : ballWired B m) : levelBill-bankTol d k^2≤rateDebit B m levelA :=
    by linarith only [debit_anchor hl hb hu]
  let j (w : List (BankBits d r)) := B.pick (f (w.map coldLetter))
  have hh (u v : List (BankBits d r)) (a b : Bool) (hj : j u a=j v b) :
      a=b ∧ ‖(bankWorld g r u).v-(bankWorld g r v).v‖≤8*bankTol d k := by
    obtain ⟨hab,hc⟩ := near_contact he hs _ _ (frozen_test hb u)
      (frozen_test hb v) ha (hb _).1 (hb _).1 hj
    exact ⟨hab,by linarith only [he,hc]⟩
  refine ⟨bank_mem_forcing (cold_map hf) ?_,bank_key_forcing hh⟩
  intro u v hf'
  exact (hh u v true true (congrArg (fun m => B.pick m true) hf')).2

end FreezeRate

section LevelTally

section Paid
variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {B : BallTables J M K L} {m n : M} {x : Action} {e E : ℝ}

theorem joint_tally (B : BallTables J M K L) (m n : M) :
    Fintype.card (tiedSides (levelMark B m) (levelMark B n))*(2*levelHalf^2)≤
      4*rateDebit B m levelA+4*rateDebit B n levelB := by
  have hh (i : SignPair) :
      tieTag (levelMark B m) (levelMark B n) i (2*levelHalf^2)≤
      (levelMark B m i-levelA)^2+(levelMark B n i-levelB)^2 := by
    unfold tieTag
    split
    · next h =>
      rw [h]
      unfold levelHalf levelA levelB
      linarith only [sq_nonneg (levelMark B n i-2491/546)]
    positivity
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  rwa [tie_sum,Finset.sum_add_distrib,debit_sum,debit_sum] at hu

theorem locked_keys [Fintype L] (hl : Fintype.card L≤6) (hm : ballWired B m)
    (hn : ballWired B n) (he : e≤1/64) (hp : 0≤e)
    (ha : rateDebit B m levelA≤levelBill+e^2) (hb : rateDebit B n levelB≤levelBill+e^2) :
    Fintype.card L=6 ∧ Fintype.card (tiedSides (levelMark B m) (levelMark B n))=2 := by
  have hu := joint_tally B m n
  have hh := side_count B.book _ _ _ _ (debit_choice hm) (debit_choice hn)
  have hi : Fintype.card (tiedSides (levelMark B m) (levelMark B n))<3 := by
    by_contra! hf
    have ha' : (3:ℝ)≤Fintype.card (tiedSides (levelMark B m) (levelMark B n)) := by
      exact_mod_cast hf
    have hq := (sq_le_sq₀ hp (by norm_num : (0:ℝ)≤1/64)).mpr he
    unfold levelBill levelHalf at ha hb
    unfold levelHalf at hu
    linarith only [hu,ha',ha,hb,hq]
  omega
end Paid

section BankCase
variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {M K L : Type} {B : BallTables (Option (Fin d)) M K L}
variable {f : List (BankBits d r) → M} {E e : ℝ}

theorem six_tags [Finite M] [Fintype L] (hl : Fintype.card L≤6)
    (he : e≤1/64) (hp : 0≤e)
    (h : fogFits online (starWorld g r) M K L (levelBill+e^2)) : Fintype.card L=6 := by
  obtain ⟨f,B,_,hb⟩ := (star_canonical (small_tolerance he hp)).mp h
  obtain ⟨m,hm,hu⟩ := rate_represented hb zeroCoordinate
  obtain ⟨n,hn,hv⟩ := rate_represented hb highRate
  rw [level_a] at hu
  rw [level_b] at hv
  exact (locked_keys hl hm hn he hp hu hv).1

theorem contact_cut [Fintype M] [Fintype K] [Fintype L] (hl : Fintype.card L≤6)
    (h : fogFits online (starWorld (fun _ : Fin d => unitGain) r) M K L
      (levelBill+bankTol d k^2)) :
    2^(d*depthSum r online k)≤Fintype.card M ∧
      2*2^(d*k)≤Fintype.card K ∧ Fintype.card L=6 := by
  have hh := contact_necessary hl h
  rw [(full_bank_bits d r k online).1,(full_bank_bits d r k online).2] at hh
  exact ⟨hh.1,hh.2,six_tags hl (tolerance_at _ _) (bank_tol_pos _ _).le h⟩

end BankCase

end LevelTally

section ContactSlack

def contactPin : Option Bool → Action
  | none => crossRate
  | some false => zeroCoordinate
  | some true => highRate

def contactGap (x : Action) := min x.val (min (1-x.val) |x.val-crossReal|)

def sideOf (x : Action) : Bool := decide (crossReal≤x.val)

def sideCorrect (k : ℕ) (x : Action) (s : Bool) :=
  s=sideOf x ∨ |x.val-crossReal|≤pix (2*k)

def payWidth (s a : Bool) :=
  if a then (if s then levelB else levelA) else levelMid

def payRate (x : Action) (s : Bool) :=
  fair fun a => (rateAmp x-payWidth s a)^2

theorem contactGap_pos (x : Action) : 0≤contactGap x := by
  unfold contactGap
  exact le_min x.property.1 (le_min (sub_nonneg.mpr x.property.2) (abs_nonneg _))

theorem distances (x : Action) (h : ℝ) :
    h≤contactGap x ↔ ∀ i,h≤ |x.val-(contactPin i).val| := by
  have h₁ : |x.val-0|=x.val := by rw [sub_zero,abs_of_nonneg x.property.1]
  have h₂ : |x.val-1|=1-x.val := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr x.property.2)]
  simp only [contactGap,le_min_iff]
  constructor
  · rintro ⟨ha,hb,hc⟩ (_|(_|_))
    · exact hc
    · exact ha.trans_eq h₁.symm
    exact hb.trans_eq h₂.symm
  intro hh
  exact ⟨(hh (some false)).trans_eq h₁,(hh (some true)).trans_eq h₂,hh none⟩

theorem level_contactGap (x : Action) (i : Option Bool) :
    contactGap x/4≤ |rateAmp x-rateAmp (contactPin i)| := by
  linarith only [(distances x _).mp le_rfl i,(amp_pair x (contactPin i)).1]

theorem product_gain {u v h : ℝ} (hh : 0≤h) (ha : h/4≤u) (hb : h/4≤v)
    (he : 1/5≤u+v) : h/40≤u*v := by
  by_cases hu : 1/10≤u
  · linarith only [mul_le_mul hu hb (by positivity) (by linarith only [hu])]
  linarith only [mul_le_mul ha (show 1/10≤v by linarith only [he,hu])
    (by norm_num) (by linarith only [ha,hh])]

theorem rate_rectangles (x : Action) :
    payRate x false=levelBill-(rateAmp x-levelA)*(levelMid-rateAmp x) ∧
    payRate x true=levelBill-(rateAmp x-levelMid)*(levelB-rateAmp x) := by
  norm_num [payRate,payWidth,fair,levelBill,levelA,levelB,levelMid,levelHalf]
  constructor <;> ring

theorem fee_contactGap (x : Action) :
    payRate x (sideOf x)≤levelBill-contactGap x/40 := by
  have ha := level_contactGap x (some false)
  have hb := level_contactGap x (some true)
  have hc := level_contactGap x none
  rw [contactPin,level_a,abs_of_nonneg (sub_nonneg.mpr (amp_range x).1)] at ha
  rw [contactPin,level_b,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (amp_range x).2)] at hb
  rw [contactPin,level_c] at hc
  by_cases hu : crossReal≤x.val
  · have hm : levelMid≤rateAmp x := by
      rw [←level_c]
      have hh := (amp_order (x:=crossRate) (y:=x) hu).1
      change (x.val-crossReal)/4≤_ at hh
      linarith only [hh,hu]
    rw [abs_of_nonneg (sub_nonneg.mpr hm)] at hc
    have hs := product_gain (contactGap_pos x) hc hb
      (by unfold levelB levelMid;linarith only)
    rw [sideOf,decide_eq_true hu,(rate_rectangles x).2]
    linarith only [hs]
  have hm : rateAmp x≤levelMid := by
    rw [←level_c]
    have hh := (amp_order (x:=x) (y:=crossRate) (le_of_not_ge hu)).1
    change (crossReal-x.val)/4≤_ at hh
    linarith only [hh,hu]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm)] at hc
  have hs := product_gain (contactGap_pos x) ha hc
    (by unfold levelA levelMid;linarith only)
  rw [sideOf,decide_eq_false hu,(rate_rectangles x).1]
  linarith only [hs]

end ContactSlack

section RateAnchor

abbrev RateGrid := Bin 11

def gridNear (b : RateGrid) (i : Option Bool) :=
  |(binAim b).val-(contactPin i).val|≤pix 11

open Classical in
def rateAnchor (b : RateGrid) : Action :=
  if h : ∃ i,gridNear b i then contactPin (Classical.choose h) else binAim b

theorem pin_apart {i j : Option Bool} (h : i≠j) :
    1/5≤ |(contactPin i).val-(contactPin j).val| := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> try exact False.elim (h rfl)
  all_goals
    simp only [contactPin,zeroCoordinate,highRate,crossRate,le_abs]
    first | left;linarith only [cross_range] | right;linarith only [cross_range]

theorem bin_at {x : Action} {b : RateGrid} (h : inBin x.val b) :
    |x.val-(binAim b).val|≤pix 11/2 := by
  rw [abs_sub_comm,←sq_le_sq₀ (abs_nonneg _) (by exact div_nonneg (pix_pos _).le (by norm_num)),sq_abs]
  exact bin_squared h

theorem nearest_pin {x : Action} {b : RateGrid} (h : inBin x.val b)
    {i : Option Bool} (hi : gridNear b i) :
    |x.val-(contactPin i).val|≤3*pix 11/2 ∧ |x.val-(contactPin i).val|≤contactGap x := by
  have ha : |x.val-(contactPin i).val|≤3*pix 11/2 := by
    unfold gridNear at hi
    linarith only [abs_sub_le x.val (binAim b).val (contactPin i).val,bin_at h,hi]
  refine ⟨ha,(distances _ _).mpr fun j => ?_⟩
  by_cases he : i=j
  · rw [he]
  have hu := abs_sub_le (contactPin i).val x.val (contactPin j).val
  rw [abs_sub_comm (contactPin i).val x.val] at hu
  norm_num [pix] at ha
  linarith only [hu,ha,pin_apart he]

theorem anchor_bound {x : Action} {b : RateGrid} (h : inBin x.val b) :
    12*(x.val-(rateAnchor b).val)^2≤contactGap x/80 := by
  have ha : |x.val-(rateAnchor b).val|≤3*pix 11/2 ∧
      |x.val-(rateAnchor b).val|≤contactGap x := by
    unfold rateAnchor
    split
    · next hu => exact nearest_pin h (Classical.choose_spec hu)
    next hu =>
      refine ⟨by linarith only [bin_at h,pix_pos 11],(distances _ _).mpr fun j => ?_⟩
      have hb : pix 11< |(binAim b).val-(contactPin j).val| :=
        lt_of_not_ge (fun he => hu ⟨j,he⟩)
      have hc := abs_sub_le (binAim b).val x.val (contactPin j).val
      rw [abs_sub_comm (binAim b).val x.val] at hc
      linarith only [hb,hc,bin_at h]
  have hh := mul_le_mul ha.1 ha.2 (abs_nonneg _) (by unfold pix;positivity)
  rw [←sq,sq_abs] at hh
  norm_num [pix] at hh
  linarith only [hh,contactGap_pos x]

theorem pay_switch (x : Action) (s : Bool) :
    payRate x s≤payRate x (sideOf x)+|rateAmp x-levelMid| := by
  have h : |payRate x true-payRate x false|≤ |rateAmp x-levelMid| := by
    rw [(rate_rectangles x).1,(rate_rectangles x).2,abs_le]
    have hu := le_abs_self (rateAmp x-levelMid)
    have hv := neg_le_abs (rateAmp x-levelMid)
    have hp := abs_nonneg (rateAmp x-levelMid)
    unfold levelMid at hu hv hp ⊢
    unfold levelA levelB
    constructor <;> linarith only [hu,hv,hp]
  cases s <;> cases sideOf x <;> linarith only [abs_nonneg (rateAmp x-levelMid),abs_le.mp h]

theorem side_fee {x : Action} {s : Bool} {k : ℕ} (h : sideCorrect k x s) :
    payRate x s≤levelBill-contactGap x/40+pix (2*k) := by
  have he := pay_switch x s
  rcases h with rfl|h
  · linarith only [fee_contactGap x,pix_pos (2*k)]
  have hh := (amp_pair x crossRate).2
  rw [level_c] at hh
  change |rateAmp x-levelMid|≤ |x.val-crossReal| at hh
  linarith only [he,hh,h,fee_contactGap x]

end RateAnchor

section RateSlot

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {B : BallTables J M K L} {m n : M} {x : Action} {e E : ℝ}

theorem width_bounds (s a : Bool) : 0<payWidth s a ∧ payWidth s a≤5 := by
  cases s <;> cases a <;> norm_num [payWidth,levelA,levelMid,levelB]

theorem aligned_rate (t : Facing J) (x : Action) (s a : Bool) :
    onRay (starVec t x) (rateAmp x) (fun _ => payWidth s a) :=
  ⟨rate_amp_pos x,by rw [rate_amp_sq,rate_norm],fun _ => (width_bounds s a).1⟩

def rateSlot (t : Facing J) (x : Action) (s a : Bool) :=
  axialSlot a (aligned_rate t x s a)

theorem rate_point (t : Facing J) (x : Action) (s a : Bool) :
    conePoint (rateSlot t x s a)=(payWidth s a/rateAmp x) • flatLift (starVec t x) := by
  apply PiLp.ext
  simp only [rateSlot,conePoint,flatLift,axialSlot,travel,radialMean,fair_const]
  rintro (_|j)
  · change 4*(payWidth s a/rateAmp x)=payWidth s a/rateAmp x*4
    ring
  change 3*(payWidth s a/rateAmp x*starVec t x j)=payWidth s a/rateAmp x*(3*starVec t x j)
  ring

theorem rate_identity (t u : Facing J) (x y : Action) (s a : Bool) :
    flatBill (starVec t x) (rateSlot u y s a)=
    (rateAmp x-payWidth s a)^2+payWidth s a/rateAmp y*
      (9*‖starVec t x-starVec u y‖^2-(rateAmp x-rateAmp y)^2) := by
  have h₁ := rate_amp_pos y
  have h₂ := (width_bounds s a).1
  have hh := norm_sub_sq_real (flatLift (starVec t x)) (flatLift (starVec u y))
  rw [lift_amp,lift_amp] at hh
  have h₃ : ‖flatLift (starVec t x)-flatLift (starVec u y)‖^2=9*‖starVec t x-starVec u y‖^2 := by
    rw [flatLift,flatLift,lift_difference,lift_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [h₃] at hh
  rw [flat_lift_cost,rate_point,norm_sub_sq_real,lift_amp,norm_smul,lift_amp,Real.norm_eq_abs,
    abs_of_pos (by positivity),div_mul_cancel₀ _ h₁.ne',real_inner_smul_right]
  have hu : radialSpread (rateSlot u y s a).p=0 := by simp [rateSlot,axialSlot,radialSpread]
  rw [hu]
  field_simp
  linarith only [congrArg (fun z => z*payWidth s a) hh]

theorem rate_upper (t u : Facing J) (x y : Action) (s a : Bool) :
    flatBill (starVec t x) (rateSlot u y s a)≤
      (rateAmp x-payWidth s a)^2+12*((x.val-y.val)^2+‖t.v-u.v‖^2) := by
  have hx := rate_amp_pos y
  have ha : payWidth s a/rateAmp y≤4/3 := by
    rw [div_le_iff₀ hx]
    linarith only [(width_bounds s a).2,(amp_clip y).1]
  have hu := div_nonneg (width_bounds s a).1.le hx.le
  rw [rate_identity]
  linarith only [mul_le_mul_of_nonneg_left (star_cover t u x y) hu,
    mul_nonneg hu (sq_nonneg (rateAmp x-rateAmp y)),
    mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg (x.val-y.val)) (sq_nonneg ‖t.v-u.v‖))]

theorem offer_anchor (t u : Facing J) {b : RateGrid} (hb : inBin x.val b)
    {k : ℕ} {s : Bool} (hc : sideCorrect k x s) :
    (fair fun a => flatBill (starVec t x) (rateSlot u (rateAnchor b) s a))≤
    levelBill-contactGap x/80+pix (2*k)+12*‖t.v-u.v‖^2 := by
  apply (fair_mono (rate_upper t u x (rateAnchor b) s)).trans
  have hu := side_fee hc
  simp only [payRate,fair] at hu ⊢
  linarith only [hu,anchor_bound hb]

end RateSlot

end Feedback

#print axioms Feedback.cross_range
#print axioms Feedback.level_a
#print axioms Feedback.level_b
#print axioms Feedback.level_c
#print axioms Feedback.amp_order
#print axioms Feedback.amp_range
#print axioms Feedback.amp_clip
#print axioms Feedback.small_tolerance
#print axioms Feedback.azimuth_nonnegative
#print axioms Feedback.level_split
#print axioms Feedback.rate_split
#print axioms Feedback.debit_lower
#print axioms Feedback.debit_sum
#print axioms Feedback.debit_choice
#print axioms Feedback.debit_required
#print axioms Feedback.joint_charge
#print axioms Feedback.star_canonical
#print axioms Feedback.bank_amplitude_dense
#print axioms Feedback.rate_represented
#print axioms Feedback.debit_anchor
#print axioms Feedback.star_floor
#print axioms Feedback.point_away
#print axioms Feedback.angular_chord
#print axioms Feedback.coherent_anchor
#print axioms Feedback.star_chord
#print axioms Feedback.near_contact
#print axioms Feedback.freeze_exact
#print axioms Feedback.cold_map
#print axioms Feedback.cold_equations
#print axioms Feedback.cold_world
#print axioms Feedback.frozen_test
#print axioms Feedback.tolerance_at
#print axioms Feedback.contact_necessary
#print axioms Feedback.joint_tally
#print axioms Feedback.locked_keys
#print axioms Feedback.six_tags
#print axioms Feedback.contact_cut
#print axioms Feedback.contactGap_pos
#print axioms Feedback.distances
#print axioms Feedback.level_contactGap
#print axioms Feedback.product_gain
#print axioms Feedback.rate_rectangles
#print axioms Feedback.fee_contactGap
#print axioms Feedback.pin_apart
#print axioms Feedback.bin_at
#print axioms Feedback.nearest_pin
#print axioms Feedback.anchor_bound
#print axioms Feedback.pay_switch
#print axioms Feedback.side_fee
#print axioms Feedback.width_bounds
#print axioms Feedback.aligned_rate
#print axioms Feedback.rate_point
#print axioms Feedback.rate_identity
#print axioms Feedback.rate_upper
#print axioms Feedback.offer_anchor
