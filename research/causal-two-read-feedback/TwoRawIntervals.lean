import TwoStack
import TwoWheel

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RawIntervals

variable {M K L : Type} {e online s : Bool} {I : Panel M} {m : M}
    {D : SDevice M K L} {T : Test} {x y t C : ℝ}

def rawPriced (I : Panel M) (D : SDevice M K L) (C : ℝ) :=
  ∀ m e,I.active m e → unitPt (I.lo m e) ∧ unitPt (I.hi m e) ∧ I.lo m e≤I.hi m e ∧
    gap (I.lo m e) e (testRow D m)≤C ∧ gap (I.hi m e) e (testRow D m)≤C

theorem convex_square (e : Bool) (a b : Direction) (z y : Bool) (p : Report)
    (u v r : ℝ) :
    squareFee (mix u v r) e a z b y p=
      mix (squareFee u e a z b y p) (squareFee v e a z b y p) r-4*variance u v r := by
  unfold squareFee mix variance replyGain scaleAt ripple
  ring

theorem convex_gap (e : Bool) (T : Test) (u v r : ℝ) :
    gap (mix u v r) e T=mix (gap u e T) (gap v e T) r-4*variance u v r := by
  simp only [gap,chargeZ,fair,convex_square]
  unfold mix
  ring

theorem gap_interval (h : gap x e T≤C) (h' : gap y e T≤C) (ht : t∈Set.Icc x y) :
    gap t e T+4*((t-x)*(y-t))≤C := by
  obtain ⟨r,hr,rfl⟩ := blend_between ht
  have he : (mix x y r-x)*(y-mix x y r)=variance x y r := by
    unfold mix variance
    ring
  rw [convex_gap,he,sub_add_cancel]
  exact mix_le hr h h'

theorem raw_cost (hp : rawPriced I D C) (hh : holds I m e x) :
    gap x e (testRow D m)≤C := by
  have ht := (hp _ _ hh.1).2.2.2
  refine le_trans (le_add_of_nonneg_right ?_) (gap_interval ht.1 ht.2 hh.2)
  exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hh.2.1) (sub_nonneg.mpr hh.2.2))

theorem raw_chart (hp : rawPriced I D C) (hc : C<2) : priced I (chartOf D) C := by
  intro m e h
  obtain ⟨hl,hh,hu,ha,hb⟩ := hp m e h
  exact ⟨hl,hh,hu,fun z => owner_required (slot_forced hl (ha.trans_lt hc) z),
    (projection hl e D m).trans ha,(projection hh e D m).trans hb⟩

theorem raw_envelope [Finite M] (h : squareServes online s C D) :
    ∃ I,spans I s ∧ (online=true → stable I s) ∧ rawPriced I D C := by
  obtain ⟨u,hu,hF⟩ := h
  refine ⟨envelope u s,trace_span _ _,?_,?_⟩
  · intro ho
    obtain ⟨P,rfl⟩ := hF ho
    exact trace_stable _ _
  intro m e ha
  have he := endpoint_in ha isClosed_Icc (trace_range _ _ _ _)
  refine ⟨he.1,he.2,?_,?_⟩
  · obtain ⟨x,hx⟩ := ha
    have hh := trace_holds hx
    exact hh.2.1.trans hh.2.2
  apply endpoint_in ha (isClosed_le (gap_continuous e (testRow D m)) continuous_const)
  rintro x ⟨w,rfl,rfl,rfl⟩
  exact hu w

theorem raw_deploy (h : spans I s) (ht : online=true → stable I s) (hp : rawPriced I D C) :
    squareServes online s C D := by
  by_cases ho : online=true
  · obtain ⟨P,hP⟩ := build_process h (ht ho)
    exact ⟨P.run,fun w => raw_cost hp (hP w),fun _ => ⟨P,rfl⟩⟩
  have hh (w : Word) := h _ (word_valid s w) _ (coord_in w)
  choose f hf using hh
  exact ⟨f,fun w => raw_cost hp (hf w),fun hu => (ho hu).elim⟩

theorem raw_certificate [Fintype M] :
    squareServes online s C D ↔
      ∃ I,noHoles I s ∧ (online=true → stable I s) ∧ rawPriced I D C := by
  constructor
  · intro h
    obtain ⟨I,hi,ht,hp⟩ := raw_envelope h
    exact ⟨I,(spans_iff I s).mp hi,ht,hp⟩
  rintro ⟨I,hi,ht,hp⟩
  exact raw_deploy ((spans_iff I s).mpr hi) ht hp

end RawIntervals

section Rim

def intensity (x : ℝ) := normAt (ripple x)
def weak := intensity 0
def strong := intensity 1
def middle := (weak+strong)/2
def halfSpan := (strong-weak)/2
def sixCost := halfSpan^2/2

theorem intensity_pos (x : ℝ) : 0< intensity x := norm_pos _

theorem intensity_sq (x : ℝ) : intensity x^2=16+scaleAt x^2 := norm_squared _

theorem weak_sq : weak^2=20 := by norm_num [weak,intensity_sq,scaleAt,ripple]
theorem strong_sq : strong^2=32 := by norm_num [strong,intensity_sq,scaleAt,ripple]

theorem weak_range : 447/100<weak ∧ weak<448/100 := by
  have hp : 0<weak := intensity_pos _
  constructor <;> nlinarith only [weak_sq,hp]

theorem strong_range : 565/100<strong ∧ strong<566/100 := by
  have hp : 0<strong := intensity_pos _
  constructor <;> nlinarith only [strong_sq,hp]

theorem middle_range : 5<middle ∧ middle<51/10 := by
  unfold middle
  constructor <;> linarith only [weak_range,strong_range]

theorem span_range : 1/2<halfSpan ∧ halfSpan<3/5 := by
  unfold halfSpan
  constructor <;> linarith only [weak_range,strong_range]

theorem six_range : 1/8<sixCost ∧ sixCost<1/4 := by
  unfold sixCost
  constructor <;> nlinarith only [span_range]

theorem radial_values : weak=middle-halfSpan ∧ strong=middle+halfSpan := by
  unfold middle halfSpan
  constructor <;> ring

theorem intensity_range {x : ℝ} (hx : unitPt x) : 4≤ intensity x ∧ intensity x≤6 := by
  have ht := scale_range hx
  have hh := intensity_sq x
  have hp := intensity_pos x
  constructor <;> nlinarith only [ht,hh,hp,sq_nonneg (scaleAt x)]

theorem scale_line (x : ℝ) : scaleAt x=2+2*x := by unfold scaleAt ripple;ring

theorem intensity_diff {x y : ℝ} (hx : unitPt x) (hy : unitPt y) (h : y≤x) :
    2/3*(x-y)≤ intensity x-intensity y ∧ intensity x-intensity y≤2*(x-y) := by
  have hi := intensity_range hx
  have hj := intensity_range hy
  have hh := scale_range hx
  have hl := scale_range hy
  have he : (intensity x-intensity y)*(intensity x+intensity y)=
      (2*(x-y))*(scaleAt x+scaleAt y) := by
    rw [show 2*(x-y)=scaleAt x-scaleAt y by rw [scale_line,scale_line];ring]
    linarith only [intensity_sq x,intensity_sq y]
  have hp : 0< intensity x+intensity y := by linarith only [hi,hj]
  constructor
  · rw [←mul_le_mul_iff_left₀ hp,he]
    have hs : 2/3*(intensity x+intensity y)≤2*(scaleAt x+scaleAt y) := by
      linarith only [hi,hj,hh,hl]
    linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)]
  rw [←mul_le_mul_iff_left₀ hp,he]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi,hj,hh,hl])
    (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

end Rim

section RimCharge

theorem inward_sq (x : ℝ) (b : Direction) (f : Bool → Report) :
    (|amplitude f|-intensity x)^2≤(biasX b f-4)^2+(|biasY b f|-scaleAt x)^2 := by
  let u : V2 := !₂[biasX b f,|biasY b f|]
  let v : V2 := !₂[4,scaleAt x]
  have hu : ‖u‖=|amplitude f| := by
    rw [←sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),norm_two]
    change biasX b f^2+|biasY b f|^2=_
    rw [sq_abs,sq_abs,vector_norm]
  have hv : ‖v‖=intensity x := by
    rw [←sq_eq_sq₀ (norm_nonneg _) (intensity_pos x).le,norm_two,intensity_sq]
    change (4:ℝ)^2+scaleAt x^2=_
    norm_num
  have hh := sq_le_sq.mpr ((abs_norm_sub_norm_le u v).trans (le_abs_self _))
  rw [hu,hv,norm_two] at hh
  exact hh

theorem radial_charge {x : ℝ} (hx : unitPt x) (e : Bool)
    (a : Direction) (z : Bool) (b : Direction) (f : Bool → Report) :
    (|level f|-8)^2+(|amplitude f|-intensity x)^2+surplus f≤chargeZ x e a z b f := by
  have hs : 0≤scaleAt x := by linarith only [(scale_range hx).1]
  rw [receipt_cost]
  linarith only [term_base (level f) (by norm_num : (0:ℝ)≤8) (level_bound a z),
    term_base (biasY b f) hs (side_bound a e z),inward_sq x b f]

theorem large_answer {x : ℝ} (hx : unitPt x)
    {e z : Bool} {a b : Direction} {f : Bool → Report}
    (h : chargeZ x e a z b f≤2) :
    6< |level f| ∧ 2< |amplitude f| ∧ surplus f≤2 := by
  have hu := (radial_charge hx e a z b f).trans h
  have ha := sq_nonneg (|level f|-8)
  have hb := sq_nonneg (|amplitude f|-intensity x)
  have hc := surplus_nonneg f
  refine ⟨?_,?_,by linarith only [hu,ha,hb]⟩
  · by_contra! hh
    have hx' : 2≤8-|level f| := by linarith only [hh]
    linarith only [pow_le_pow_left₀ (by norm_num) hx' 2,hu,hb,hc]
  by_contra! hh
  have hx' : 2≤ intensity x-|amplitude f| := by linarith only [hh,intensity_range hx]
  linarith only [pow_le_pow_left₀ (by norm_num) hx' 2,hu,ha,hc]

def receiptKey (q : Report) := (positiveTag q.1,positiveTag q.2)

theorem positive_exact {r : Bool} {x : ℝ} (h : 0<x*sg r) : positiveTag x=r := by
  cases r
  · simp only [sg,Bool.false_eq_true,ite_false] at h
    simp [positiveTag,show ¬0≤x by linarith only [h]]
  simp only [sg,ite_true] at h
  simp [positiveTag,show 0≤x by linarith only [h]]


theorem shifted_tag {r : Bool} {x t : ℝ} (ht : 2<t) (h : (x-sg r*t)^2≤2) :
    positiveTag x=r := by
  apply positive_exact
  by_contra! hx
  rw [sub_sq,mul_pow (sg r),sg_sq] at h
  nlinarith only [h,ht,sq_nonneg x,mul_nonpos_of_nonpos_of_nonneg hx (show 0≤t by
    linarith only [ht])]

theorem large_key {f : Bool → Report} {r : Bool} (hl : 0<level f*sg r)
    (hu : 6< |level f|) (hv : 2< |amplitude f|) (hs : surplus f≤2) (y : Bool) :
    receiptKey (f (chooseY f y))=(r,y) := by
  have he := (saved_dist axis f y).trans_le hs
  rw [dist_two] at he
  change ((f (chooseY f y)).1-level f)^2+
    ((f (chooseY f y)).2-sg y*‖lastPair (tap axis f)‖)^2≤2 at he
  have ht : sg r*|level f|=level f := by
    rw [←orient_left,positive_exact hl,←mul_assoc,←pow_two,sg_sq,one_mul]
  rw [tap_radius,←ht] at he
  exact Prod.ext
    (shifted_tag (by linarith only [hu] : 2< |level f|) ((le_add_of_nonneg_right
      (sq_nonneg _)).trans he))
    (shifted_tag hv ((le_add_of_nonneg_left (sq_nonneg _)).trans he))

end RimCharge

section LaneBill

abbrev Key := Bool × Bool

variable {M K L : Type} {x : ℝ} {m : M} {D : SDevice M K L} {e : Bool}

def archiveKey (D : SDevice M K L) (l : L) := receiptKey (D.answer l)
def loud (D : SDevice M K L) (l : L) := |(D.answer l).2|

def readCode (D : SDevice M K L) (m : M) (p : Key) :=
  let j := alignedSlot D m p.1
  D.save j (chooseY (reported D j) p.2)

def properly (D : SDevice M K L) (m : M) :=
  ∀ p, archiveKey D (readCode D m p)=p

def billAt (D : SDevice M K L) (m : M) (t : ℝ) :=
  ∑ p : Key,(loud D (readCode D m p)-t)^2

def branchRate (D : SDevice M K L) (m : M) (x : ℝ) (e r : Bool) :=
  let j := alignedSlot D m r
  chargeZ x e (D.first m) (side (D.first m) r) (D.next j) (reported D j)

theorem both_rates (D : SDevice M K L) (m : M) (x : ℝ) (e : Bool) :
    gap x e (testRow D m)=fair (branchRate D m x e) := by
  rw [gap,fair_reindex _ (side (D.first m) false),fair]
  have hh : side (D.first m) true= !(side (D.first m) false) := side_flip _ false
  simp only [branchRate,alignedSlot,hh]
  rfl

theorem rate_limited (hx : unitPt x) (h : gap x e (testRow D m)≤1) (r : Bool) :
    branchRate D m x e r≤2 := by
  rw [both_rates,fair_reindex _ r] at h
  have hh : 0≤branchRate D m x e (!r) := charge_nonneg hx _ _ _ _ _
  linarith only [hh,h]

theorem correctly_keyed (hx : unitPt x) (h : gap x e (testRow D m)≤1) : properly D m := by
  rintro ⟨r,y⟩
  have hn := (slot_forced hx (h.trans_lt (by norm_num)) r).1
  obtain ⟨ha,hb,hc⟩ := large_answer hx (rate_limited hx h r)
  exact large_key hn ha hb hc y

theorem chosen_value (f : Bool → Report) (y : Bool) :
    (f (chooseY f y)).2=((f true).2+(f false).2)/2+sg y*|amplitude f| := by
  rw [←orient_left]
  unfold chooseY
  cases positiveTag (amplitude f) <;> cases y <;> norm_num [sg,polarity,amplitude] <;> ring

theorem unsigned_error {v : ℝ} (ht : 0≤x) (y : Bool) :
    (|v|-x)^2≤(v-sg y*x)^2 := by
  have he : v*sg y≤ |v| := (le_abs_self _).trans_eq
    (by rw [abs_mul,sg_abs,mul_one])
  rw [sub_sq,sub_sq,sq_abs,mul_pow (sg y),sg_sq]
  linarith only [mul_le_mul_of_nonneg_right he ht]

theorem single_bill {a b : Direction} {z : Bool} {f : Bool → Report} (hx : unitPt x)
    (e : Bool) :
    (∑ y : Bool,(|(f (chooseY f y)).2|-intensity x)^2)≤2*chargeZ x e a z b f := by
  refine (Finset.sum_le_sum (fun y _ => unsigned_error (intensity_pos x).le y)).trans ?_
  rw [Fintype.sum_bool,chosen_value,chosen_value]
  have hh := radial_charge hx e a z b f
  simp only [surplus,show sg false= -1 by rfl,show sg true=1 by rfl] at hh ⊢
  linarith only [hh,sq_nonneg (|level f|-8),sq_nonneg (((f true).1-(f false).1)/2)]

theorem radial_bill (D : SDevice M K L) (m : M) (e : Bool) (hx : unitPt x) :
    billAt D m (intensity x)≤4*gap x e (testRow D m) := by
  have hh (r : Bool) :
      (∑ y : Bool,(loud D (readCode D m (r,y))-intensity x)^2)≤2*branchRate D m x e r :=
    single_bill (f:=reported D (alignedSlot D m r)) hx e
  rw [billAt,Fintype.sum_prod_type,Fintype.sum_bool,both_rates,fair]
  linarith only [hh false,hh true]

end LaneBill

section Palette

variable {M K L : Type} {D : SDevice M K L} {m u v : M}

open Classical in
def changed (D : SDevice M K L) (u v : M) :=
  Finset.univ.filter (fun p : Key => readCode D u p≠readCode D v p)

open Classical in
def palette (D : SDevice M K L) (u v : M) :=
  (Finset.univ.image (readCode D u))∪((changed D u v).image (readCode D v))

theorem key_card : Fintype.card Key=4 := by decide

theorem changed_iff {p : Key} : p∈changed D u v ↔ readCode D u p≠readCode D v p := by
  classical
  simp only [changed,Finset.mem_filter,Finset.mem_univ,true_and]

theorem key_injective (hm : properly D m) : Function.Injective (readCode D m) :=
  Function.LeftInverse.injective (g:=archiveKey D) hm

theorem palette_size (hu : properly D u) (hv : properly D v) :
    (palette D u v).card=4+(changed D u v).card := by
  classical
  have hh : Disjoint (Finset.univ.image (readCode D u))
      ((changed D u v).image (readCode D v)) := by
    refine Finset.disjoint_left.mpr ?_
    intro l ha hb
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hb
    have ht : q=p := (hv q).symm.trans ((congrArg (archiveKey D) he).trans (hu p))
    subst q
    exact (changed_iff.mp hq) he.symm
  rw [palette,Finset.card_union_of_disjoint hh,
    Finset.card_image_of_injective _ (key_injective hu),
    Finset.card_image_of_injective _ (key_injective hv),Finset.card_univ,key_card]

theorem palette_bound [Fintype L] (hu : properly D u) (hv : properly D v) :
    4+(changed D u v).card≤Fintype.card L := by
  rw [←palette_size hu hv]
  exact Finset.card_le_univ _

theorem palette_exhausted [Fintype L] (hu : properly D u) (hv : properly D v)
    (hc : Fintype.card L≤4+(changed D u v).card) (hm : properly D m) (p : Key) :
    readCode D m p=readCode D u p ∨ readCode D m p=readCode D v p := by
  classical
  have ht : palette D u v=Finset.univ :=
    Finset.eq_univ_of_card _ ((palette_size hu hv).trans (le_antisymm (palette_bound hu hv) hc))
  have hl : readCode D m p∈palette D u v := ht.symm ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp hl with ha|ha
  · obtain ⟨q,_,he⟩ := Finset.mem_image.mp ha
    have hq : q=p := (hu q).symm.trans ((congrArg (archiveKey D) he).trans (hm p))
    exact Or.inl (hq ▸ he.symm)
  obtain ⟨q,_,he⟩ := Finset.mem_image.mp ha
  have hq : q=p := (hv q).symm.trans ((congrArg (archiveKey D) he).trans (hm p))
  exact Or.inr (hq ▸ he.symm)

end Palette

section EndpointTax

variable {M K L : Type} {D : SDevice M K L} {u v : M} {C : ℝ}

def endpointTax (D : SDevice M K L) (u v : M) (p : Key) :=
  (loud D (readCode D u p)-weak)^2+(loud D (readCode D v p)-strong)^2-
    2*halfSpan^2+(if p∈changed D u v then 2*halfSpan^2 else 0)

theorem same_tax {p : Key} (hp : p∉changed D u v) :
    endpointTax D u v p=2*(loud D (readCode D u p)-middle)^2 := by
  have he : readCode D u p=readCode D v p :=
    not_not.mp (fun h => hp (changed_iff.mpr h))
  rw [endpointTax,ite_eq_right hp,←he,radial_values.1,radial_values.2]
  ring

theorem changed_tax {p : Key} (hp : p∈changed D u v) :
    endpointTax D u v p=
      (loud D (readCode D u p)-weak)^2+(loud D (readCode D v p)-strong)^2 := by
  rw [endpointTax,ite_eq_left hp,sub_add_cancel]

theorem tax_positive (D : SDevice M K L) (u v : M) (p : Key) : 0≤endpointTax D u v p := by
  by_cases hp : p∈changed D u v
  · rw [changed_tax hp]
    positivity
  rw [same_tax hp]
  positivity

theorem bill_identity (D : SDevice M K L) (u v : M) :
    (∑ p,endpointTax D u v p)+2*(4-((changed D u v).card:ℝ))*halfSpan^2=
      billAt D u weak+billAt D v strong := by
  unfold endpointTax billAt
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,key_card,nsmul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

def atCorners (D : SDevice M K L) (u v : M) (C : ℝ) :=
  properly D u ∧ properly D v ∧ billAt D u weak+billAt D v strong≤8*C

theorem corner_floor (h : atCorners D u v C) :
    (4-((changed D u v).card:ℝ))*halfSpan^2/4≤C := by
  have he := Finset.sum_nonneg (s:=Finset.univ)
    (fun p _ => tax_positive D u v p)
  linarith only [he,bill_identity D u v,h.2.2]

theorem corner_each (h : atCorners D u v C) (p : Key) :
    endpointTax D u v p≤8*C-2*(4-((changed D u v).card:ℝ))*halfSpan^2 := by
  have he := Finset.single_le_sum (s:=Finset.univ)
    (fun q _ => tax_positive D u v q) (Finset.mem_univ p)
  linarith only [he,bill_identity D u v,h.2.2]

theorem cost_endpoints [Fintype L] (h : atCorners D u v C) :
    (8-(Fintype.card L:ℝ))*halfSpan^2/4≤C := by
  have he : (4:ℝ)+(changed D u v).card≤Fintype.card L := by
    exact_mod_cast palette_bound h.1 h.2.1
  linarith only [corner_floor h,mul_le_mul_of_nonneg_right he (sq_nonneg halfSpan)]

theorem take_corners {I : Panel M} {s e : Bool} (h : spans I s) (hp : rawPriced I D C)
    (he : enabled s e) (hc : C≤1) : ∃ u v,atCorners D u v C := by
  have hx : unitPt 0 := ⟨le_rfl,zero_le_one⟩
  have hy : unitPt 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,hu⟩ := h _ he _ hx
  obtain ⟨v,hv⟩ := h _ he _ hy
  have ha := raw_cost hp hu
  have hb := raw_cost hp hv
  refine ⟨u,v,correctly_keyed hx (ha.trans hc),correctly_keyed hy (hb.trans hc),?_⟩
  unfold weak strong
  linarith only [ha,hb,radial_bill D u e hx,radial_bill D v e hy]

end EndpointTax

section SixPressure

def sixSlack (t : ℝ) := sixCost+t^4

variable {M K L : Type} {D : SDevice M K L} {u v m : M} {t C : ℝ}

theorem six_near (ht : 0≤t) (hu : t≤1/4) : sixSlack t<1/2 := by
  unfold sixSlack
  linarith only [six_range,pow_le_pow_left₀ ht hu 4]

theorem six_changes [Fintype L] (hl : Fintype.card L≤6)
    (h : atCorners D u v (sixSlack t)) (ht : 0≤t) (hu : t≤1/4) :
    (changed D u v).card=2 := by
  have hm := palette_bound h.1 h.2.1
  by_contra hn
  have he : ((changed D u v).card:ℝ)≤1 := by
    exact_mod_cast (show (changed D u v).card≤1 by omega)
  have hc := corner_floor h
  unfold sixSlack sixCost at hc
  have hp : 1/4<halfSpan^2 := by nlinarith only [span_range]
  linarith only [hc,hp,mul_le_mul_of_nonneg_right he (sq_nonneg halfSpan),
    pow_le_pow_left₀ ht hu 4]

theorem label_center {a b : ℝ} (he : (a-b)^2≤8*t^4)
    (hb : (b-middle)^2=halfSpan^2) :
    halfSpan^2-6*t^2≤(a-middle)^2 := by
  have hh : |a-b|≤3*t^2 := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [he,pow_nonneg (sq_nonneg t) 2]
  have hl : |b-middle|≤1 := by
    rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,hb]
    nlinarith only [span_range]
  have hp : |(a-b)*(b-middle)|≤3*t^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans hh
  linarith only [abs_le.mp hp,hb,sq_nonneg (a-b)]

theorem pressured_label [Fintype L] (hl : Fintype.card L≤6)
    (h : atCorners D u v (sixSlack t)) (ht : 0≤t) (hu : t≤1/4)
    (hm : properly D m) {p : Key} (hp : p∈changed D u v) :
    halfSpan^2-6*t^2≤(loud D (readCode D m p)-middle)^2 := by
  have hd := six_changes hl h ht hu
  have hh := corner_each h p
  rw [changed_tax hp,hd,sixSlack,sixCost] at hh
  push_cast at hh
  rcases palette_exhausted h.1 h.2.1 (by omega) hm p with he|he
  · rw [he]
    apply label_center (b:=weak)
    · linarith only [hh,sq_nonneg (loud D (readCode D v p)-strong)]
    rw [radial_values.1]
    ring
  rw [he]
  apply label_center (b:=strong)
  · linarith only [hh,sq_nonneg (loud D (readCode D u p)-weak)]
  rw [radial_values.2]
  ring

theorem pressure_bill [Fintype L] (hl : Fintype.card L≤6)
    (h : atCorners D u v (sixSlack t)) (ht : 0≤t) (hu : t≤1/4)
    (hm : properly D m) : 4*(sixCost-3*t^2)≤billAt D m middle := by
  have hh := Finset.sum_le_sum (s:=changed D u v)
    (fun p hp => pressured_label hl h ht hu hm hp)
  rw [Finset.sum_const,six_changes hl h ht hu,nsmul_eq_mul] at hh
  unfold billAt
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
    (changed D u v)) (fun _ _ _ => sq_nonneg _))
  unfold sixCost
  push_cast at hh
  linarith only [hh]

end SixPressure

section CenterGate

def crossing := (√(middle^2-16)-2)/2
def quartic (x : ℝ) := (scaleAt x^2+3)^2-160

theorem crossing_range : 1/2<crossing ∧ crossing<3/5 := by
  have hh : 0<middle^2-16 := by nlinarith only [middle_range]
  have he := Real.sq_sqrt hh.le
  have ht := Real.sqrt_nonneg (middle^2-16)
  unfold crossing
  constructor <;> nlinarith only [hh,he,ht,middle_range]

theorem crossing_unit : unitPt crossing :=
  ⟨by linarith only [crossing_range],by linarith only [crossing_range]⟩

theorem crossing_value : intensity crossing=middle := by
  rw [←sq_eq_sq₀ (intensity_pos _).le (by linarith only [middle_range]),
    intensity_sq,scale_line]
  unfold crossing
  have hh : 0<middle^2-16 := by nlinarith only [middle_range]
  linarith only [Real.sq_sqrt hh.le]

theorem crossing_zero : quartic crossing=0 := by
  have he : scaleAt crossing^2+3=middle^2-13 := by
    have hh := intensity_sq crossing
    rw [crossing_value] at hh
    linarith only [hh]
  have hf : middle^2-13=weak*strong/2 := by
    unfold middle
    linarith only [weak_sq,strong_sq]
  rw [quartic,he,hf,div_pow,mul_pow,weak_sq,strong_sq]
  norm_num

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
    {u v m : M} {s e : Bool} {t C : ℝ}

theorem center_minimum [Fintype L] (hl : Fintype.card L≤6)
    (h : atCorners D u v (sixSlack t)) (ht : 0≤t) (hu : t≤1/4)
    (hm : properly D m) (e : Bool) :
    sixCost-3*t^2≤gap crossing e (testRow D m) := by
  have hh := radial_bill D m e crossing_unit
  rw [crossing_value] at hh
  linarith only [hh,pressure_bill hl h ht hu hm]

theorem cross_blocked [Fintype L] (hl : Fintype.card L≤6)
    (h : spans I s) (hp : rawPriced I D (sixSlack t)) (he : enabled s e)
    (ht : 0≤t) (hu : t≤1/4) : blocked I e crossing t := by
  have hc : sixSlack t≤1 := by linarith only [six_near ht hu]
  obtain ⟨u,v,hh⟩ := take_corners h hp he hc
  intro m x y hx hy ha hb
  have hm := correctly_keyed (priced_unit (raw_chart hp (by linarith only [hc])) hx)
    ((raw_cost hp hx).trans hc)
  have hx' : t<crossing-x := by linarith only [ha]
  have hy' : t<y-crossing := by linarith only [hb]
  have hg := gap_interval (raw_cost hp hx) (raw_cost hp hy)
    (show crossing∈Set.Icc x y from ⟨by linarith only [ht,hx'],by linarith only [ht,hy']⟩)
  have hf := (mul_le_mul_of_nonneg_left hy'.le ht).trans_lt
    (mul_lt_mul_of_pos_right hx' (ht.trans_lt hy'))
  have hi := pow_le_pow_left₀ ht (show t≤1 by linarith only [hu]) 2
  have hd := mul_le_mul_of_nonneg_left hi (sq_nonneg t)
  unfold sixSlack at hg
  linarith only [hg,hf,hd,center_minimum hl hh ht hu hm e]

theorem six_floor {m k l : ℕ} {online : Bool} (hl : l≤6)
    (h : affordable online s m k l C) : sixCost≤C := by
  by_cases hc : C≤1
  · obtain ⟨M,K,L,_,_,_,D,_,_,hl',hd⟩ := h
    obtain ⟨I,hi,_,hp⟩ := raw_envelope hd
    obtain ⟨u,v,hu⟩ := take_corners hi hp (Or.inr rfl) hc
    have he : (Fintype.card L:ℝ)≤6 := by exact_mod_cast hl'.trans hl
    unfold sixCost
    linarith only [cost_endpoints hu,mul_le_mul_of_nonneg_right he (sq_nonneg halfSpan)]
  linarith only [hc,six_range]

end CenterGate

end Feedback

#print axioms Feedback.convex_square
#print axioms Feedback.convex_gap
#print axioms Feedback.gap_interval
#print axioms Feedback.raw_cost
#print axioms Feedback.raw_chart
#print axioms Feedback.raw_envelope
#print axioms Feedback.raw_deploy
#print axioms Feedback.raw_certificate
#print axioms Feedback.intensity_pos
#print axioms Feedback.intensity_sq
#print axioms Feedback.weak_sq
#print axioms Feedback.strong_sq
#print axioms Feedback.weak_range
#print axioms Feedback.strong_range
#print axioms Feedback.middle_range
#print axioms Feedback.span_range
#print axioms Feedback.six_range
#print axioms Feedback.radial_values
#print axioms Feedback.intensity_range
#print axioms Feedback.scale_line
#print axioms Feedback.intensity_diff
#print axioms Feedback.inward_sq
#print axioms Feedback.radial_charge
#print axioms Feedback.large_answer
#print axioms Feedback.positive_exact
#print axioms Feedback.shifted_tag
#print axioms Feedback.large_key
#print axioms Feedback.both_rates
#print axioms Feedback.rate_limited
#print axioms Feedback.correctly_keyed
#print axioms Feedback.chosen_value
#print axioms Feedback.unsigned_error
#print axioms Feedback.single_bill
#print axioms Feedback.radial_bill
#print axioms Feedback.key_card
#print axioms Feedback.changed_iff
#print axioms Feedback.key_injective
#print axioms Feedback.palette_size
#print axioms Feedback.palette_bound
#print axioms Feedback.palette_exhausted
#print axioms Feedback.same_tax
#print axioms Feedback.changed_tax
#print axioms Feedback.tax_positive
#print axioms Feedback.bill_identity
#print axioms Feedback.corner_floor
#print axioms Feedback.corner_each
#print axioms Feedback.cost_endpoints
#print axioms Feedback.take_corners
#print axioms Feedback.six_near
#print axioms Feedback.six_changes
#print axioms Feedback.label_center
#print axioms Feedback.pressured_label
#print axioms Feedback.pressure_bill
#print axioms Feedback.crossing_range
#print axioms Feedback.crossing_unit
#print axioms Feedback.crossing_value
#print axioms Feedback.crossing_zero
#print axioms Feedback.center_minimum
#print axioms Feedback.cross_blocked
#print axioms Feedback.six_floor
