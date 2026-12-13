import TwoSpectral

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section AlignmentForce

def side (a : Direction) (r : Bool) : Bool := if 0≤a.x then r else !r

def alignedSlot {M K L : Type} (D : SDevice M K L) (m : M) (r : Bool) :=
  D.write m (side (D.first m) r)

def owns {M K L : Type} (D : SDevice M K L) (j : K) (e r : Bool) :=
  0<level (reported D j)*sg r ∧
  0<biasY (D.next j) (reported D j)*sg e*sg r

theorem side_product (a : Direction) (r : Bool) :
    sg (side a r)*a.x=sg r*|a.x| := by
  unfold side
  split
  · rw [abs_of_nonneg (by assumption)]
  rw [sg_neg,abs_of_neg (by linarith),mul_neg,neg_mul]

theorem side_flip (a : Direction) (r : Bool) : side a (!r)= !(side a r) := by
  unfold side
  split <;> rfl

theorem charge_nonneg {x : ℝ} (hx : unitPt x) (e : Bool)
    (a : Direction) (z : Bool) (b : Direction) (f : Bool → Report) :
    0≤chargeZ x e a z b f :=
  (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (receipt_bound hx e _ _ _ _)

theorem force_credit {x : ℝ} (hx : unitPt x) (e : Bool)
    {a : Direction} {z : Bool} {b : Direction} {f : Bool → Report}
    (hc : chargeZ x e a z b f<4) :
    0<level f*(sg z*a.x) ∧ 0<biasY b f*(sg e*sg z*a.x) := by
  have hs : 0≤scaleAt x := by linarith only [(scale_range hx).1]
  have ht := (sq_nonneg _).trans
    (term_base (level f) (by norm_num : (0:ℝ)≤8) (level_bound a z))
  have hu := (sq_nonneg _).trans (term_base (biasY b f) hs (side_bound a e z))
  rw [receipt_cost] at hc
  constructor
  · by_contra! h
    linarith only [hc,term_bad (by norm_num : (0:ℝ)≤8) h,hu,sq_nonneg (biasX b f-4),
      surplus_nonneg f]
  by_contra! h
  have he : 4≤scaleAt x^2 := by nlinarith only [(scale_range hx).1]
  linarith only [hc,term_bad hs h,ht,he,sq_nonneg (biasX b f-4),surplus_nonneg f]

variable {M K L : Type} {D : SDevice M K L} {j : K} {m : M} {e f r t : Bool} {x : ℝ}

theorem slot_forced (hx : unitPt x) (hc : gap x e (testRow D m)<2) (r : Bool) :
    owns D (alignedSlot D m r) e r := by
  let a:=D.first m
  let z:=side a r
  let j:=D.write m z
  have hh : chargeZ x e a z (D.next j) (reported D j)<4 := by
    rw [gap,fair_reindex _ z] at hc
    change (chargeZ x e a z (D.next j) (reported D j)+
      chargeZ x e a (!z) (D.next (D.write m (!z))) (reported D (D.write m (!z))))/2<2 at hc
    linarith only [hc,charge_nonneg hx e a (!z) (D.next (D.write m (!z)))
      (reported D (D.write m (!z)))]
  obtain ⟨h₁,h₂⟩ := force_credit hx e hh
  unfold z at h₁ h₂
  rw [side_product,←mul_assoc] at h₁
  rw [mul_assoc (sg e),side_product,←mul_assoc,←mul_assoc] at h₂
  exact ⟨pos_of_mul_pos_left h₁ (abs_nonneg _),pos_of_mul_pos_left h₂ (abs_nonneg _)⟩

theorem unique_slot (h : owns D j e r) (h' : owns D j f t) : e=f ∧ r=t := by
  have hr : r=t := by
    by_contra he
    have hh := h.1
    rw [Bool.eq_not_of_ne he,sg_neg,mul_neg] at hh
    linarith only [hh,h'.1]
  subst t
  refine ⟨?_,rfl⟩
  by_contra he
  have hh := h.2
  rw [Bool.eq_not_of_ne he,sg_neg,mul_neg,neg_mul] at hh
  linarith only [hh,h'.2]

end AlignmentForce

section LineBound

variable {M K L : Type} {x C : ℝ} {e : Bool} {m : M} {D : SDevice M K L}

def compressed (D : SDevice M K L) (j : K) :=
  pin (|biasY (D.next j) (reported D j)|-3)

def pivot (D : SDevice M K L) (m : M) (r : Bool) :=
  compressed D (alignedSlot D m r)

def intervalLoss (D : SDevice M K L) (m : M) (x : ℝ) :=
  lens (pivot D m false) (pivot D m true) (ripple x)

def squareServes (online s : Bool) (C : ℝ) (D : SDevice M K L) :=
  ∃ u : Word → M,
    (∀ w,gap (coord w) (signAt s w) (testRow D (u w))≤C) ∧
    (online=true → ∃ F : Process M,F.run=u)

theorem clamp_square {t : ℝ} (h : bounded t) (a : ℝ) :
    (t-pin a)^2≤(t-a)^2 := by
  rcases lt_or_ge a (-1) with ha|ha
  · rw [pin,max_eq_left ha.le,min_eq_right (by norm_num : (-1:ℝ)≤1)]
    exact set_right ha.le (by unfold center;linarith only [h.1,ha])
  rcases le_or_gt a 1 with hu|hu
  · rw [pin_keeps (show bounded a from ⟨ha,hu⟩)]
  rw [pin,max_eq_right ha,min_eq_left hu.le]
  exact set_left hu.le (by unfold center;linarith only [h.2,hu])

theorem slot_projection (hx : unitPt x) (e : Bool) (D : SDevice M K L) (m : M) (r : Bool) :
    (ripple x-pivot D m r)^2≤
      chargeZ x e (D.first m) (side (D.first m) r)
        (D.next (alignedSlot D m r)) (reported D (alignedSlot D m r)) := by
  let j:=alignedSlot D m r
  have hl := receipt_bound hx e (D.first m) (side (D.first m) r)
    (D.next j) (reported D j)
  unfold pivot compressed
  apply (clamp_square (ripple_range hx) _).trans
  unfold scaleAt at hl
  linarith only [hl,sq_nonneg (|level (reported D j)|-8)]

theorem projection (hx : unitPt x) (e : Bool) (D : SDevice M K L) (m : M) :
    intervalLoss D m x≤gap x e (testRow D m) := by
  have hl := slot_projection hx e D m false
  have hr := slot_projection hx e D m true
  rw [gap,fair_reindex _ (side (D.first m) false),←side_flip,Bool.not_false]
  simp only [testRow,intervalLoss,lens]
  unfold alignedSlot at hl hr
  linarith only [hl,hr]

theorem gap_continuous (e : Bool) (T : Test) : Continuous (fun x => gap x e T) := by
  unfold gap fair chargeZ fair squareFee replyGain scaleAt ripple
  fun_prop

theorem interval_continuous (D : SDevice M K L) (m : M) :
    Continuous (intervalLoss D m) := by
  unfold intervalLoss lens ripple
  fun_prop

end LineBound

section LineChart

structure Chart (M K : Type) where
  atSlot : M → Bool → K
  owner : K → Bool × Bool
  value : K → ℝ
  safe : ∀ j,bounded (value j)

variable {M K L : Type} {x C : ℝ} {s online e : Bool} {m : M}
    {D : SDevice M K L} {A : Chart M K}

def Chart.rate (A : Chart M K) (m : M) (r : Bool) := A.value (A.atSlot m r)

def Chart.fee (A : Chart M K) (m : M) (x : ℝ) :=
  lens (A.rate m false) (A.rate m true) (ripple x)

def Chart.stamped (A : Chart M K) (m : M) (e : Bool) :=
  ∀ r,A.owner (A.atSlot m r)=(e,r)

def planned (online s : Bool) (C : ℝ) (A : Chart M K) :=
  ∃ u : Word → M,
    (∀ w,A.stamped (u w) (signAt s w) ∧ A.fee (u w) (coord w)≤C) ∧
    (online=true → ∃ F : Process M,F.run=u)

open Classical in
def ownerOf (D : SDevice M K L) (j : K) :=
  if h : ∃ p : Bool × Bool,owns D j p.1 p.2 then Classical.choose h else (false,false)

def chartOf (D : SDevice M K L) : Chart M K :=
  ⟨alignedSlot D,ownerOf D,compressed D,fun _ => pin_safe _⟩

def makeDevice (A : Chart M K) : SDevice M K (K × Bool) where
  first _ := axis
  write := A.atSlot
  next j := aimAt (A.owner j).1 (A.owner j).2 (A.value j)
  save j y := (j,y)
  answer p := readAt (A.owner p.1).2 (A.value p.1) p.2

theorem owner_required {j : K} {r : Bool} (h : owns D j e r) :
    ownerOf D j=(e,r) := by
  classical
  have ha : ∃ p : Bool × Bool,owns D j p.1 p.2 := ⟨(e,r),h⟩
  rw [ownerOf,dite_eq_left ha]
  have he := unique_slot (Classical.choose_spec ha) h
  exact Prod.ext he.1 he.2

theorem chart_needed (h : squareServes online s C D) (hc : C<2) :
    planned online s C (chartOf D) := by
  obtain ⟨u,hu,hF⟩ := h
  exact ⟨u,fun w => ⟨fun r => owner_required (slot_forced (coord_in w) ((hu w).trans_lt hc) r),
    (projection (coord_in w) _ D _).trans (hu w)⟩,hF⟩

theorem chart_price (h : A.stamped m e) (x : ℝ) :
    gap x e (testRow (makeDevice A) m)=A.fee m x := by
  unfold Chart.stamped at h
  simp only [gap,fair,chargeZ,testRow,makeDevice,reported,h,Chart.fee,Chart.rate,lens]
  have hu (r : Bool) := line_cost x e r (A.value (A.atSlot m r))
  have hl := hu false
  have hr := hu true
  unfold chargeZ fair at hl hr
  linarith only [hl,hr]

theorem chart_attained (h : planned online s C A) :
    squareServes online s C (makeDevice A) := by
  obtain ⟨u,hu,hF⟩ := h
  exact ⟨u,fun w => (chart_price (hu w).1 _).trans_le (hu w).2,hF⟩

theorem chart_equiv (M K : Type) (hc : C<2) (s online : Bool) :
    (∃ D : SDevice M K (K × Bool), squareServes online s C D) ↔
    ∃ A : Chart M K,planned online s C A :=
  ⟨fun ⟨D,h⟩ => ⟨chartOf D,chart_needed h hc⟩,
    fun ⟨A,h⟩ => ⟨makeDevice A,chart_attained h⟩⟩

end LineChart

section ChartPanel

variable {M K : Type} {x y t C : ℝ} {s online e f : Bool} {m n : M}
    {A : Chart M K} {I : Panel M}

def priced (I : Panel M) (A : Chart M K) (C : ℝ) :=
  ∀ m e,I.active m e →
    unitPt (I.lo m e) ∧ unitPt (I.hi m e) ∧ I.lo m e≤I.hi m e ∧ A.stamped m e ∧
    A.fee m (I.lo m e)≤C ∧ A.fee m (I.hi m e)≤C

theorem fee_continuous (A : Chart M K) (m : M) : Continuous (A.fee m) := by
  unfold Chart.fee lens ripple
  fun_prop

theorem strict_lens (a b x y r : ℝ) :
    lens a b (mix x y r)=mix (lens a b x) (lens a b y) r-variance x y r := by
  unfold lens mix variance
  ring

theorem lens_interval {a b : ℝ} (hu : lens a b x≤C) (hv : lens a b y≤C)
    (ht : t∈Set.Icc x y) : lens a b t≤C := by
  obtain ⟨r,hr,rfl⟩ := blend_between ht
  rw [strict_lens]
  exact (sub_le_self _ (var_nonneg hr)).trans (mix_le hr hu hv)

theorem interval_fee (hp : priced I A C) (hh : holds I m e x) : A.fee m x≤C := by
  obtain ⟨_,_,_,_,hl,hu⟩ := hp _ _ hh.1
  refine lens_interval hl hu ?_
  unfold ripple
  constructor <;> linarith only [hh.2.1,hh.2.2]

theorem priced_unit (hp : priced I A C) (hh : holds I m e x) : unitPt x :=
  ⟨(hp _ _ hh.1).1.1.trans hh.2.1,hh.2.2.trans (hp _ _ hh.1).2.1.2⟩

theorem stamped_same {z u : Bool} (hp : priced I A C) (hm : I.active m e) (hn : I.active n f)
    (he : A.atSlot m z=A.atSlot n u) : e=f ∧ z=u := by
  have h := congrArg A.owner he
  rw [(hp _ _ hm).2.2.2.1 z,(hp _ _ hn).2.2.2.1 u,Prod.mk.injEq] at h
  exact h

theorem rows_exclusive [Fintype M] (hp : priced I A C) :
    (rows I false).card+(rows I true).card≤Fintype.card M := by
  apply apart_card
  rw [Finset.disjoint_left]
  intro j h h'
  exact Bool.false_ne_true
    (stamped_same hp (in_row.mp h) (in_row.mp h') (z:=true) (u:=true) rfl).1

theorem plan_envelope [Fintype M] (h : planned online s C A) :
    ∃ I,spans I s ∧ (online=true → stable I s) ∧ priced I A C := by
  obtain ⟨u,hu,hF⟩ := h
  refine ⟨envelope u s,trace_span _ _,?_,?_⟩
  · intro ho
    obtain ⟨F,rfl⟩ := hF ho
    exact trace_stable _ _
  intro m e ha
  obtain ⟨x,w,hw,he,hx⟩ := ha
  subst m e x
  have ht := trace_holds (show coord w∈traces u s (u w) (signAt s w) from
    ⟨w,rfl,rfl,rfl⟩)
  have he := endpoint_in ht.1 isClosed_Icc (trace_range _ _ _ _)
  refine ⟨he.1,he.2,ht.2.1.trans ht.2.2,(hu w).1,?_⟩
  apply endpoint_in ht.1 (isClosed_le (fee_continuous A (u w)) continuous_const)
  rintro x ⟨w',h₀,_,rfl⟩
  change A.fee (u w) (coord w')≤C
  rw [←h₀]
  exact (hu w').2

end ChartPanel

section LineRack

variable {M K : Type} [Fintype M] {x C : ℝ} {s e f z u : Bool}
    {A : Chart M K} {I : Panel M} {m : M} {j : K}

open Classical in
def entries (I : Panel M) (A : Chart M K) (e z : Bool) :=
  (rows I e).image (fun m => A.atSlot m z)

def ticketsUsed (I : Panel M) (A : Chart M K) (e : Bool) :=
  (entries I A e false).card+(entries I A e true).card

theorem entry_iff : j∈entries I A e z ↔ ∃ m,I.active m e ∧ A.atSlot m z=j := by
  classical
  simp only [entries,Finset.mem_image,in_row]

theorem entry_same (hp : priced I A C)
    (h : j∈entries I A e z) (h' : j∈entries I A f u) : e=f ∧ z=u := by
  obtain ⟨m,hm,rfl⟩ := entry_iff.mp h
  obtain ⟨n,hn,he⟩ := entry_iff.mp h'
  exact stamped_same hp hm hn he.symm

theorem entries_apart (hp : priced I A C) (hne : z≠u) (e f : Bool) :
    Disjoint (entries I A e z) (entries I A f u) :=
  Finset.disjoint_left.mpr fun _ h h' => hne (entry_same hp h h').2

theorem entries_over [Fintype K] (hp : priced I A C) (e : Bool) :
    ticketsUsed I A e≤Fintype.card K :=
  apart_card (entries_apart hp Bool.false_ne_true e e)

theorem entries_joint [Fintype K] (hp : priced I A C) :
    ticketsUsed I A false+ticketsUsed I A true≤Fintype.card K := by
  classical
  unfold ticketsUsed
  rw [←Finset.card_union_of_disjoint (entries_apart hp Bool.false_ne_true false false),
    ←Finset.card_union_of_disjoint (entries_apart hp Bool.false_ne_true true true)]
  have hh (z u : Bool) : Disjoint (entries I A false z) (entries I A true u) :=
    Finset.disjoint_left.mpr fun _ h h' => Bool.false_ne_true (entry_same hp h h').1
  exact apart_card (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hh _ _,hh _ _⟩,
      Finset.disjoint_union_right.mpr ⟨hh _ _,hh _ _⟩⟩)

theorem entries_live (A : Chart M K) (h : spans I s) (he : enabled s e) (z : Bool) :
    (entries I A e z).Nonempty := by
  obtain ⟨m,hm⟩ := rows_live h he
  exact ⟨_,entry_iff.mpr ⟨m,in_row.mp hm,rfl⟩⟩

def lineRack (A : Chart M K) (h : spans I s) (he : enabled s e) (z : Bool) : Rack where
  pts := (entries I A e z).image A.value
  live := (entries_live A h he z).image _
  safe := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact A.safe _

theorem in_rack (A : Chart M K) (h : spans I s) (he : enabled s e) (z : Bool)
    (hm : I.active m e) : A.rate m z∈(lineRack A h he z).pts :=
  Finset.mem_image.mpr ⟨A.atSlot m z,entry_iff.mpr ⟨m,hm,rfl⟩,rfl⟩

theorem total_slots (A : Chart M K) (h : spans I s) (he : enabled s e) :
    slots true (lineRack A h he false) (lineRack A h he true)+1≤ticketsUsed I A e := by
  have he' (z : Bool) : (lineRack A h he z).size≤(entries I A e z).card :=
    Finset.card_image_le
  have hp := size_pos (lineRack A h he false)
  simp only [ticketsUsed,slots,ite_true]
  have h₀ := he' false
  have h₁ := he' true
  omega

theorem swept (h : spans I s) (hp : priced I A C) (he : enabled s e) :
    sweeps (lineRack A h he false) (lineRack A h he true) C := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := ripple_onto ht
  obtain ⟨m,hm⟩ := h _ he _ hx
  exact ⟨_,in_rack A h he false hm.1,_,in_rack A h he true hm.1,interval_fee hp hm⟩

end LineRack

end Feedback

#print axioms Feedback.side_product
#print axioms Feedback.side_flip
#print axioms Feedback.charge_nonneg
#print axioms Feedback.force_credit
#print axioms Feedback.slot_forced
#print axioms Feedback.unique_slot
#print axioms Feedback.clamp_square
#print axioms Feedback.slot_projection
#print axioms Feedback.projection
#print axioms Feedback.gap_continuous
#print axioms Feedback.interval_continuous
#print axioms Feedback.owner_required
#print axioms Feedback.chart_needed
#print axioms Feedback.chart_price
#print axioms Feedback.chart_attained
#print axioms Feedback.chart_equiv
#print axioms Feedback.fee_continuous
#print axioms Feedback.strict_lens
#print axioms Feedback.lens_interval
#print axioms Feedback.interval_fee
#print axioms Feedback.priced_unit
#print axioms Feedback.stamped_same
#print axioms Feedback.rows_exclusive
#print axioms Feedback.plan_envelope
#print axioms Feedback.entry_iff
#print axioms Feedback.entry_same
#print axioms Feedback.entries_apart
#print axioms Feedback.entries_over
#print axioms Feedback.entries_joint
#print axioms Feedback.entries_live
#print axioms Feedback.in_rack
#print axioms Feedback.total_slots
#print axioms Feedback.swept
