import TwoSignalNets
import TwoSixTable

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section OneTag

variable {g : Action} {r : ℕ} {s online : Bool}

def muteTable : SDevice Unit Unit Unit where
  first _ := axis
  write _ _ := ()
  next _ := axis
  save _ _ := ()
  answer _ := (0,0)

def spare := roundProbes muteTable 0

theorem spare_finite : finiteTables spare 0 := by
  apply round_probes_finite
  intro l
  exact ⟨0,0,by simp [muteTable]⟩

theorem mute_cost (W : Frame) : frameGap W (testRow spare ())=‖W.g‖^2+‖W.d‖^2 := by
  let T := testRow spare ()
  have h (z : Bool) := expected_charge W T z
  have hc (z : Bool) : (fair fun y => expectationFee W T.a z (T.b z) y (T.output z y))=
      ‖W.g‖^2+‖W.d‖^2 := by
    have he (y : Bool) : T.output z y=(0,0) := rfl
    simp only [he,expectationFee,fair]
    ring
  have hl := h false
  have hu := h true
  rw [hc] at hl hu
  change fair (branchCost W T)=_
  simp only [fair,sg,Bool.false_eq_true,ite_false,ite_true] at hl hu ⊢
  linarith only [hl,hu]

theorem spare_feasible (r : ℕ) (s online : Bool) (g : Action) :
    achieves online (observed r s g) 98 spare := by
  let t : Writer (Pulse r) Unit := ⟨(),fun _ _ => ()⟩
  refine ⟨t.atWord,fun _ => ⟨_,rfl⟩,fun w => ?_⟩
  rw [show t.atWord w=() from rfl,mute_cost,observed,signalState]
  let x := delayAt s w
  rw [(signal_spectrum _ _ _ _ _).1,(signal_spectrum _ _ _ _ _).2.1]
  change horizontalAt x.u^2+(64+(g.val*(2+x.w.val))^2)≤98
  unfold horizontalAt
  rw [←signal_abs g x.w true,sq_abs]
  nlinarith only [action_range x.u,abs_le.mp (signal_bound g x.w true)]

end OneTag

section Afford

structure Coins where
  start : ℕ
  hand : ℕ
  stop : ℕ
  ok : 1≤start ∧ 1≤hand ∧ 1≤stop

def affords (B : Coins) (M K L : Type) [Fintype M] [Fintype K] [Fintype L] :=
  Fintype.card M≤B.start ∧ Fintype.card K≤B.hand ∧ Fintype.card L≤B.stop

def budgetTest (r : ℕ) (s online : Bool) (g : Action) (B : Coins) (k : ℕ) :=
  affords B (StartNames r s online k (signalDepth g k))
    (StepNames s k (signalDepth g k)) (LastCells k)

theorem budget_formula (r : ℕ) (s online : Bool) (g : Action) (B : Coins) (k : ℕ) :
    budgetTest r s online g B k ↔
      let n := signalDepth g k
      (if live s n then 2 else 1)*2^(depthSum r online k+k+n)≤B.start ∧
      (if live s n then 2 else 1)*2^(k+n+1)≤B.hand ∧ 2^(k+2)≤B.stop := by
  simp only [budgetTest,affords,start_size,step_size,last_size]

theorem fails_at_stop (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :
    ¬budgetTest r s online g B B.stop := by
  intro h
  have he := ((budget_formula _ _ _ _ _ _).mp h).2.2
  have hh (n : ℕ) : n+1≤2^(n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+2=(n+2)+1 by omega,pow_succ]
      omega
  exact (show ¬B.stop+1≤B.stop by omega) ((hh _).trans he)

theorem sometime_fails (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :
    ∃ k, ¬budgetTest r s online g B k :=
  ⟨_,fails_at_stop _ _ _ _ _⟩

open Classical in
def firstFail (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :=
  Nat.find (sometime_fails r s online g B)

open Classical in
theorem stops_bounded (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :
    firstFail r s online g B≤B.stop :=
  Nat.find_min' _ (fails_at_stop _ _ _ _ _)

open Classical in
theorem stops_short (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :
    ¬budgetTest r s online g B (firstFail r s online g B) :=
  Nat.find_spec (sometime_fails r s online g B)

open Classical in
theorem passes_before {r : ℕ} {s online : Bool} {g : Action} {B : Coins} {k : ℕ}
    (h : k<firstFail r s online g B) : budgetTest r s online g B k := by
  by_contra ha
  exact Nat.find_min (sometime_fails r s online g B) h ha

end Afford

section AtBudget

variable {r : ℕ} {s online : Bool} {g : Action} {B : Coins} {M K L : Type}
    {C : ℝ} {D : SDevice M K L}

theorem monotone_fee {C' : ℝ} (h : achieves online (observed r s g) C D) (hh : C≤C') :
    achieves online (observed r s g) C' D := by
  obtain ⟨f,hf,hg⟩ := h
  exact ⟨f,hf,fun w => (hg w).trans hh⟩

def budgetFloor (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :=
  wheelFloor (firstFail r s online g B)

theorem budget_obstruction [Fintype M] [Fintype K] [Fintype L]
    (hb : affords B M K L) (h : achieves online (observed r s g) C D) :
    budgetFloor r s online g B<C := by
  by_contra! ha
  obtain ⟨hm,hk,hl⟩ := visibility_necessary rfl (monotone_fee h
    (show C≤wheelFloor (firstFail r s online g B) from ha))
  exact stops_short _ _ _ _ _ ⟨hm.trans hb.1,hk.trans hb.2.1,hl.trans hb.2.2⟩

theorem fee_ratio (k : ℕ) : 40*pix k^2≤2^20*wheelFloor (k+1) := by
  unfold wheelFloor
  rw [show pix (k+1)=pix k/2 by unfold pix;rw [pow_succ];ring]
  linarith only [sq_nonneg (pix k)]

theorem budget_solution (r : ℕ) (s online : Bool) (g : Action) (B : Coins) :
    ∃ (M K L : Type) (_ : Fintype M) (_ : Fintype K) (_ : Fintype L)
      (D : SDevice M K L) (k : ℕ),
      affords B M K L ∧ finiteTables D k ∧
      achieves online (observed r s g) (2^20*budgetFloor r s online g B) D := by
  unfold budgetFloor
  cases h : firstFail r s online g B with
  | zero =>
    refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,spare,0,?_,
      spare_finite,monotone_fee (spare_feasible r s online g) ?_⟩
    · simpa [affords] using B.ok
    norm_num [wheelFloor,pix]
  | succ k =>
    have hh := passes_before (show k<firstFail r s online g B by omega)
    let n := signalDepth g k
    exact ⟨StartNames r s online k n,StepNames s k n,LastCells k,
      inferInstance,inferInstance,inferInstance,rationalSense g r s online k n,k+8,hh,
      rational_sense_finite _ _ _ _ _ _,monotone_fee
        (signal_sufficient _ _ _ _ _ _ (depth_close _ _)) (fee_ratio k)⟩

end AtBudget

section PeakPrice

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
  {s online e r : Bool} {m m' : M} {n i : ℕ} {x C : ℝ}


def waste (b : Direction) (f : Bool → Report) :=
  (biasX b f-4)^2+surplus f

def discarded (D : SDevice M K L) (m : M) (r : Bool) :=
  let j := alignedSlot D m r
  waste (D.next j) (reported D j)

theorem wasted_positive (D : SDevice M K L) (m : M) (r : Bool) :
    0≤discarded D m r :=
  add_nonneg (sq_nonneg _) (surplus_nonneg _)

theorem full_projection (hx : unitPt x) (e : Bool) (D : SDevice M K L) (m : M) (r : Bool) :
    (ripple x-pivot D m r)^2+discarded D m r ≤ branchRate D m x e r := by
  let j := alignedSlot D m r
  let b := D.next j
  let f := reported D j
  let z := side (D.first m) r
  have hs : 0≤scaleAt x := by linarith only [(scale_range hx).1]
  have hh : (|biasY b f|-scaleAt x)^2+waste b f≤chargeZ x e (D.first m) z b f := by
    rw [receipt_cost,waste]
    linarith only [term_base (level f) (by norm_num : (0:ℝ)≤8) (level_bound (D.first m) z),
      term_base (biasY b f) hs (side_bound (D.first m) e z),sq_nonneg (|level f|-8)]
  unfold pivot compressed
  apply (add_le_add_left (clamp_square (ripple_range hx) _) _).trans
  change (ripple x-(|biasY b f|-3))^2+waste b f≤chargeZ x e (D.first m) z b f
  unfold scaleAt at hh
  linarith only [hh]

theorem peak_perfect (hx : unitPt x) (hg : gap x e (testRow D m)≤ intervalLoss D m x)
    (r : Bool) : discarded D m r=0 := by
  rw [both_rates,fair,intervalLoss,lens] at hg
  have h₁ := full_projection hx e D m false
  have h₂ := full_projection hx e D m true
  cases r <;> linarith only [h₁,h₂,hg,wasted_positive D m false,wasted_positive D m true]

def savedPivot (D : SDevice M K L) (l : L) :=
  pin (√(loud D l^2-16)-3)

theorem peak_pivot {y : Bool} (hh : discarded D m r=0) :
    savedPivot D (readCode D m (r,y))=pivot D m r := by
  let j := alignedSlot D m r
  let b := D.next j
  let f := reported D j
  change waste b f=0 at hh
  unfold waste surplus at hh
  have ha : biasX b f=4 := by
    nlinarith only [hh,sq_nonneg (biasX b f-4),
      sq_nonneg (((f true).1-(f false).1)/2),sq_nonneg (((f true).2+(f false).2)/2)]
  have hd : ((f true).2+(f false).2)/2=0 := by
    nlinarith only [hh,sq_nonneg (biasX b f-4),
      sq_nonneg (((f true).1-(f false).1)/2),sq_nonneg (((f true).2+(f false).2)/2)]
  have he := vector_norm b f
  rw [ha] at he
  change pin (√(|(f (chooseY f y)).2|^2-16)-3)=pin (|biasY b f|-3)
  rw [chosen_value,hd,zero_add,sq_abs,mul_pow,sg_sq,one_mul,sq_abs,
    show amplitude f^2-16=biasY b f^2 by linarith only [he],Real.sqrt_sq_eq_abs]

end PeakPrice

section PeakEdges

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
  {s online e r : Bool} {m m' : M} {n i : ℕ} {x C : ℝ}


theorem seam_reached (hi : i<n) : 0<seam n i ∧ seam n i≤1 := by
  by_cases h : i+1=n
  · rw [seam,end_top true (by omega) h]
    norm_num
  have hh := seam_open (show i+1<n by omega)
  exact ⟨hh.1,hh.2.le⟩

theorem peak_charge [Fintype M] {A : Chart M K}
    (hs : spans I s) (hp : priced I A (floorCost true n)) (he : enabled s e)
    (hk : ticketsUsed I A e≤n+1) (hi : i<n)
    (hm : I.active m e) (hv : I.active m' e) :
    floorCost true n≤lens (A.rate m false) (A.rate m' true) (ripple (seam n i)) := by
  have hn : 0<n := by omega
  have hx := Nat.le_of_succ_le_succ ((total_slots A hs he).trans hk)
  have ha := in_rack A hs he false hm
  have hb := in_rack A hs he true hv
  have hw := swept hs hp he
  rw [seam,ripple,show 2*((top true n i+1)/2)-1=top true n i by ring]
  by_cases hi' : i+1=n
  · rw [end_top true hn hi']
    have hh := cover_support hn hw (fun hf => (Bool.false_ne_true hf.symm).elim)
      hx ha hb (t:=1) le_rfl le_rfl
    linarith only [hh]
  obtain ⟨t,_,⟨ht,hq⟩⟩ := sweep_pressure (near_exact hn) (Or.inr rfl) hw hx (j:=i) (by omega)
  have ht' : t=top true n i := by linarith only [abs_le.mp ht]
  rw [←ht']
  simpa using hq _ ha _ hb

end PeakEdges

section PeakRows

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
  {s online e r : Bool} {m m' : M} {n i : ℕ} {x C : ℝ}


structure PeakRow (D : SDevice M K L) (m : M) (x C : ℝ) : Prop where
  hit : intervalLoss D m x≤C
  pre : ∃ u,u<x ∧ intervalLoss D m u≤C
  key : properly D m
  exactRead : ∀ r y,savedPivot D (readCode D m (r,y))=pivot D m r

theorem peak_row [Fintype M]
    (hs : spans I s) (hp : rawPriced I D (floorCost true n)) (he : enabled s e)
    (hk : ticketsUsed I (chartOf D) e≤n+1) (hi : i<n) :
    ∃ m,I.active m e ∧ PeakRow D m (seam n i) (floorCost true n) := by
  have hn : 0<n := by omega
  have hx := seam_reached hi
  obtain ⟨m,hm,hu,hv⟩ := left_room hs he hx.1 hx.2
  have hx' : unitPt (seam n i) := ⟨hx.1.le,hx.2⟩
  have hh := raw_cost hp (show holds I m e (seam n i) from ⟨hm,hu.le,hv⟩)
  have hc := cap_floor true hn
  have ht := peak_charge hs (raw_chart hp (by linarith only [hc])) he hk hi hm hm
  change floorCost true n≤ intervalLoss D m (seam n i) at ht
  obtain ⟨hl,_,_,hd,_⟩ := hp m e hm
  refine ⟨m,hm,?_⟩
  constructor
  · exact (projection hx' e D m).trans hh
  · exact ⟨I.lo m e,hu,(projection hl e D m).trans hd⟩
  · exact correctly_keyed hx' (hh.trans hc)
  intro r y
  exact peak_pivot (y:=y) (peak_perfect hx' (hh.trans ht) r)

theorem nearer_pivot (hx : x<C) {a b : ℝ} (h : (ripple x-a)^2≤(ripple x-b)^2)
    (h' : (ripple C-b)^2≤(ripple C-a)^2) : a≤b := by
  by_contra! hab
  have h₀ := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hab)
  unfold ripple at h h'
  linarith only [h,h',h₀]

end PeakRows

section PeakPath

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
  {s online e r : Bool} {m m' : M} {n i : ℕ} {x C : ℝ}


structure PeakPath (D : SDevice M K L) (f : Fin n → M) : Prop where
  hit : ∀ j,PeakRow D (f j) (seam n j.val) (floorCost true n)
  cross : ∀ i j k,floorCost true n≤
    lens (pivot D (f j) false) (pivot D (f k) true) (ripple (seam n (i:Fin n).val))

theorem peak_path [Fintype M]
    (hs : spans I s) (hp : rawPriced I D (floorCost true n)) (he : enabled s e)
    (hk : ticketsUsed I (chartOf D) e≤n+1) (hn : 0<n) :
    ∃ f : Fin n → M,PeakPath D f := by
  choose f hf hg using (fun i : Fin n => peak_row hs hp he hk i.isLt)
  have h := cap_floor true hn
  refine ⟨f,hg,?_⟩
  intro i j k
  have hh := peak_charge hs (raw_chart hp (by linarith only [h])) he hk i.isLt (hf j) (hf k)
  simpa only [Chart.rate,chartOf,pivot] using hh

variable {f : Fin n → M} {i j : Fin n}

theorem paths_increase (hp : PeakPath D f) (h : i<j) (r : Bool) :
    pivot D (f i) r≤pivot D (f j) r := by
  have ha := (hp.hit i).hit
  have hb := (hp.hit j).hit
  have hc := hp.cross i j i
  have hd := hp.cross i i j
  have he := hp.cross j j i
  have hf := hp.cross j i j
  unfold intervalLoss lens at ha hb
  unfold lens at hc hd he hf
  apply nearer_pivot (seam_strict h j.isLt)
  · cases r <;> linarith only [ha,hc,hd]
  cases r <;> linarith only [hb,he,hf]

theorem paths_progress (hp : PeakPath D f) (h : i<j) :
    ∃ r,pivot D (f i) r<pivot D (f j) r := by
  by_contra! hh
  have he (r : Bool) := le_antisymm (paths_increase hp h r) (hh r)
  have hb := (hp.hit j).hit
  obtain ⟨u,hu,hl⟩ := (hp.hit i).pre
  unfold intervalLoss at hb hl
  rw [←he,←he] at hb
  have ht := seam_strict h j.isLt
  have hs := lens_slack hu ht hl hb
  have hc := hp.cross i i i
  exact (not_lt_of_ge hs) (by linarith only [hc,mul_pos (sub_pos.mpr hu) (sub_pos.mpr ht)])

end PeakPath

section PeakVisit

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
  {s online e r : Bool} {m m' : M} {n : ℕ} {x C : ℝ}


variable {f : Fin n → M}

theorem visits (hp : PeakPath D f) :
    ∃ v : Fin n → Bool,∀ j,(j.val=0 → v j=true) ∧
      ∀ i,i<j → pivot D (f i) (v j)<pivot D (f j) (v j) := by
  have each (j : Fin n) : ∃ r,(j.val=0 → r=true) ∧
      ∀ i,i<j → pivot D (f i) r<pivot D (f j) r := by
    by_cases hj : j.val=0
    · exact ⟨true,fun _ => rfl,fun i hi => by omega⟩
    let k : Fin n := ⟨j.val-1,by omega⟩
    have hk : k<j := by change j.val-1<j.val;omega
    obtain ⟨r,hr⟩ := paths_progress hp hk
    refine ⟨r,fun h => (hj h).elim,fun i hi => ?_⟩
    have hv : i≤k := by change i.val≤j.val-1;omega
    rcases lt_or_eq_of_le hv with ht|rfl
    · exact (paths_increase hp ht r).trans_lt hr
    exact hr
  choose v hv using each
  exact ⟨v,hv⟩

def tagVisit (hn : 0<n) (v : Fin n → Bool) : Option (Fin n) → Fin n × Bool
  | none => (⟨0,hn⟩,false)
  | some i => (i,v i)

def visitValue (D : SDevice M K L) (f : Fin n → M) (p : Fin n × Bool) :=
  (p.2,pivot D (f p.1) p.2)

theorem visits_separated (hp : PeakPath D f) (hn : 0<n) :
    ∃ w : Option (Fin n) → Fin n × Bool,Function.Injective (fun j => visitValue D f (w j)) := by
  obtain ⟨v,hv⟩ := visits hp
  have distinct {i j : Fin n} {r : Bool} (h : i<j) :
      visitValue D f (i,r)≠visitValue D f (j,v j) := by
    simp only [visitValue,ne_eq,Prod.mk.injEq]
    rintro ⟨he,hq⟩
    rw [he] at hq
    exact ((hv j).2 _ h).ne hq
  have zero (j : Fin n) : visitValue D f (⟨0,hn⟩,false)≠visitValue D f (j,v j) := by
    by_cases hj : j.val=0
    · simp [visitValue,(hv j).1 hj]
    exact distinct (by change 0<j.val;omega)
  refine ⟨tagVisit hn v,?_⟩
  rintro (_|i) (_|j) h
  · rfl
  · exact (zero j h).elim
  · exact (zero i h.symm).elim
  rcases lt_trichotomy i j with hi|rfl|hi
  · exact (distinct hi h).elim
  · rfl
  exact (distinct hi h.symm).elim

end PeakVisit

section PeakCard

variable {M K L : Type} {D : SDevice M K L} {I : Panel M}
  {s online e r : Bool} {m m' : M} {n i : ℕ} {x C : ℝ}


variable {f : Fin n → M}

def saveVisit (D : SDevice M K L) (f : Fin n → M) (j : Fin n × Bool) (y : Bool) :=
  readCode D (f j.1) (j.2,y)

theorem save_visit_eq (hp : PeakPath D f) {i j : Fin n × Bool} {y y' : Bool}
    (h : saveVisit D f i y=saveVisit D f j y') :
    visitValue D f i=visitValue D f j ∧ y=y' := by
  have h₁ : (i.2,y)=(j.2,y') := by
    rw [←(hp.hit i.1).key (i.2,y),←(hp.hit j.1).key (j.2,y')]
    exact congrArg (archiveKey D) h
  have h₂ : pivot D (f i.1) i.2=pivot D (f j.1) j.2 := by
    rw [←(hp.hit i.1).exactRead i.2 y,←(hp.hit j.1).exactRead j.2 y']
    exact congrArg (savedPivot D) h
  exact ⟨Prod.ext (Prod.mk.inj h₁).1 h₂,(Prod.mk.inj h₁).2⟩

theorem peak_archives [Fintype L] (hp : PeakPath D f) (hn : 0<n) :
    2*(n+1)≤Fintype.card L := by
  obtain ⟨w,hw⟩ := visits_separated hp hn
  let idx (p : Bool × Option (Fin n)) := saveVisit D f (w p.2) p.1
  have hi : Function.Injective idx := by
    rintro ⟨y,i⟩ ⟨y',j⟩ he
    obtain ⟨ht,hy⟩ := save_visit_eq hp (i:=w i) (j:=w j) (y:=y) (y':=y') he
    exact Prod.ext hy (hw ht)
  simpa using Fintype.card_le_of_injective idx hi

theorem saturated_last [Fintype M] [Fintype K] [Fintype L] (hn : 0<n)
    (h : squareServes online s (floorCost true n) D)
    (hk : Fintype.card K<copies s (n+2)) : 2*(n+1)≤Fintype.card L := by
  obtain ⟨I,hs,_,hp⟩ := raw_envelope h
  have hc := cap_floor true hn
  obtain ⟨e,he,hk'⟩ := bottleneck_side (raw_chart hp (by linarith only [hc])) hk
  obtain ⟨f,hf⟩ := peak_path hs hp he hk' hn
  exact peak_archives hf hn

end PeakCard

section FullBoundary

variable {online s : Bool} {n m k l : ℕ}

theorem complete_plateau (hn : 0<n) (hk : k≤copies s (n+1)) :
    affordable online s m k l (floorCost true n) ↔
      copies s (needed online n)≤m ∧ k=copies s (n+1) ∧ 2*(n+1)≤l := by
  constructor
  · rintro ⟨M,K,L,_,_,_,D,hm,hk',hl,h⟩
    obtain ⟨hu,hv⟩ := saturation_lower hn h (hk'.trans hk)
    have hz : copies s (n+1)<copies s (n+2) := by cases s <;> simp [copies]
    exact ⟨hu.trans hm,le_antisymm hk (hv.symm.le.trans hk'),
      (saturated_last hn h ((hk'.trans hk).trans_lt hz)).trans hl⟩
  rintro ⟨hm,rfl,hl⟩
  exact lift_cost (saturation_upper online s hn) hm le_rfl hl le_rfl

theorem tight_ternary (hn : 0<n) (hk : k≤copies s (n+1)) :
    affordable false s m k l (floorCost true n) ↔
      copies s n≤m ∧ k=copies s (n+1) ∧ 2*(n+1)≤l := by
  simpa only [terminal_needed hn] using
    (complete_plateau (online:=false) (m:=m) (l:=l) hn hk)

end FullBoundary

end Feedback

#print axioms Feedback.spare_finite
#print axioms Feedback.mute_cost
#print axioms Feedback.spare_feasible
#print axioms Feedback.budget_formula
#print axioms Feedback.fails_at_stop
#print axioms Feedback.sometime_fails
#print axioms Feedback.stops_bounded
#print axioms Feedback.stops_short
#print axioms Feedback.passes_before
#print axioms Feedback.monotone_fee
#print axioms Feedback.budget_obstruction
#print axioms Feedback.fee_ratio
#print axioms Feedback.budget_solution
#print axioms Feedback.wasted_positive
#print axioms Feedback.full_projection
#print axioms Feedback.peak_perfect
#print axioms Feedback.peak_pivot
#print axioms Feedback.seam_reached
#print axioms Feedback.peak_charge
#print axioms Feedback.peak_row
#print axioms Feedback.nearer_pivot
#print axioms Feedback.peak_path
#print axioms Feedback.paths_increase
#print axioms Feedback.paths_progress
#print axioms Feedback.visits
#print axioms Feedback.visits_separated
#print axioms Feedback.save_visit_eq
#print axioms Feedback.peak_archives
#print axioms Feedback.saturated_last
#print axioms Feedback.complete_plateau
#print axioms Feedback.tight_ternary
