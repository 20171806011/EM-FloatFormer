import TwoDistortion

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section LinearAxis

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

def linearAxis (W : Action → Fog J H) (f : ℝ → ℝ) :=
  StrictMonoOn f (Set.Icc 0 1) ∧ ContinuousOn f (Set.Icc 0 1) ∧
  ∃ (v : Plane J) (t : Facing J),∀ x,fogMean (W x)=v+f x.val • t.v

theorem line_segments (h : linearAxis W f) : axisSegments W := by
  obtain ⟨hs,hc,v,t,he⟩ := h
  constructor
  · simp only [he]
    have hd : Continuous (fun x : Action => f x.val) :=
      hc.comp_continuous continuous_subtype_val (fun x => x.property)
    exact continuous_const.add (hd.smul continuous_const)
  intro x y z hx hy
  obtain ⟨r,hr,hz⟩ := blend_between
    (show f z.val∈Set.Icc (f x.val) (f y.val) from
      ⟨hs.monotoneOn x.property z.property hx,hs.monotoneOn z.property y.property hy⟩)
  refine ⟨r,hr,?_⟩
  rw [he,he,he,←hz,mix,chordBlend,smul_add,smul_add,smul_smul,smul_smul,add_smul]
  module

theorem line_distance (h : linearAxis W f) (x y : Action) :
    ‖fogMean (W x)-fogMean (W y)‖=|f x.val-f y.val| := by
  obtain ⟨v,t,he⟩ := h.2.2
  rw [he,he,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,t.norm,mul_one]

def halfWidthBill (D : ℝ) := 9*(D/2)^2

theorem paired_separation (F G : Fog J H) (T : VectorTest J)
    (hp : 0≤D) (ha : fogCost F T≤halfWidthBill D) (hb : fogCost G T≤halfWidthBill D) :
    ‖fogMean F-fogMean G‖≤D := by
  have hh (A : Fog J H) (hu : fogCost A T≤halfWidthBill D) :
      ‖fogMean A-rowBall T‖≤D/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    unfold halfWidthBill at hu
    linarith only [hu,fog_row A T]
  have hc := norm_sub_le_norm_sub_add_norm_sub (fogMean F) (rowBall T) (fogMean G)
  rw [norm_sub_rev (rowBall T) (fogMean G)] at hc
  linarith only [hc,hh F ha,hh G hb]

def rowsTogether (T : M → VectorTest J) :
    VectorTables J M (M × Bool) ((M × Bool) × Bool) where
  first m := (T m).first
  hand := Prod.mk
  second j := (T j.1).second j.2
  save := Prod.mk
  decode l := (T l.1.1).out l.1.2 l.2

theorem together_exact (T : M → VectorTest J) (m : M) :
    vectorRow (rowsTogether T) m=T m := rfl

end LinearAxis

section MetricWidth

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

theorem line_required [Fintype M] (h : linearAxis W f)
    (hb : Function.Surjective b) (hp : 0≤D)
    (ht : fogFits online (W ∘ axisAt b) M K L (halfWidthBill D)) :
    ∃ G : Finset ℝ,∃ hg : CutsIn G,routeDomain online G (Fintype.card M) ∧ metricMesh f hg D := by
  obtain ⟨G,hg,hd,T,hu⟩ := (ordered_memory (line_segments h) hb).mp ht
  refine ⟨G,hg,hd,fun j => ?_⟩
  have he := paired_separation (W (rankWall hg j true)) (W (rankWall hg j false))
    (vectorRow T j) hp (hu (j,true)) (hu (j,false))
  rw [line_distance h] at he
  exact (le_abs_self _).trans he

theorem line_center (x y : Plane J) (h : ‖x-y‖≤D) :
    9*‖x-(2:ℝ)⁻¹ • (x+y)‖^2≤halfWidthBill D := by
  rw [show x-(2:ℝ)⁻¹ • (x+y)=(2:ℝ)⁻¹ • (x-y) by module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(2:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤9)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _

theorem line_twin (F G : Fog J H) (h : ‖fogMean G-fogMean F‖≤D) :
    ∃ T : VectorTest J,fogCost F T≤halfWidthBill D ∧ fogCost G T≤halfWidthBill D := by
  refine ⟨vectorCenterTest ((2:ℝ)⁻¹ • (fogMean F+fogMean G)),?_⟩
  rw [fog_center,fog_center]
  constructor
  · exact line_center _ _ (by rwa [norm_sub_rev])
  rw [add_comm (fogMean F)]
  exact line_center _ _ h

theorem line_walls (hw : linearAxis W f) {hg : CutsIn G} (hc : metricMesh f hg D) :
    wallFits W hg (Cell G × Bool) ((Cell G × Bool) × Bool) (halfWidthBill D) := by
  have hh (j : Cell G) :
      ‖fogMean (W (rankWall hg j true))-fogMean (W (rankWall hg j false))‖≤D := by
    rw [line_distance hw]
    change |f (boundary hg j)-f j.val|≤D
    rw [abs_of_nonneg (sub_nonneg.mpr (hw.1.monotoneOn (listed_unit hg (listed_left j))
      (boundary_in hg j) (boundary_mem hg j).2.le))]
    exact hc j
  choose T ht using fun j => line_twin _ _ (hh j)
  refine ⟨rowsTogether T,?_⟩
  rintro ⟨j,a⟩
  rw [together_exact]
  cases a
  · exact (ht j).1
  exact (ht j).2

end MetricWidth

section LineOpt

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

variable [Fintype M] [Fintype K] [Fintype L]

theorem line_sufficient (hw : linearAxis W f) {hg : CutsIn G}
    (hd : routeDomain online G (Fintype.card M)) (hc : metricMesh f hg D)
    (hk : 2*Fintype.card M≤Fintype.card K)
    (hl : 4*Fintype.card M≤Fintype.card L) (b : I → Bool) :
    fogFits online (W ∘ axisAt b) M K L (halfWidthBill D) := by
  let _ : Nonempty (Cell G) := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  have hh : Fintype.card (Cell G)≤Fintype.card M := (cell_count hg).trans_le hd.1
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hh
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Cell G × Bool)≤Fintype.card K by
      rw [Fintype.card_prod,Fintype.card_bool];omega)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Cell G × Bool) × Bool)≤Fintype.card L by
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool];omega)
  have hv : routeDomain online G (Fintype.card (Cell G)) := ⟨(cell_count hg).ge,hd.2⟩
  exact fog_extend i j k (wall_sufficient (line_segments hw) hv (line_walls hw hc) b)

theorem exact_online_width (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : 2*Fintype.card M≤Fintype.card K) (hl : 4*Fintype.card M≤Fintype.card L)
    (hp : 0≤D) :
    fogFits true (W ∘ axisAt b) M K L (halfWidthBill D) ↔
      ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
        routeDomain true G (Fintype.card M) ∧ metricMesh f hg D := by
  constructor
  · intro ht
    obtain ⟨G,hg,hd,hc⟩ := line_required hw hb hp ht
    exact ⟨G,Finset.mem_powerset.mpr (wall_grid hg hd),hg,hd,hc⟩
  rintro ⟨G,_,hg,hd,hc⟩
  exact line_sufficient hw hd hc hk hl _

end LineOpt

section LineCodes

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

theorem point_axis (h : linearAxis W f) {z : List I → M} {value : M → ℝ}
    (hz : writes online z) (hh : ∀ w,|f (axisAt b w).val-value (z w)|≤D/2) :
    fogFits online (W ∘ axisAt b) M (M × Bool) ((M × Bool) × Bool) (halfWidthBill D) := by
  obtain ⟨v,t,ht⟩ := h.2.2
  let S (m : M) := vectorCenterTest (v+value m • t.v)
  refine ⟨z,rowsTogether S,hz,fun w => ?_⟩
  simp only [Function.comp_apply,together_exact,S,fog_center,ht,add_sub_add_left_eq_sub,
    ←sub_smul,norm_smul,Real.norm_eq_abs,t.norm,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hh w) _) (by norm_num)

theorem line_codes [Fintype M] [Fintype K] [Fintype L] [Nonempty M]
    (h : linearAxis W f) {z : List I → Fin (Fintype.card M)}
    {value : Fin (Fintype.card M) → ℝ}
    (hz : writes online z) (hh : ∀ w,|f (axisAt b w).val-value (z w)|≤D/2)
    (hk : 2*Fintype.card M≤Fintype.card K)
    (hl : 4*Fintype.card M≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (halfWidthBill D) := by
  let m := Fintype.card M
  have hm : 0<m := Fintype.card_pos
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m)≤Fintype.card M from (Fintype.card_fin m).le)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m × Bool)≤Fintype.card K by
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];unfold m;omega)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Fin m × Bool) × Bool)≤Fintype.card L by
      rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];unfold m;omega)
  exact fog_extend i j k (point_axis h hz hh)

theorem line_intervals {l z : ℝ} (hp : 0<D) (hz : l≤z) (hu : z<l+D*m) :
    ∃ i : Fin m,|z-(l+(i.val+1/2:ℝ)*D)|≤D/2 := by
  let v := (z-l)/D
  have hv : 0≤v := div_nonneg (sub_nonneg.mpr hz) hp.le
  have hh : v<m := (div_lt_iff₀ hp).mpr (by linarith only [hu])
  refine ⟨⟨⌊v⌋₊,(Nat.floor_lt hv).mpr hh⟩,abs_le.mpr ?_⟩
  have h₁ := (le_div_iff₀ hp).mp (show (⌊v⌋₊:ℝ)≤(z-l)/D from Nat.floor_le hv)
  have h₂ := (div_lt_iff₀ hp).mp (show (z-l)/D<(⌊v⌋₊:ℝ)+1 from Nat.lt_floor_add_one _)
  dsimp only
  constructor <;> linarith only [h₁,h₂]

end LineCodes

section LineValue

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

def spanSize (f : ℝ → ℝ) := f 1-f 0

def riskWidth (E : ℝ) := 2*√(E/9)

theorem width_pos_any (E : ℝ) : 0≤riskWidth E := by unfold riskWidth;positivity

theorem risk_width_cost (he : 0≤E) : halfWidthBill (riskWidth E)=E := by
  rw [halfWidthBill,riskWidth,mul_div_cancel_left₀ _ (by norm_num),sq_sqrt (by positivity)]
  ring

theorem width_mono {X Y : ℝ} (hx : 0≤X) (hxy : X≤Y) :
    halfWidthBill X≤halfWidthBill Y :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx (by norm_num))
    (div_le_div_of_nonneg_right hxy (by norm_num)) _) (by norm_num)

theorem span_size (h : linearAxis W f) : 0<spanSize f :=
  sub_pos.mpr (h.1 atZero atOne zero_lt_one)

variable [Fintype M] [Nonempty M]

theorem span_floor (h : linearAxis W f) (hb : Function.Surjective b)
    (ht : fogFits online (W ∘ axisAt b) M K L E) :
    halfWidthBill (spanSize f/Fintype.card M)≤E := by
  have hm : 0<(Fintype.card M:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=M))
  have hp := width_pos_any E
  have he := risk_width_cost (floor_sample (sampled_necessary ht 0))
  obtain ⟨G,hg,hd,hc⟩ := line_required h hb hp
    (M:=M) (K:=K) (L:=L) (online:=online) (by rwa [he])
  rw [←he]
  exact width_mono (div_nonneg (span_size h).le hm.le)
    ((div_le_iff₀ hm).mpr (mesh_lower hp hc hd.1))

variable [Fintype K] [Fintype L]

theorem span_terminal (h : linearAxis W f) (b : I → Bool)
    (hk : 2*Fintype.card M≤Fintype.card K)
    (hl : 4*Fintype.card M≤Fintype.card L) :
    fogFits false (W ∘ axisAt b) M K L (halfWidthBill (spanSize f/Fintype.card M)) := by
  have hm : 0<(Fintype.card M:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=M))
  have hp := div_pos (span_size h) hm
  have hh (w : List I) : f (axisAt b w).val<f 0+spanSize f/Fintype.card M*Fintype.card M := by
    rw [div_mul_cancel₀ _ hm.ne',show f 0+spanSize f=f 1 by unfold spanSize;ring]
    exact h.1 (axisAt b w).property atOne (axis_lt _ _)
  choose z hz using fun w => line_intervals hp
    (h.1.monotoneOn atZero (axisAt b w).property (axisAt b w).property.1) (hh w)
  exact line_codes h (z:=z)
    (value:=fun i => f 0+(i.val+1/2:ℝ)*(spanSize f/Fintype.card M))
    (fun he => (Bool.false_ne_true he).elim) hz hk hl

theorem span_terminal_iff (h : linearAxis W f) (hb : Function.Surjective b)
    (hk : 2*Fintype.card M≤Fintype.card K)
    (hl : 4*Fintype.card M≤Fintype.card L) :
    fogFits false (W ∘ axisAt b) M K L E ↔ halfWidthBill (spanSize f/Fintype.card M)≤E :=
  ⟨span_floor h hb,raise_risk (span_terminal h b hk hl)⟩

end LineValue

section LineBins

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

def axisBin (b : I → Bool) (hm : 0<m) : Writer I (Fin m) where
  start := ⟨0,hm⟩
  move i e := slotStep i (b e)

theorem bin_propagate (b : I → Bool) (hm : 0<m) (w : List I) :
    inBin (axisAt b w).val ((axisBin b hm).atWord w) := by
  induction w with
  | nil => simp [Writer.atWord,axisBin,axisAt,zeroCoordinate,inBin]
  | cons a w ih => exact slot_step ih (b a)

def slopeCap (f : ℝ → ℝ) (C : ℝ) :=
  0<C ∧ ∀ x y : Action,|f x.val-f y.val|≤C*|x.val-y.val|

theorem scale_bounded (h : smoothScale f p) : ∃ C,slopeCap f C := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (by norm_num : (0:ℝ)≤1)) h.1
  have hh (x y : Action) (hx : x.val≤y.val) :
      |f x.val-f y.val|≤p v*|x.val-y.val| := by
    have ht : f y.val-f x.val≤p v*y.val-p v*x.val :=
      slopes_compare (a:=0) (b:=1) (f:=f) (p:=p)
        (g:=fun x => p v*x) (u:=fun _ => p v)
        (fun z hz => ⟨(h.2 z hz).2,by simpa using (hasDerivAt_id' z).const_mul (p v),hm hz⟩)
        x.property.1 hx y.property.2
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((smooth_increasing h).monotoneOn
      x.property y.property hx)),abs_sub_comm x.val,abs_of_nonneg (sub_nonneg.mpr hx),mul_sub]
    exact ht
  refine ⟨p v,(h.2 v hv).1,fun x y => ?_⟩
  rcases le_total x.val y.val with ht|ht
  · exact hh _ _ ht
  rw [abs_sub_comm,abs_sub_comm x.val]
  exact hh _ _ ht

theorem stream_linear [Fintype M] [Fintype K] [Fintype L] [Nonempty M]
    (h : linearAxis W f) {C : ℝ} (hc : slopeCap f C) (b : I → Bool)
    (hk : 2*Fintype.card M≤Fintype.card K)
    (hl : 4*Fintype.card M≤Fintype.card L) :
    fogFits true (W ∘ axisAt b) M K L (halfWidthBill (C/Fintype.card M)) := by
  let P := axisBin b (Fintype.card_pos (α:=M))
  refine line_codes h (z:=P.atWord) (value:=fun j => f (binAim j).val)
    (fun _ => ⟨P,rfl⟩) (fun w => ?_) hk hl
  have hp : 0<(Fintype.card M:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=M))
  apply (hc.2 _ _).trans
  rw [abs_sub_comm,show C/(Fintype.card M:ℝ)/2=C*(1/(2*Fintype.card M)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc.1.le
  rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  exact bin_accuracy (bin_propagate _ _ _)

end LineBins

section DistortedFloor

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

theorem width_stream_floor [Fintype M] (h : linearAxis W f) (hb : Function.Surjective b)
    {a c R : ℝ} (hr : distorted f a c R)
    (ht : fogFits true (W ∘ axisAt b) M K L E) :
    spanSize f+R*(f c-f a)≤riskWidth E*(Fintype.card M+2*R) := by
  have hp := width_pos_any E
  have he := risk_width_cost (floor_sample (sampled_necessary ht 0))
  obtain ⟨G,hg,hd,hc⟩ := line_required h hb hp
    (M:=M) (K:=K) (L:=L) (online:=true) (by rwa [he])
  exact double_bill hp hc (hd.2 rfl) hr h.1.monotoneOn hd.1

theorem width_extra {v g R t D : ℝ} (hr : 0<R) (ht : 0<t)
    (hh : 4*(v+R*g/2)≤g*t)
    (he : v+R*g≤D*(t+2*R)) :
    (v+R*g/2)/t≤D := by
  apply (div_le_iff₀ ht).mpr
  apply le_of_mul_le_mul_right _ (show 0<t+2*R by positivity)
  linarith only [mul_le_mul_of_nonneg_right he ht.le,mul_le_mul_of_nonneg_left hh hr.le]

theorem strict_charge {v g : ℝ} (hv : 0<v) (hg : 0<g) :
    halfWidthBill v<halfWidthBill (v+g) := by
  unfold halfWidthBill
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by linarith only [hg]) (by positivity) (by decide)) (by norm_num)

theorem nonlinear_barrier (h : linearAxis W f) (hb : Function.Surjective b)
    {a c R : ℝ} (hr : distorted f a c R) :
    ∃ η : ℝ,0<η ∧ ∃ n : ℕ,∀ (M K L : Type) [Fintype M],n≤Fintype.card M →
      ∀ E,fogFits true (W ∘ axisAt b) M K L E →
        halfWidthBill ((spanSize f+η)/Fintype.card M)≤E := by
  have hu : 0<R := hr.2.2.2.2.1
  have hx : 0<f c-f a := sub_pos.mpr (h.1
    ⟨hr.1.le,by linarith only [hr.2.1,hr.2.2.2.1]⟩
    ⟨hr.1.le.trans hr.2.1.le,by linarith only [hr.2.2.2.1]⟩ hr.2.1)
  have hv := span_size h
  obtain ⟨n,hn⟩ := exists_nat_gt (4*(spanSize f+R*(f c-f a)/2)/(f c-f a))
  refine ⟨R*(f c-f a)/2,by positivity,n+1,?_⟩
  intro M K L hm ht E hs
  have ht' : (n:ℝ)<Fintype.card M := by exact_mod_cast ht
  have hp : 0<(Fintype.card M:ℝ) := (Nat.cast_nonneg _).trans_lt ht'
  have hh := (div_le_iff₀' hx).mp (hn.trans ht').le
  have he := width_extra hu hp hh (width_stream_floor h hb hr hs)
  exact (width_mono (by positivity) he).trans_eq
    (risk_width_cost (floor_sample (sampled_necessary hs 0)))

end DistortedFloor

section StraightLaw

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

theorem affine_direction (h : smoothScale f p)
    (hc : ∀ x,unitPt x → p x=p 0) {x : ℝ} (hx : unitPt x) :
    f x-f 0=p 0*x := by
  have hd (y : ℝ) (hy : unitPt y) : HasDerivAt f (p 0) y := (hc y hy) ▸ (h.2 y hy).2
  have he (y : ℝ) : HasDerivAt (fun v => p 0*v) (p 0) y :=
    by simpa using (hasDerivAt_id' y).const_mul (p 0)
  have hu := slopes_compare (f:=f) (g:=fun v => p 0*v)
    (p:=fun _ => p 0) (u:=fun _ => p 0)
    (fun z hz => ⟨hd z hz,he z,le_rfl⟩) le_rfl hx.1 hx.2
  have hl := slopes_compare (f:=fun v => p 0*v) (g:=f)
    (p:=fun _ => p 0) (u:=fun _ => p 0)
    (fun z hz => ⟨he z,hd z hz,le_rfl⟩) le_rfl hx.1 hx.2
  linarith only [hu,hl]

theorem affine_cap (h : smoothScale f p)
    (hc : ∀ x,unitPt x → p x=p 0) : slopeCap f (spanSize f) := by
  have hp := (h.2 0 atZero).1
  have he : spanSize f=p 0 := (affine_direction h hc atOne).trans (mul_one _)
  rw [he]
  refine ⟨hp,fun x y => ?_⟩
  rw [show f x.val-f y.val=p 0*(x.val-y.val) by
        linarith only [affine_direction h hc x.property,affine_direction h hc y.property],
    abs_mul,abs_of_pos hp]

theorem closed_flat (h : smoothScale f p) (hc : ∀ x∈Set.Ioo (0:ℝ) 1,p x=p 0)
    (x : ℝ) (hx : unitPt x) : p x=p 0 := by
  let S := Set.Ioo (0:ℝ) 1
  have hx' : x∈closure S := by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact hx
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
  have ht : Tendsto p (𝓝[S] x) (𝓝 (p x)) :=
    ((h.1 x hx).mono Set.Ioo_subset_Icc_self).tendsto
  have he : p=ᶠ[𝓝[S] x] (fun _ => p 0) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨S,self_mem_nhdsWithin,fun v hv => hc v hv⟩
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

end StraightLaw

section RigidCurve

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}

def negligibleLoss (W : Action → Fog J H) (b : I → Bool) (V : ℝ) :=
  ∀ η : ℝ,0<η → ∀ n : ℕ,∃ m : ℕ,n<m ∧ ∃ K L : Type,
    fogFits true (W ∘ axisAt b) (Fin m) K L (halfWidthBill ((V+η)/m))

theorem nonlinear_price (h : linearAxis W f) (hb : Function.Surjective b)
    (hs : smoothScale f p) (hv : ¬∀ x,unitPt x → p x=p 0) :
    ∃ η : ℝ,0<η ∧ ∃ n : ℕ,∀ (M K L : Type) [Fintype M],n≤Fintype.card M →
      ∀ E,fogFits true (W ∘ axisAt b) M K L E →
        halfWidthBill ((spanSize f+η)/Fintype.card M)≤E := by
  have hh : ¬∀ x∈Set.Ioo (0:ℝ) 1,p x=p 0 := fun ha => hv (closed_flat hs ha)
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  obtain ⟨a,c,R,hr⟩ := curve_has_distortion hs hx hx'
  exact nonlinear_barrier h hb hr

theorem straight_iff (h : linearAxis W f) (hb : Function.Surjective b)
    (hs : smoothScale f p) :
    negligibleLoss W b (spanSize f) ↔ ∀ x,unitPt x → p x=p 0 := by
  constructor
  · intro hn
    by_contra hv
    obtain ⟨η,he,n,hq⟩ := nonlinear_price h hb hs hv
    obtain ⟨m,hm,K,L,hk⟩ := hn (η/2) (half_pos he) n
    have hu := hq (Fin m) K L (by rw [Fintype.card_fin];omega) _ hk
    rw [Fintype.card_fin] at hu
    have hp : (0:ℝ)<m := by exact_mod_cast (Nat.zero_le _).trans_lt hm
    have ht := strict_charge (v:=(spanSize f+η/2)/m) (g:=η/2/m)
      (by have := span_size h;positivity) (by positivity)
    rw [show (spanSize f+η/2)/m+η/2/m=(spanSize f+η)/m by ring] at ht
    exact ht.not_ge hu
  intro hc η he n
  let m := n+1
  have hm : 0<(m:ℝ) := by unfold m;positivity
  refine ⟨m,by omega, Fin (2*m),Fin (4*m),?_⟩
  have ht := stream_linear (M:=Fin m) (K:=Fin (2*m)) (L:=Fin (4*m)) h
    (affine_cap hs hc) b (by simp) (by simp)
  rw [Fintype.card_fin] at ht
  exact raise_risk ht (width_mono (div_nonneg (span_size h).le hm.le)
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) hm.le))

end RigidCurve

end Feedback

#print axioms Feedback.line_segments
#print axioms Feedback.line_distance
#print axioms Feedback.paired_separation
#print axioms Feedback.together_exact
#print axioms Feedback.line_required
#print axioms Feedback.line_center
#print axioms Feedback.line_twin
#print axioms Feedback.line_walls
#print axioms Feedback.line_sufficient
#print axioms Feedback.exact_online_width
#print axioms Feedback.point_axis
#print axioms Feedback.line_codes
#print axioms Feedback.line_intervals
#print axioms Feedback.width_pos_any
#print axioms Feedback.risk_width_cost
#print axioms Feedback.width_mono
#print axioms Feedback.span_size
#print axioms Feedback.span_floor
#print axioms Feedback.span_terminal
#print axioms Feedback.span_terminal_iff
#print axioms Feedback.bin_propagate
#print axioms Feedback.scale_bounded
#print axioms Feedback.stream_linear
#print axioms Feedback.width_stream_floor
#print axioms Feedback.width_extra
#print axioms Feedback.strict_charge
#print axioms Feedback.nonlinear_barrier
#print axioms Feedback.affine_direction
#print axioms Feedback.affine_cap
#print axioms Feedback.closed_flat
#print axioms Feedback.nonlinear_price
#print axioms Feedback.straight_iff
