import TwoStressed
import TwoSixTable
import TwoGridBill

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Fits

variable {P : Model} {d : Profile} {n i N : ℕ} {x y z u v p C : ℝ} {a : Action}

def fits (P : Model) (d : Profile) (n : ℕ) (C x y : ℝ) :=
  ∃ i<n,∃ a : Action,loadAt P d n i x a≤C ∧ loadAt P d n i y a≤C

def solid (E : Finset ℝ) (x y : ℝ) := ∀ z∈E,x<z → z<y → False

theorem load_between (hi : i<n) (hx : unitPt x) (hy : unitPt y)
    (hl : loadAt P d n i x a≤C) (hr : loadAt P d n i y a≤C)
    (hz : z∈Set.Icc x y) : loadAt P d n i z a≤C := by
  have hh := exact_slot (N:=fun _ => n) P d (show enabled false true from Or.inr rfl) hi
  rw [←hh] at hl hr ⊢
  exact endpoint_test P hx hy _ _ _ _ hl hr hz

theorem midpoint_safe (b : Bool) (hi : i<n) : bounded (midpointAt b n i) := by
  obtain ⟨hl,hr⟩ := tile_inside b hi
  unfold bottom at hl
  unfold top at hr
  constructor <;> linarith only [hl,hr,width_pos b hi]

theorem same_focus (hp : |2*p-x-y|≤C) :
    (p-x)^2≤(p-y)^2+C*|x-y| := by
  have hh := mul_le_mul_of_nonneg_left hp (abs_nonneg (y-x))
  rw [abs_sub_comm, mul_comm _ C] at hh
  have hu : (y-x)*(2*p-x-y)≤C*|x-y| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact hh
  linarith only [hu]

theorem load_lip (P : Model) (d : Profile) (hi : i<n)
    (hx : unitPt x) (hy : unitPt y) (a : Action) :
    loadAt P d n i x a≤loadAt P d n i y a+4*|x-y| := by
  have hh := same_focus (C:=2) (p:=a.val) (x:=x) (y:=y)
    (abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,a.property.1,a.property.2]))
  have hl := shape_range P hx
  have hr := shape_range P hy
  have ht := midpoint_safe d.both hi
  have hx' := same_focus (C:=4) (p:=midpointAt d.both n i) (x:=P.shape x) (y:=P.shape y)
    (abs_le.mpr (by
      constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,ht.1,ht.2]))
  rw [sub_sq_comm,sub_sq_comm (midpointAt _ _ _) _] at hx'
  have hd : 4/P.c≤8 := (div_le_iff₀ (pivot_pos P)).mpr (by linarith only [P.left])
  have hu := (shape_lip P hx hy).trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  have hw := mul_le_mul_of_nonneg_left hx' (price_pos P d).le
  have he := mul_le_mul (price_cap P d) hu (abs_nonneg _) (by norm_num)
  unfold loadAt residual
  unfold priceScale at hw he
  linarith only [hh,hw,he]

theorem fits_shift (h : fits P d n (paidFloor P d n) y z)
    (hx : unitPt x) (hy : unitPt y) (hw : 4*|x-y|≤priceScale P d*(pix N)^2) :
    fits P d n (budgetAt P d n N) x z := by
  obtain ⟨i,hi,a,hl,hr⟩ := h
  exact ⟨_,hi,a,(load_lip _ _ hi hx hy a).trans (add_le_add hl hw),
    hr.trans (budget_above _ _ _ _).le⟩

end Fits

section TileSavings

variable {P : Model} {d : Profile} {b : Bool} {n i : ℕ} {u v x y r : ℝ}

theorem gap_saved (hi : i<n)
    (hu : u∈Set.Icc (bottom b n i) (top b n i))
    (hv : v∈Set.Icc (bottom b n i) (top b n i))
    (h : v-u≤halfWidth b n i) (hle : u≤v) :
    residual b n i u+residual b n i v+halfWidth b n i*(v-u)≤2*floorCost b n := by
  have hh := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hv.2)
  have hj := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hle)
  unfold bottom top at hh
  unfold residual
  linarith only [hh,hj,corner_radius b (show 0<n by omega) i]

theorem gap_abs (hi : i<n)
    (hu : u∈Set.Icc (bottom b n i) (top b n i))
    (hv : v∈Set.Icc (bottom b n i) (top b n i))
    (h : |v-u|≤halfWidth b n i) :
    residual b n i u+residual b n i v+halfWidth b n i*|v-u|≤2*floorCost b n := by
  rcases le_total u v with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h ⊢
    exact gap_saved hi hu hv h h'
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h')] at h ⊢
  rw [add_comm (residual b n i u)]
  exact gap_saved hi hv hu h h'

theorem tile_savings (hi : i<n) (hx : unitPt x) (hy : unitPt y)
    (hu : P.shape x∈Set.Icc (bottom d.both n i) (top d.both n i))
    (hv : P.shape y∈Set.Icc (bottom d.both n i) (top d.both n i))
    (h : |P.shape y-P.shape x|≤halfWidth d.both n i)
    (hc : 2*(y-x)^2≤priceScale P d*(halfWidth d.both n i*|P.shape y-P.shape x|)) :
    fits P d n (paidFloor P d n) x y := by
  have h₀ := mul_le_mul_of_nonneg_left (residual_pay d.both hi hu) (price_pos P d).le
  have h₁ := mul_le_mul_of_nonneg_left (residual_pay d.both hi hv) (price_pos P d).le
  have h₂ := mul_le_mul_of_nonneg_left (gap_abs hi hu hv h) (price_pos P d).le
  by_cases hh : loadAt P d n i y ⟨x,hx⟩≤paidFloor P d n
  · refine ⟨_,hi,⟨x,hx⟩,?_,hh⟩
    change d.offset+(x-x)^2+priceScale P d*_≤_
    unfold paidFloor
    linarith only [h₀]
  refine ⟨_,hi,⟨y,hy⟩,?_,?_⟩
  · change ¬d.offset+(x-y)^2+priceScale P d*_≤_ at hh
    change d.offset+(y-x)^2+priceScale P d*_≤_
    unfold paidFloor at hh ⊢
    linarith only [hh,h₂,hc]
  change d.offset+(y-y)^2+priceScale P d*_≤_
  unfold paidFloor
  linarith only [h₁]

theorem minimum_width (b : Bool) (hn : 0<n) :
    ∃ η : ℝ,0<η ∧ ∀ i<n,η≤halfWidth b n i := by
  obtain ⟨i,hi,hh⟩ := Finset.exists_min_image (Finset.range n) (halfWidth b n)
    ⟨0,Finset.mem_range.mpr hn⟩
  exact ⟨_,width_pos b (Finset.mem_range.mp hi),fun _ hj => hh _ (Finset.mem_range.mpr hj)⟩

end TileSavings

section BreakGate

variable {P : Model} {b : Bool} {n i : ℕ} {u v t x y : ℝ}

def preimages (P : Model) (t : ℝ) : Finset ℝ :=
  {P.c+√((1-t)*P.c^2/2),P.c-√((1-t)*P.c^2/2)}

def fences (b : Bool) (n : ℕ) := (Finset.range (n+1)).image (bottom b n)

def breakGates (P : Model) (b : Bool) (n : ℕ) :=
  (fences b n).biUnion (preimages P)

theorem shape_preimage (P : Model) (x : ℝ) : x∈preimages P (P.shape x) := by
  have hp := pivot_pos P
  have hh : (1-P.shape x)*P.c^2/2=(x-P.c)^2 := by
    unfold Model.shape
    field_simp
    ring
  simp only [preimages,hh,Real.sqrt_sq_eq_abs,Finset.mem_insert,Finset.mem_singleton]
  rcases le_total P.c x with h|h
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  right
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem fences_bounds (b : Bool) (hi : i<n) :
    bottom b n i∈fences b n ∧ top b n i∈fences b n := by
  rw [tile_meet]
  exact ⟨Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega : i<n+1),rfl⟩,
    Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega : i+1<n+1),rfl⟩⟩

theorem share_fence (hn : 0<n) (hu : bounded u) (hv : bounded v)
    (h : solid (fences b n) u v) (h' : solid (fences b n) v u) :
    ∃ i<n,u∈Set.Icc (bottom b n i) (top b n i) ∧ v∈Set.Icc (bottom b n i) (top b n i) := by
  obtain ⟨i,hi,hl,hr⟩ := tile_choice b hn (t:=(u+v)/2)
    (by constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2])
  obtain ⟨h₀,h₁⟩ := fences_bounds b hi
  refine ⟨_,hi,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact le_of_not_gt (fun hf => h _ h₀ hf (by linarith only [hf,hl]))
  · exact le_of_not_gt (fun hf => h' _ h₁ (by linarith only [hf,hr]) hf)
  · exact le_of_not_gt (fun hf => h' _ h₀ hf (by linarith only [hf,hl]))
  exact le_of_not_gt (fun hf => h _ h₁ (by linarith only [hf,hr]) hf)

theorem gate_pair (hn : 0<n) (hx : unitPt x) (hy : unitPt y) (hxy : x≤y)
    (h : solid (breakGates P b n) x y) :
    ∃ i<n,P.shape x∈Set.Icc (bottom b n i) (top b n i) ∧
      P.shape y∈Set.Icc (bottom b n i) (top b n i) := by
  apply share_fence hn (shape_range P hx) (shape_range P hy)
  · intro t ht hl hr
    obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc hxy (shape_continuous P).continuousOn
      (show t∈Set.Icc (P.shape x) (P.shape y) from ⟨hl.le,hr.le⟩)
    exact h _ (Finset.mem_biUnion.mpr ⟨_,ht,shape_preimage P z⟩)
      (hz.1.lt_of_ne (fun he => hl.ne (congrArg P.shape he)))
      (hz.2.lt_of_ne (fun he => hr.ne (congrArg P.shape he)))
  intro t ht hl hr
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc' hxy (shape_continuous P).continuousOn
    (show t∈Set.Icc (P.shape y) (P.shape x) from ⟨hl.le,hr.le⟩)
  exact h _ (Finset.mem_biUnion.mpr ⟨_,ht,shape_preimage P z⟩)
    (hz.1.lt_of_ne (fun he => hr.ne' (congrArg P.shape he)))
    (hz.2.lt_of_ne (fun he => hl.ne' (congrArg P.shape he)))

end BreakGate

section OuterSavings

variable {P : Model} {d : Profile} {n : ℕ} {x y h r : ℝ}

theorem gap_slope (P : Model) (hx : unitPt x) (hy : unitPt y) (hxy : x≤y)
    (he : h≤ |x+y-2*P.c|) :
    h*(y-x)≤ |P.shape y-P.shape x| ∧ |P.shape y-P.shape x|≤8*(y-x) := by
  have hp := pivot_pos P
  have he' : P.shape y-P.shape x= -2*(x+y-2*P.c)*(y-x)/P.c^2 := by
    unfold Model.shape
    field_simp
    ring
  have hl : 1≤2/P.c^2 := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith only [hp,P.right])
  have hr : 4/P.c≤8 := (div_le_iff₀ hp).mpr (by linarith only [P.left])
  have hz := sub_nonneg.mpr hxy
  constructor
  · rw [he',abs_div,abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos hp),abs_neg,abs_of_nonneg hz,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ |x+y-2*P.c| *(y-x) := mul_le_mul_of_nonneg_right he hz
      _ ≤ (2/P.c^2)*(|x+y-2*P.c| *(y-x)) := le_mul_of_one_le_left
        (mul_nonneg (abs_nonneg _) hz) hl
      _ = _ := by ring
  exact (shape_lip P hy hx).trans ((mul_le_mul_of_nonneg_right hr
    (abs_nonneg _)).trans_eq (by rw [abs_of_nonneg hz]))

def thinAt (P : Model) (d : Profile) (n : ℕ) (h r : ℝ) :=
  r≤h/2 ∧ ∀ i<n,8*r≤halfWidth d.both n i ∧
    2*r≤priceScale P d*(halfWidth d.both n i*h)

theorem thin_exists (P : Model) (d : Profile) (hn : 0<n) (hh : 0<h) :
    ∃ r,0<r ∧ thinAt P d n h r := by
  obtain ⟨η,hη,hW⟩ := minimum_width d.both hn
  have hp := price_pos P d
  let r := min (h/2) (min (η/8) (priceScale P d*(η*h)/2))
  refine ⟨r,by unfold r;positivity,min_le_left _ _,?_⟩
  intro i hi
  have h₀ : r≤η/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₁ : r≤priceScale P d*(η*h)/2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by linarith only [h₀,hW i hi],le_trans (by linarith only [h₁] :
    2*r≤priceScale P d*(η*h)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hW i hi) hh.le) hp.le)⟩

theorem outer_savings (hn : 0<n) (hr : thinAt P d n h r)
    (hx : unitPt x) (hy : unitPt y) (hxy : x≤y)
    (hs : solid (breakGates P d.both n) x y)
    (hd : y-x≤r) (he : h≤ |x+y-2*P.c|) :
    fits P d n (paidFloor P d n) x y := by
  obtain ⟨i,hi,hl,hu⟩ := gate_pair hn hx hy hxy hs
  obtain ⟨h₀,h₁⟩ := gap_slope P hx hy hxy he
  obtain ⟨ht,hf⟩ := hr.2 _ hi
  refine tile_savings hi hx hy hl hu (by linarith only [h₁,hd,ht]) ?_
  have hh := mul_le_mul_of_nonneg_right
    (show 2*(y-x)≤priceScale P d*(halfWidth d.both n i*h) by linarith only [hf,hd])
    (sub_nonneg.mpr hxy)
  have hj := mul_le_mul_of_nonneg_left h₀
    (mul_pos (price_pos P d) (width_pos d.both hi)).le
  linarith only [hh,hj]

end OuterSavings

section Coarse

variable {x y z r t : ℝ} {n N k : ℕ} {P : Model} {d : Profile} {E G : Finset ℝ}

def inUnit (G : Finset ℝ) := G.filter (fun x => 0<x ∧ x<1)

theorem inside_filter (G : Finset ℝ) : CutsIn (inUnit G) :=
  fun _ h => (Finset.mem_filter.mp h).2

theorem inside_solid (hx : 0≤x) (hy : y≤1)
    (hs : solid (inUnit G) x y) : solid G x y := by
  intro z hz h₀ h₁
  exact hs _ (Finset.mem_filter.mpr ⟨hz,hx.trans_lt h₀,h₁.trans_le hy⟩) h₀ h₁

theorem coarse_mesh (hr : 0<r) :
    ∃ G : Finset ℝ,∀ x y : ℝ,0≤x → y≤1 → solid G x y → y-x≤r := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  let a := (n:ℝ)+1
  have ha : 0<a := by unfold a;positivity
  refine ⟨(Finset.range (n+2)).image (fun k : ℕ => (k:ℝ)/a),?_⟩
  intro x y hx hy hs
  by_contra! h
  let k := ⌊x*a⌋₊+1
  have hk : (k:ℝ)≤x*a+1 := by
    unfold k;rw [Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hx ha.le)) _
  have hl : x<(k:ℝ)/a := (lt_div_iff₀ ha).mpr (by
    unfold k;rw [Nat.cast_succ];exact Nat.lt_floor_add_one _)
  have hu : (k:ℝ)/a<y := (div_lt_iff₀ ha).mpr (by
    have ht : 1/a<y-x := hn.trans h
    linarith only [hk,(div_lt_iff₀ ha).mp ht])
  have he : (k:ℝ)<a := (div_lt_iff₀ ha).mp (hu.trans_le hy) |>.trans_eq (one_mul a)
  have he' : k<n+1 := by unfold a at he;exact_mod_cast he
  exact hs _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩) hl hu

def guardSet (P : Model) (d : Profile) (n : ℕ) (r : ℝ) (G : Finset ℝ) :=
  CutsIn G ∧ ∀ x y : ℝ,unitPt x → unitPt y → solid G x y →
    y-x≤r/2 ∧ solid (breakGates P d.both n) x y

theorem guard_exists (P : Model) (d : Profile) (n : ℕ) (hr : 0<r) :
    ∃ G : Finset ℝ,guardSet P d n r G := by
  obtain ⟨W,hW⟩ := coarse_mesh (half_pos hr)
  refine ⟨inUnit (W∪breakGates P d.both n),inside_filter _,?_⟩
  intro x y hx hy hs
  have hh := inside_solid hx.1 hy.2 hs
  exact ⟨hW x y hx.1 hy.2 (fun z hz => hh z (Finset.mem_union_left _ hz)),
    fun z hz => hh z (Finset.mem_union_right _ hz)⟩

def approximates (E G : Finset ℝ) (δ : ℝ) :=
  ∀ x∈G,∃ y∈(insert 0 E : Finset ℝ),0≤x-y ∧ x-y≤δ

theorem shifted_guard {δ : ℝ} (hx : 0≤x)
    (hs : solid E x y) (he : approximates E G δ) :
    solid G (min y (x+δ)) y := by
  intro z hz h₀ h₁
  obtain ⟨w,hw,hl,hr⟩ := he _ hz
  have h' := (min_lt_iff.mp h₀).resolve_left h₁.not_gt
  have hh : x<w := by linarith only [h',hr]
  rcases Finset.mem_insert.mp hw with h|h
  · exact (hx.trans_lt hh).ne' h
  exact hs _ h hh (by linarith only [hl,h₁])

end Coarse

section CoreSave

variable {P : Model} {d : Profile} {n N : ℕ} {x y t h r : ℝ} {a : Action}

def pivotPower (P : Model) (d : Profile) := dilation P d/P.c^2
def nearCenter (P : Model) (d : Profile) (n : ℕ) (t h : ℝ) :=
  0<h ∧ h≤1-P.c ∧ t^2+pivotPower P d*h^2≤(pivotSlope P d n)^2

theorem power_pos (P : Model) (d : Profile) : 0<pivotPower P d :=
  div_pos (dilation_range P d).1 (sq_pos_of_pos (pivot_pos P))

theorem center_exists (ht : 0<t) (hu : t<pivotSlope P d n) :
    ∃ h,nearCenter P d n t h := by
  have hh : 0<(pivotSlope P d n)^2-t^2 := by nlinarith only [ht,hu]
  have hd := div_pos hh (power_pos P d)
  refine ⟨min (1-P.c) (√(_/_)),lt_min (sub_pos.mpr P.right) (Real.sqrt_pos.mpr hd),
    min_le_left _ _,?_⟩
  let u := ((pivotSlope P d n)^2-t^2)/pivotPower P d
  have hz : (min (1-P.c) (√u))^2≤(√u)^2 :=
    pow_le_pow_left₀ (le_min (sub_nonneg.mpr P.right.le) (Real.sqrt_nonneg _))
      (min_le_right _ _) _
  unfold u at hz
  rw [Real.sq_sqrt hd.le] at hz
  linarith only [(le_div_iff₀ (power_pos P d)).mp hz]

theorem last_load (P : Model) (d : Profile) (hn : 0<n) (x : ℝ) (a : Action) :
    loadAt P d n (n-1) x a=paidFloor P d n+(a.val-x)^2-
      (pivotSlope P d n)^2*(x-P.c)^2+pivotPower P d*(x-P.c)^2*(x-P.c)^2 := by
  rw [loadAt,final_residual _ hn (Nat.sub_add_cancel hn),Model.shape,pivot_sq P d hn]
  unfold paidFloor pivotPower dilation priceScale
  ring

theorem center_load (hn : 0<n) (hh : nearCenter P d n t h)
    (hx : |x-P.c|≤h)
    (ha : (a.val-x)^2≤(t*|x-P.c|)^2+priceScale P d*(pix N)^2) :
    loadAt P d n (n-1) x a≤budgetAt P d n N := by
  rw [last_load P d hn,budgetAt]
  rw [mul_pow,sq_abs] at ha
  have hu : (x-P.c)^2≤h^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hv := mul_le_mul_of_nonneg_left hu (power_pos P d).le
  have he := mul_le_mul_of_nonneg_right
    ((add_le_add_right hv (t^2)).trans hh.2.2) (sq_nonneg (x-P.c))
  linarith only [ha,he]

end CoreSave

section CoreRing

variable {E : Finset ℝ} {x y c u v t b h : ℝ}

theorem ring_gap (he : RingHits E c (pivotRatio t) b h) (hb : 0<b)
    (hs : solid E x y) (hx : |x-c|≤h) (hy : |y-c|≤h) :
    y-c≤pivotRatio t*max b (x-c) ∧ c-x≤pivotRatio t*max b (c-y) := by
  constructor
  · by_contra! hh
    obtain ⟨z,⟨hl,hr⟩,hz⟩ := he true _ _ (lt_max_of_lt_left hb) (le_max_left _ _)
      ((le_abs_self _).trans hy) hh
    simp only [radPt,sg,ite_true,one_mul] at hz
    exact hs _ hz (by linarith only [(le_max_right _ _).trans_lt hl])
      (by linarith only [hr])
  by_contra! hh
  obtain ⟨z,⟨hl,hr⟩,hz⟩ := he false _ _ (lt_max_of_lt_left hb) (le_max_left _ _)
    ((le_abs_self _).trans (by rwa [abs_sub_comm])) hh
  simp only [radPt,sg,Bool.false_eq_true,ite_false,neg_one_mul] at hz
  exact hs _ hz (by linarith only [hr])
    (by linarith only [(le_max_right _ _).trans_lt hl])

theorem ring_width (he : RingHits E c (pivotRatio t) b h) (ht : 0<t) (hu : t<1)
    (hb : 0<b) (hs : solid E x y) (hx : |x-c|≤h) (hy : |y-c|≤h) :
    y-x≤t*|x-c|+t*|y-c| ∨ y-x≤2*pivotRatio t*b := by
  obtain ⟨h₀,h₁⟩ := ring_gap he hb hs hx hy
  by_cases h : b≤x-c
  · rw [max_eq_right h] at h₀
    have hw := not_lt.mp (mt (opening_order hu).mpr (not_lt.mpr h₀))
    left
    linarith only [hw,mul_le_mul_of_nonneg_left (le_abs_self (x-c)) ht.le,
      mul_le_mul_of_nonneg_left (le_abs_self (y-c)) ht.le]
  rw [max_eq_left (le_of_not_ge h)] at h₀
  by_cases h' : b≤c-y
  · rw [max_eq_right h'] at h₁
    have hw := not_lt.mp (mt (opening_order hu).mpr (not_lt.mpr h₁))
    left
    linarith only [hw,mul_le_mul_of_nonneg_left (neg_le_abs (x-c)) ht.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (y-c)) ht.le]
  rw [max_eq_left (le_of_not_ge h')] at h₁
  right
  linarith only [h₀,h₁]

theorem overlap_aim (hx : unitPt x) (hy : unitPt y) (hxy : x≤y)
    (hu : 0≤u) (hv : 0≤v) (h : y-x≤u+v) :
    ∃ a : Action,|a.val-x|≤u ∧ |a.val-y|≤v := by
  let z:=min y (x+u)
  have hz : x≤z := le_min hxy (le_add_of_nonneg_right hu)
  have hl : z≤x+u := min_le_right _ _
  have hr : z≤y := min_le_left _ _
  have hh : y-v≤z := le_min (sub_le_self _ hv) (by linarith only [h])
  refine ⟨⟨z,hx.1.trans hz,hr.trans hy.2⟩,?_,?_⟩
  · change |z-x|≤_
    rw [abs_of_nonneg (sub_nonneg.mpr hz)]
    linarith only [hl]
  change |z-y|≤_
  rw [abs_of_nonpos (sub_nonpos.mpr hr)]
  linarith only [hh]

end CoreRing

section RingFits

variable {P : Model} {d : Profile} {n N : ℕ} {E : Finset ℝ} {x y t h : ℝ}

def throat (P : Model) (d : Profile) (t : ℝ) :=
  √(priceScale P d)/pivotRatio t

theorem throat_pos (P : Model) (d : Profile) (ht : 0<t) (hu : t<1) :
    0<throat P d t :=
  div_pos (Real.sqrt_pos.mpr (price_pos _ _)) (zero_lt_one.trans (opening_large ht hu))

theorem throat_exact (P : Model) (d : Profile) (ht : 0<t) (hu : t<1) (N : ℕ) :
    2*pivotRatio t*(throat P d t*pix N)=2*(√(priceScale P d)*pix N) := by
  have hp := zero_lt_one.trans (opening_large ht hu)
  unfold throat
  field_simp

theorem ring_fits (hn : 0<n) (ht : 0<t) (hu : t<1)
    (hh : nearCenter P d n t h)
    (he : RingHits E P.c (pivotRatio t) (throat P d t*pix N) h)
    (hx : unitPt x) (hy : unitPt y) (hxy : x≤y)
    (hs : solid E x y) (hl : |x-P.c|≤h) (hr : |y-P.c|≤h) :
    fits P d n (budgetAt P d n N) x y := by
  let w := √(priceScale P d)*pix N
  have hw : 0<w := mul_pos (Real.sqrt_pos.mpr (price_pos _ _)) (pix_pos _)
  have hw' : w^2=priceScale P d*(pix N)^2 := by
    rw [show w=√(priceScale P d)*pix N from rfl,mul_pow,Real.sq_sqrt (price_pos _ _).le]
  have hb := mul_pos (throat_pos P d ht hu) (pix_pos N)
  refine ⟨n-1,by omega,?_⟩
  rcases ring_width he ht hu hb hs hl hr with h|h
  · obtain ⟨a,h₀,h₁⟩ := overlap_aim hx hy hxy
      (mul_nonneg ht.le (abs_nonneg _)) (mul_nonneg ht.le (abs_nonneg _)) h
    have hp := mul_nonneg (price_pos P d).le (sq_nonneg (pix N))
    refine ⟨a,center_load hn hh hl ?_,center_load hn hh hr ?_⟩
    · exact (sq_le_sq.mpr (h₀.trans (le_abs_self _))).trans (le_add_of_nonneg_right hp)
    exact (sq_le_sq.mpr (h₁.trans (le_abs_self _))).trans (le_add_of_nonneg_right hp)
  rw [throat_exact P d ht hu,two_mul] at h
  obtain ⟨a,h₀,h₁⟩ := overlap_aim hx hy hxy hw.le hw.le h
  refine ⟨a,center_load hn hh hl ?_,center_load hn hh hr ?_⟩
  · rw [←hw']
    exact (sq_le_sq.mpr (h₀.trans (le_abs_self _))).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [←hw']
  exact (sq_le_sq.mpr (h₁.trans (le_abs_self _))).trans (le_add_of_nonneg_left (sq_nonneg _))

end RingFits

section SlopeKit

structure Assembly (P : Model) (d : Profile) (n : ℕ) (t : ℝ) where
  h : ℝ
  r : ℝ
  G : Finset ℝ
  D : ℕ
  npos : 0<n
  low : 0<t
  high : t<1
  center : nearCenter P d n t h
  thin : thinAt P d n h r
  guard : guardSet P d n r G
  small : pix D≤r/2
  cheap : 4*pix D≤priceScale P d

def coversLoad (P : Model) (d : Profile) (n : ℕ) (E : Finset ℝ) (C : ℝ) :=
  ∀ x y,unitPt x → unitPt y → x≤y → solid E x y → fits P d n C x y

variable {P : Model} {d : Profile} {n N : ℕ} {E : Finset ℝ} {x y t h r a : ℝ}

theorem prepare_assembly (hn : 0<n) (ht : 0<t) (hu : t<pivotSlope P d n) :
    Nonempty (Assembly P d n t) := by
  obtain ⟨h,hh⟩ := center_exists ht hu
  obtain ⟨r,hr,hf⟩ := thin_exists P d hn hh.1
  obtain ⟨G,hG⟩ := guard_exists P d n hr
  obtain ⟨D,hD⟩ := pick_depth (lt_min (half_pos hr)
    (div_pos (price_pos P d) (by norm_num : (0:ℝ)<4)))
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hD
  exact ⟨⟨h,r,G,D,hn,ht,by linarith only [hu,(pivot_range P d hn).2],hh,hf,hG,
    h₀.le,by linarith only [h₁]⟩⟩

theorem middle_or_edge (c : ℝ) (hxa : x≤a) (hay : a≤y) (hxy : y-x≤h/2) :
    (|x-c|≤h ∧ |y-c|≤h) ∨ h≤ |a+y-2*c| := by
  apply or_iff_not_imp_right.mpr
  intro hf
  obtain ⟨h₀,h₁⟩ := abs_lt.mp (lt_of_not_ge hf)
  constructor <;> rw [abs_le] <;>
    constructor <;> linarith only [hxa,hay,hxy,h₀,h₁]

theorem assembly_covers (W : Assembly P d n t)
    (he : RingHits E P.c (pivotRatio t) (throat P d t*pix N) W.h)
    (hg : approximates E W.G (pix (W.D+(N+N)))) :
    coversLoad P d n E (budgetAt P d n N) := by
  intro x y hx hy hxy hs
  let δ := pix (W.D+(N+N))
  let a := min y (x+δ)
  have hl : x≤a := le_min hxy (le_add_of_nonneg_right (pix_pos _).le)
  have hr : a≤y := min_le_left _ _
  have ha : unitPt a := ⟨hx.1.trans hl,hr.trans hy.2⟩
  have hj : a≤x+δ := min_le_right _ _
  obtain ⟨h₀,h₁⟩ := W.guard.2 a y ha hy (shifted_guard hx.1 hs hg)
  have hd : δ≤W.r/2 := (pix_le (Nat.le_add_right _ _)).trans W.small
  have hf : y-x≤W.h/2 := by linarith only [hj,h₀,hd,W.thin.1]
  rcases middle_or_edge P.c hl hr hf with ⟨h₂,h₃⟩|h₂
  · exact ring_fits W.npos W.low W.high W.center he hx hy hxy hs h₂ h₃
  have hu := outer_savings W.npos W.thin ha hy hr h₁
    (by linarith only [h₀,hr]) h₂
  refine fits_shift hu hx ha ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  have hp : δ=pix W.D*(pix N)^2 := by rw [pow_two];unfold δ;rw [zoom_add,zoom_add]
  rw [hp] at hj
  linarith only [hj,mul_le_mul_of_nonneg_right W.cheap (sq_nonneg (pix N))]

end SlopeKit

section GridGate

variable {P : Model} {d : Profile} {n N i j q a B : ℕ} {G E : Finset ℝ} {t x R b h δ : ℝ}

def gateCloud (G : Finset ℝ) (j : ℕ) := G.biUnion (fun x => cutOrbit x j)

theorem cloud_bound (G : Finset ℝ) (j : ℕ) : (gateCloud G j).card≤G.card*j := by
  refine Finset.card_biUnion_le.trans ?_
  simpa using (Finset.sum_le_sum (s:=G) (fun x _ => orbit_capacity x j))

theorem cloud_inside (G : Finset ℝ) (j : ℕ) : CutsIn (gateCloud G j) := by
  intro x hx
  obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hx
  exact orbit_inside y j _ hy

theorem cloud_forward (G : Finset ℝ) (j : ℕ) : Forward (gateCloud G j) := by
  intro x hx
  obtain ⟨y,hy,hh⟩ := Finset.mem_biUnion.mp hx
  exact (orbit_forward y j _ hh).imp_right (fun h => Finset.mem_biUnion.mpr ⟨y,hy,h⟩)

theorem cloud_approx (hG : CutsIn G) (j : ℕ) : approximates (gateCloud G j) G (pix j) := by
  intro x hx
  refine ⟨_,?_,rounded_distance x j⟩
  have hu := hG _ hx
  rcases Finset.mem_insert.mp (rounded_included hu.1.le hu.2 j) with h|h
  · rw [h];exact Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)

theorem join_rings (G : Finset ℝ) (hE : RingHits E x R b h) :
    RingHits (E∪G) x R b h := by
  intro s u v hu hw hv hk
  obtain ⟨w,hh,he⟩ := hE s u v hu hw hv hk
  exact ⟨w,hh,Finset.mem_union_left _ he⟩

theorem join_approx (E : Finset ℝ) {U : Finset ℝ} (hG : approximates U G δ) :
    approximates (E∪U) G δ := by
  intro x hx
  obtain ⟨y,hy,hh⟩ := hG _ hx
  refine ⟨y,?_,hh⟩
  rcases Finset.mem_insert.mp hy with h|h
  · rw [h];exact Finset.mem_insert_self _ _
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)

theorem exact_approx (G : Finset ℝ) (j : ℕ) : approximates G G (pix j) :=
  fun x hx => ⟨x,Finset.mem_insert_of_mem hx,by rw [sub_self];exact ⟨le_rfl,(pix_pos _).le⟩⟩

end GridGate

section AssemblyUpper

variable {P : Model} {d : Profile} {n N q a B : ℕ} {t : ℝ} {E : Finset ℝ}

theorem assembly_terminal (W : Assembly P d n t)
    (hq : 0<q) (ha : 0<a) (hg : radBase q^a<pivotRatio t) :
    ∃ J : ℕ,∀ N : ℕ,∃ E : Finset ℝ,CutsIn E ∧
      coversLoad P d n E (budgetAt P d n N) ∧
      a*Fintype.card (Cell E)≤2*q*N+J := by
  have hw := W.center.2.1
  obtain ⟨K,hK⟩ := regular_cover (throat_pos P d W.low W.high)
    (by linarith only [P.left,hw] : W.h≤1/2)
    (by linarith only [P.left,hw] : W.h≤P.c) hw hq ha hg
  refine ⟨K+a*(W.G.card+1),?_⟩
  intro N
  obtain ⟨E,hE,he,hc⟩ := hK N
  have hj := cuts_in_union hE W.guard.1
  refine ⟨_,hj,assembly_covers W (join_rings W.G he) (join_approx _ (exact_approx W.G _)),?_⟩
  rw [cell_count hj]
  nlinarith only [hc,Nat.mul_le_mul_left a (Finset.card_union_le E W.G)]

theorem assembly_online (W : Assembly P d n t)
    (hx : ¬∃ u : ℚ, (u:ℝ)=P.c)
    (hq : 0<q) (ha : 0<a) (hB : a≤B) (hg : radBase q^a<pivotRatio t) :
    ∃ J : ℕ,∀ N : ℕ,∃ E : Finset ℝ,CutsIn E ∧ Forward E ∧
      coversLoad P d n E (budgetAt P d n N) ∧
      a*B*Fintype.card (Cell E)≤2*(q*B+a)*recordSum (recordLag P.c) N+J*(N+1) := by
  have hw := W.center.2.1
  obtain ⟨K,hK⟩ := record_cover hx (throat_pos P d W.low W.high)
    (by linarith only [P.left,hw] : W.h≤1/2)
    (by linarith only [P.left,hw] : W.h≤P.c) hw hq ha hB hg
  refine ⟨K+a*B*(W.G.card*(W.D+2)+1),?_⟩
  intro N
  obtain ⟨E,hE,hF,he,hc⟩ := hK N
  let j := W.D+(N+N)
  let U := gateCloud W.G j
  have hj := cuts_in_union hE (cloud_inside W.G j)
  refine ⟨_,hj,forward_union hF (cloud_forward W.G j),
    assembly_covers W (join_rings U he) (join_approx _ (cloud_approx W.guard.1 j)),?_⟩
  rw [cell_count hj]
  have hp : U.card+1≤(W.G.card*(W.D+2)+1)*(N+1) := by
    refine le_trans (Nat.succ_le_succ (cloud_bound W.G j)) ?_
    unfold j
    nlinarith only [Nat.zero_le (W.G.card*W.D*N),Nat.zero_le W.G.card,Nat.zero_le N]
  have hh : (E∪U).card+1≤E.card+(W.G.card*(W.D+2)+1)*(N+1) := by
    have hw' := Finset.card_union_le E U
    omega
  nlinarith only [hc,Nat.mul_le_mul_left (a*B) hh]

end AssemblyUpper

end Feedback

#print axioms Feedback.load_between
#print axioms Feedback.midpoint_safe
#print axioms Feedback.same_focus
#print axioms Feedback.load_lip
#print axioms Feedback.fits_shift
#print axioms Feedback.gap_saved
#print axioms Feedback.gap_abs
#print axioms Feedback.tile_savings
#print axioms Feedback.minimum_width
#print axioms Feedback.shape_preimage
#print axioms Feedback.fences_bounds
#print axioms Feedback.share_fence
#print axioms Feedback.gate_pair
#print axioms Feedback.gap_slope
#print axioms Feedback.thin_exists
#print axioms Feedback.outer_savings
#print axioms Feedback.inside_filter
#print axioms Feedback.inside_solid
#print axioms Feedback.coarse_mesh
#print axioms Feedback.guard_exists
#print axioms Feedback.shifted_guard
#print axioms Feedback.power_pos
#print axioms Feedback.center_exists
#print axioms Feedback.last_load
#print axioms Feedback.center_load
#print axioms Feedback.ring_gap
#print axioms Feedback.ring_width
#print axioms Feedback.overlap_aim
#print axioms Feedback.throat_pos
#print axioms Feedback.throat_exact
#print axioms Feedback.ring_fits
#print axioms Feedback.prepare_assembly
#print axioms Feedback.middle_or_edge
#print axioms Feedback.assembly_covers
#print axioms Feedback.cloud_bound
#print axioms Feedback.cloud_inside
#print axioms Feedback.cloud_forward
#print axioms Feedback.cloud_approx
#print axioms Feedback.join_rings
#print axioms Feedback.join_approx
#print axioms Feedback.exact_approx
#print axioms Feedback.assembly_terminal
#print axioms Feedback.assembly_online
