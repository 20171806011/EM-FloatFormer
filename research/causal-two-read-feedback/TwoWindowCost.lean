import TwoWindowWriter
import TwoOuter

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section WindowCubic

variable {A : OrderedLoud} {i j k : ℕ} {h q t x u v C : ℝ}


def bent (h x : ℝ) := x^3-3*h^2*x

def roll (A : OrderedLoud) (h : ℝ) (i : ℕ) (t : ℝ) :=
  ∑ j∈winset i,bent h (t-A.v j)

theorem cubic_tangent (hh : 0≤h) (hx : 0≤x) :
    -2*h^3≤bent h x := by
  unfold bent
  linarith only [mul_nonneg (sq_nonneg (x-h)) (show 0≤x+2*h by linarith only [hh,hx])]

theorem cubic_reverse (hh : 0≤h) (hx : x≤0) :
    bent h x≤2*h^3 := by
  have hu := cubic_tangent hh (neg_nonneg.mpr hx)
  unfold bent at *
  linarith only [hu]

theorem roll_first (A : OrderedLoud) (hh : 0≤h) :
    roll A h 0 weak≤8*h^3 := by
  have he (j : ℕ) := cubic_reverse hh (sub_nonpos.mpr (A.inside j).1)
  rw [roll,expand_four]
  linarith only [he 0,he (0+1),he (0+2),he (0+3)]

theorem roll_last (A : OrderedLoud) (k : ℕ) (hh : 0≤h) :
    -8*h^3≤roll A h k strong := by
  have he (j : ℕ) := cubic_tangent hh (sub_nonneg.mpr (A.inside j).2)
  rw [roll,expand_four]
  linarith only [he k,he (k+1),he (k+2),he (k+3)]

theorem roll_seam (A : OrderedLoud) (hi : i<k) (hh : 0≤h) :
    roll A h (i+1) (edgeAt A k (i+1))≤roll A h i (edgeAt A k (i+1))+4*h^3 := by
  rw [edgeAt,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]
  have he := seam_between A i
  simp only [roll,expand_four]
  linarith only [cubic_tangent hh (sub_nonneg.mpr he.1),
    cubic_reverse hh (sub_nonpos.mpr he.2)]

theorem roll_formula (A : OrderedLoud) (i : ℕ) (h u v : ℝ) :
    roll A h i v-roll A h i u =
      6*(v-u)*(pane A i u+pane A i v)-2*(v-u)^3-12*h^2*(v-u) := by
  simp only [roll,pane,expand_four,bent]
  ring

def allowance (C h q : ℝ) := 12*(C-h^2)-6*q^2

theorem roll_interval (hC : pricedWindows A k C) (hi : i≤k) (h : ℝ) (hq : 0≤q) :
    roll A h i (edgeAt A k (i+1))-roll A h i (edgeAt A k i) ≤
      allowance C h q*(edgeAt A k (i+1)-edgeAt A k i)+4*q^3 := by
  have hd := sub_nonneg.mpr (edge_asc A k (show i≤ i+1 by omega))
  have ha := cubic_tangent hq hd
  obtain ⟨hl,hr⟩ := hC _ hi
  rw [roll_formula,allowance]
  unfold bent at ha
  linarith only [ha,mul_le_mul_of_nonneg_left (add_le_add hl hr) hd]

end WindowCubic

section WindowFloor

variable {A : OrderedLoud} {i j k : ℕ} {h q t x u v C : ℝ}


theorem roll_prefix (hC : pricedWindows A k C) (hi : i≤k) (hh : 0≤h) (hq : 0≤q) :
    roll A h i (edgeAt A k i)≤8*h^3+allowance C h q*(edgeAt A k i-weak)+
      i*(4*q^3+4*h^3) := by
  induction i with
  | zero =>
    rw [edge_first]
    simpa using roll_first A hh
  | succ i ih =>
    have hl : i<k := hi
    have ht := ih hl.le
    have hs := roll_seam A hl hh
    have hb := roll_interval hC hl.le h hq
    rw [Nat.cast_succ]
    linarith only [hs,ht,hb]

theorem roll_sum (hC : pricedWindows A k C) (hh : 0≤h) (hq : 0≤q) :
    0≤allowance C h q*(strong-weak)+4*((k:ℝ)+4)*h^3+4*((k:ℝ)+1)*q^3 := by
  have hs := roll_prefix hC le_rfl hh hq
  have hv := roll_interval hC le_rfl h hq
  rw [edge_last] at hv
  linarith only [hs,hv,roll_last A k hh]

def windowFloor (k : ℕ) :=
  (2*(strong-weak)/((k:ℝ)+4))^2/3+((strong-weak)/((k:ℝ)+1))^2/6

def windowRoof (k : ℕ) :=
  (3:ℝ)/2*((strong-weak)/((k:ℝ)+1))^2

theorem windows_pay (hC : pricedWindows A k C) : windowFloor k≤C := by
  let h := 2*(strong-weak)/((k:ℝ)+4)
  let q := (strong-weak)/((k:ℝ)+1)
  have hg := sub_pos.mpr window_bounds.2.1
  have hh : 0≤h := by unfold h;positivity
  have hq : 0≤q := by unfold q;positivity
  have he : ((k:ℝ)+4)*h=2*(strong-weak) := by
    unfold h
    field_simp
  have hf : ((k:ℝ)+1)*q=strong-weak := by
    unfold q
    field_simp
  have hc := roll_sum hC hh hq
  unfold allowance at hc
  change h^2/3+q^2/6≤C
  apply le_of_mul_le_mul_left _ hg
  linarith only [hc,congrArg (fun a : ℝ => a*h^2) he,
    congrArg (fun a : ℝ => a*q^2) hf]

theorem ordered_floor (hC : pricedWindows A k C) :
    (3:ℝ)/2*((strong-weak)/((k:ℝ)+4))^2≤C := by
  apply le_trans _ (windows_pay hC)
  have hd := (sub_pos.mpr window_bounds.2.1).le
  have hs := div_le_div_of_nonneg_left hd
    (show 0<(k:ℝ)+1 by positivity) (show (k:ℝ)+1≤(k:ℝ)+4 by linarith)
  have he := pow_le_pow_left₀ (by positivity) hs 2
  rw [windowFloor,mul_div_assoc]
  linarith only [he]

end WindowFloor

section Regular

variable {A : OrderedLoud} {i j k : ℕ} {h q t x u v C : ℝ}


def loudPitch (k : ℕ) := (strong-weak)/((k:ℝ)+1)
def ladder (k i : ℕ) := weak+((i:ℝ)-1)*loudPitch k
def regularAt (k i : ℕ) := weak+(i:ℝ)*loudPitch k

theorem loud_pitch_pos (k : ℕ) : 0<loudPitch k :=
  div_pos (sub_pos.mpr window_bounds.2.1) (by positivity)

def regularLoud (k : ℕ) : OrderedLoud where
  v j := shut (ladder k j)
  inside _ := shut_in _
  asc := by
    intro i j hij
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    have hh : (i:ℝ)≤j := by exact_mod_cast hij
    unfold ladder
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (loud_pitch_pos k).le]

theorem regular_right (k : ℕ) : regularAt k (k+1)=strong := by
  rw [regularAt,Nat.cast_succ,loudPitch,mul_div_cancel₀ _ (by positivity)]
  ring

theorem regular_pick (k : ℕ) (ht : t ∈ Set.Icc weak strong) :
    ∃ i,i≤k ∧ t∈Set.Icc (regularAt k i) (regularAt k (i+1)) := by
  rcases ht.2.eq_or_lt with rfl|he
  · refine ⟨k,le_rfl,?_,?_⟩
    · have hh := loud_pitch_pos k
      have hd := regular_right k
      rw [regularAt,Nat.cast_succ] at hd
      rw [regularAt]
      linarith only [hh,hd]
    rw [regular_right]
  have hm : regularAt k 0≤t := by simpa [regularAt] using ht.1
  obtain ⟨i,hi,h₁,h₂⟩ := adjacent_interval (regularAt k) (k+1)
    hm (by rwa [regular_right])
  exact ⟨i,by omega,h₁,h₂.le⟩

theorem regular_window (ht : t∈Set.Icc weak strong)
    (hw : t∈Set.Icc (regularAt k i) (regularAt k (i+1))) :
    pane (regularLoud k) i t ≤ windowRoof k := by
  have he : pane (regularLoud k) i t ≤
      (∑ j∈winset i,(ladder k j-t)^2)/4 :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => shut_square ht _)) (by norm_num)
  apply he.trans
  have hh := mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hw.2)
  rw [expand_four]
  change _≤3/2*loudPitch k^2
  unfold ladder
  unfold regularAt at hh
  push_cast at hh ⊢
  linarith only [hh]

theorem regular_bound (hi : i≤k)
    (ht : t ∈ Set.Icc (edgeAt (regularLoud k) k i) (edgeAt (regularLoud k) k (i+1))) :
    pane (regularLoud k) i t ≤ windowRoof k := by
  have hr : t ∈ Set.Icc weak strong :=
    ⟨(edge_inside _ _ _).1.trans ht.1,ht.2.trans (edge_inside _ _ _).2⟩
  obtain ⟨j,hj,hh⟩ := regular_pick k hr
  have hw (l : ℕ) (hl : l∈winset j) : l<k+4 :=
    (Finset.mem_Ico.mp hl).2.trans_le (Nat.add_le_add_right hj _)
  exact (closest_four (winset_card j) hw hi ht).trans (regular_window hr hh)

theorem regular_windows (k : ℕ) :
    pricedWindows (regularLoud k) k (windowRoof k) := by
  intro i hi
  have h := edge_asc (regularLoud k) k (show i≤ i+1 by omega)
  exact ⟨regular_bound hi ⟨le_rfl,h⟩,regular_bound hi ⟨h,le_rfl⟩⟩

end Regular

section QuadraticSet

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


abbrev Slate := ℝ × (ℕ → ℝ)

def gateForm (k i : ℕ) (B : Slate) :=
  if i=0 then weak else if i≤k then (B.2 (i-1)+B.2 (i-1+4))/2 else strong

def qForm (k i j : ℕ) (B : Slate) :=
  (∑ a∈winset i,(B.2 a-gateForm k j B)^2)/4

def locus (k : ℕ) : Set Slate :=
  (Set.Icc ((0:ℝ),fun _ => weak) ((1:ℝ),fun _ => strong) ∩ {B | Monotone B.2}) ∩
  ⋂ i : Fin (k+1), {B | qForm k i.val i.val B≤B.1} ∩ {B | qForm k i.val (i.val+1) B≤B.1}

theorem gate_continuous (k j : ℕ) : Continuous (gateForm k j) := by
  unfold gateForm
  by_cases h : j=0
  · simp [h,continuous_const]
  by_cases hh : j≤k
  · simp only [ite_eq_right h,ite_eq_left hh]
    fun_prop
  simp [h,hh,continuous_const]

theorem q_continuous (k i j : ℕ) : Continuous (qForm k i j) := by
  unfold qForm
  apply Continuous.div_const
  apply continuous_finsetSum
  intro a _
  exact (((continuous_apply a).comp continuous_snd).sub (gate_continuous k j)).pow 2

theorem compact_locus (k : ℕ) : IsCompact (locus k) := by
  unfold locus
  apply IsCompact.inter_right
  · exact isCompact_Icc.inter_right (isClosed_monotone.preimage continuous_snd)
  apply isClosed_iInter
  intro i
  exact (isClosed_le (q_continuous _ _ _) continuous_fst).inter
    (isClosed_le (q_continuous _ _ _) continuous_fst)

theorem to_locus (h : pricedWindows A k C) (hc : C≤1) : (C,A.v)∈locus k := by
  have hp : 0≤windowFloor k := by unfold windowFloor;positivity
  refine ⟨⟨⟨⟨hp.trans (windows_pay h),fun j => (A.inside j).1⟩,
    hc,fun j => (A.inside j).2⟩,A.asc⟩,?_⟩
  exact Set.mem_iInter.mpr (fun i => h i.val (Nat.le_of_lt_succ i.isLt))

theorem of_locus {B : Slate} (h : B∈locus k) :
    B.1≤1 ∧ ∃ A,pricedWindows A k B.1 := by
  obtain ⟨⟨⟨⟨_,hl⟩,⟨hc,hr⟩⟩,ha⟩,ht⟩ := h
  let P : OrderedLoud := ⟨B.2,fun j => ⟨hl j,hr j⟩,ha⟩
  refine ⟨hc,P,fun i hi => ?_⟩
  exact Set.mem_iInter.mp ht (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (k+1))

end QuadraticSet

section WindowMin

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


def flatLoud : OrderedLoud where
  v _ := middle
  inside _ := by
    obtain ⟨ha,hb⟩ := radial_values
    constructor <;> linarith only [ha,hb,span_range]
  asc := fun _ _ _ => le_rfl

theorem flat_fee (i : ℕ) (ht : t∈Set.Icc weak strong) :
    pane flatLoud i t ≤ halfSpan^2 := by
  obtain ⟨ha,hb⟩ := radial_values
  have h₁ : -halfSpan≤middle-t := by linarith only [ht.2,hb]
  have h₂ : middle-t≤halfSpan := by linarith only [ht.1,ha]
  simp only [pane,expand_four,flatLoud]
  linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]

theorem flat_price (k : ℕ) : pricedWindows flatLoud k (halfSpan^2) :=
  fun i _ => ⟨flat_fee i (edge_inside _ _ _),flat_fee i (edge_inside _ _ _)⟩

theorem window_minimum (k : ℕ) :
    ∃ C,C≤1 ∧ (∃ A,pricedWindows A k C) ∧
      ∀ B D,pricedWindows B k D → C≤D := by
  have hi : halfSpan^2≤1 := by nlinarith only [span_range]
  have h : (locus k).Nonempty := ⟨_,to_locus (flat_price k) hi⟩
  obtain ⟨t,ht,hm⟩ := (compact_locus k).exists_isMinOn h
    (show ContinuousOn Prod.fst (locus k) from continuous_fst.continuousOn)
  obtain ⟨hc,hh⟩ := of_locus ht
  refine ⟨t.1,hc,hh,fun B D hp => ?_⟩
  rcases le_total D 1 with hd|hd
  · exact hm (to_locus hp hd)
  exact hc.trans hd

def leastLoud (k : ℕ) := Classical.choose (window_minimum k)

theorem least_loud (k : ℕ) :
    leastLoud k≤1 ∧ (∃ A,pricedWindows A k (leastLoud k)) ∧
      ∀ B D,pricedWindows B k D → leastLoud k≤D :=
  Classical.choose_spec (window_minimum k)

end WindowMin

section WindowLaw

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


variable {s online : Bool} {m b : ℕ}

theorem price_required (h : affordable online s m b (k+4) C) : leastLoud k≤C := by
  rcases le_total C 1 with hc|hc
  · obtain ⟨A,hA,_⟩ := ordered_lower hc h
    exact (least_loud k).2.2 _ _ hA
  exact (least_loud k).1.trans hc

theorem late_end (k : ℕ) (s : Bool) :
    affordable false s (sliceSize s k) (2*sliceSize s k) (k+4) (leastLoud k) := by
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  exact slice_terminal hA s

theorem late_slack (s : Bool) (hc : leastLoud k<C) :
    ∃ m,affordable true s m (2*sliceSize s k) (k+4) C := by
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  exact window_approach hA hc s

theorem late_exact (s : Bool) (k : ℕ) :
    (∃ m b,affordable true s m b (k+4) (leastLoud k)) ↔
    ∃ A,pricedWindows A k (leastLoud k) ∧ registeredEnds A k (leastLoud k) := by
  simpa only [true_implies] using ordered_iff (k:=k) true s (least_loud k).1

theorem late_pinch (k : ℕ) :
    windowFloor k≤leastLoud k ∧ leastLoud k≤windowRoof k := by
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  exact ⟨windows_pay hA,(least_loud k).2.2 _ _ (regular_windows k)⟩

theorem rate_pinch (k : ℕ) :
    6*halfSpan^2≤((k:ℝ)+4)^2*leastLoud k ∧
    ((k:ℝ)+4)^2*leastLoud k≤6*halfSpan^2*(1+3*(1/((k:ℝ)+1)))^2 := by
  have he : strong-weak=2*halfSpan := by linarith only [radial_values]
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (ordered_floor hA) (sq_nonneg _))
    rw [he]
    apply le_of_eq
    field_simp
    ring
  apply le_trans (mul_le_mul_of_nonneg_left (late_pinch k).2 (sq_nonneg _))
  rw [windowRoof,he]
  apply le_of_eq
  field_simp
  ring

theorem late_rate : Tendsto (fun k : ℕ => ((k:ℝ)+4)^2*leastLoud k)
    atTop (𝓝 (6*halfSpan^2)) := by
  have h := (tendsto_const_nhds (x:=6*halfSpan^2)).mul
    (((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(3:ℝ))).mul
    tendsto_one_div_add_atTop_nhds_zero_nat)).pow 2)
  simp only [mul_zero,add_zero,one_pow,mul_one] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (rate_pinch n).1) (fun n => (rate_pinch n).2)

end WindowLaw

section LoudApprox

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ} {u v a b : ℝ}


theorem catch_zero (j : ℕ) : roundedGate 0 j=0 := by simp [roundedGate]

theorem catch_one (j : ℕ) : roundedGate 1 j=1 := by
  have hh : ⌊(2:ℝ)^j⌋=(2:ℤ)^j := by exact_mod_cast Int.floor_intCast ((2:ℤ)^j)
  rw [roundedGate,mul_one,hh]
  push_cast
  exact div_self (by positivity)

theorem rounded_unit (hx : unitPt x) (j : ℕ) : unitPt (roundedGate x j) := by
  have hp : 0≤(2:ℝ)^j*x := mul_nonneg (by positivity) hx.1
  have hf := Int.floor_nonneg.mpr hp
  exact ⟨div_nonneg (by exact_mod_cast hf) (by positivity),
    (sub_nonneg.mp (rounded_distance x j).1).trans hx.2⟩

theorem less_gain (x t : ℝ) (n : ℕ) :
    alignment x t-alignment (roundedGate x n) t≤2*pix n := by
  have hi := intensity_pos t
  have hm : scaleAt t≤ intensity t := by nlinarith only [hi,intensity_sq t]
  have hl := mul_le_mul_of_nonneg_left hm (rounded_distance x n).1
  have hh := mul_le_mul_of_nonneg_right (rounded_distance x n).2 hi.le
  rw [alignment,alignment,←sub_div,div_le_iff₀ hi]
  rw [scale_line x,scale_line (roundedGate _ _)]
  linarith only [hl,hh]

theorem outcome_shift (hx : unitPt x) (n : ℕ) (t : ℝ) (e z y : Bool) (hu : u∈Set.Icc weak strong) :
    squareFee (roundedGate x n) e axis z (aimAt e z (ripple t)) y (promised z u y)≤
      squareFee x e axis z (aimAt e z (ripple t)) y (promised z u y)+24*pix n := by
  have hr := (scale_range (rounded_unit hx n)).1
  have hl : scaleAt (roundedGate x n)≤scaleAt x := by
    rw [scale_line,scale_line]
    linarith only [(rounded_distance x n).1]
  have hv := pow_le_pow_left₀ (show 0≤scaleAt (roundedGate x n) by
    linarith only [hr]) hl 2
  have hp := mul_le_mul_of_nonneg_left (less_gain x t n)
    (show 0≤u by linarith only [hu.1,window_bounds])
  have hh := mul_le_mul_of_nonneg_right (hu.2.trans window_bounds.2.2.le) (pix_pos n).le
  simp only [squareFee,alignment_exact,promised]
  linarith only [hv,hp,hh,
    congrArg (fun a : ℝ => u*a*alignment x t) (sg_sq y),
    congrArg (fun a : ℝ => u*a*alignment (roundedGate x n) t) (sg_sq y)]

theorem window_shift (A : OrderedLoud) (e : Bool) (i n : ℕ) (t : ℝ) (hx : unitPt x) :
    gap (roundedGate x n) e (windowTest A e i t)≤
      gap x e (windowTest A e i t)+24*pix n := by
  have hh (z y : Bool) := outcome_shift hx n t e z y (A.inside (pick i (z,y)))
  simp only [gap,fair,chargeZ,windowTest]
  linarith only [hh true true,hh true false,hh false true,hh false false]

end LoudApprox

section WindowWriter

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ} {u v a b : ℝ}


theorem foot_in (A : OrderedLoud) (p : Slice k) : unitPt (foot A p) :=
  cut_in (strand_inside (cut_asc A k (show p.1.val≤p.1.val+1 by omega)) p.2.isLt.le)

theorem head_in (A : OrderedLoud) (p : Slice k) : unitPt (headPt A p) :=
  cut_in (strand_inside (cut_asc A k (show p.1.val≤p.1.val+1 by omega)) p.2.isLt)

theorem shifted_pays (h : pricedWindows A k C) (n : ℕ) :
    acceptsSlice A k (fun x => roundedGate x n) (C+24*pix n) := by
  have hh := (slice_unchanged h).2.2
  refine ⟨catch_zero n,catch_one n,?_⟩
  intro p e
  obtain ⟨ha,hb⟩ := hh p e
  exact ⟨(window_shift A e _ n _ (foot_in A p)).trans (add_le_add_left ha _),
    (window_shift A e _ n _ (head_in A p)).trans (add_le_add_left hb _)⟩

def traceCuts (A : OrderedLoud) (k n : ℕ) :=
  gateCloud ((Finset.univ : Finset (Slice k)).image (headPt A)) n

theorem trace_bound (A : OrderedLoud) (k n : ℕ) :
    (traceCuts A k n).card≤(k+1)*16*n := by
  apply (cloud_bound _ n).trans
  refine Nat.mul_le_mul_right _ ?_
  apply Finset.card_image_le.trans
  simp [Slice]

theorem trace_covers (A : OrderedLoud) (k n : ℕ) :
    captures A k (fun x => roundedGate x n) (traceCuts A k n) := by
  intro p hp hu
  have hi := head_in A p
  rcases hi.2.eq_or_lt with he|he
  · simp only [he,catch_one] at hu
    exact (lt_irrefl _ hu).elim
  have hh := Finset.mem_insert.mp (rounded_included hi.1 he n)
  have hg := hh.resolve_left hp.ne'
  exact Finset.mem_biUnion.mpr ⟨headPt A p,Finset.mem_image.mpr
    ⟨p,Finset.mem_univ p,rfl⟩,hg⟩

theorem exact_to_stream (h : pricedWindows A k C) (s : Bool) (n : ℕ) :
    affordable true s (copies s ((k+1)*16*n+1)) (2*sliceSize s k) (k+4) (C+24*pix n) := by
  have ha := slice_online (shifted_pays h n) (cloud_inside _ _) (cloud_forward _ _)
    (trace_covers A k n) s
  refine lift_cost ha ?_ le_rfl le_rfl le_rfl
  have ht := trace_bound A k n
  unfold traceCuts at ht
  unfold copies
  split <;> omega

theorem late_online (k n : ℕ) (s : Bool) :
    affordable true s (copies s ((k+1)*16*n+1)) (2*sliceSize s k) (k+4)
      (leastLoud k+24*pix n) := by
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  exact exact_to_stream hA s n

end WindowWriter

end Feedback

#print axioms Feedback.cubic_tangent
#print axioms Feedback.cubic_reverse
#print axioms Feedback.roll_first
#print axioms Feedback.roll_last
#print axioms Feedback.roll_seam
#print axioms Feedback.roll_formula
#print axioms Feedback.roll_interval
#print axioms Feedback.roll_prefix
#print axioms Feedback.roll_sum
#print axioms Feedback.windows_pay
#print axioms Feedback.ordered_floor
#print axioms Feedback.loud_pitch_pos
#print axioms Feedback.regular_right
#print axioms Feedback.regular_pick
#print axioms Feedback.regular_window
#print axioms Feedback.regular_bound
#print axioms Feedback.regular_windows
#print axioms Feedback.gate_continuous
#print axioms Feedback.q_continuous
#print axioms Feedback.compact_locus
#print axioms Feedback.to_locus
#print axioms Feedback.of_locus
#print axioms Feedback.flat_fee
#print axioms Feedback.flat_price
#print axioms Feedback.window_minimum
#print axioms Feedback.least_loud
#print axioms Feedback.price_required
#print axioms Feedback.late_end
#print axioms Feedback.late_slack
#print axioms Feedback.late_exact
#print axioms Feedback.late_pinch
#print axioms Feedback.rate_pinch
#print axioms Feedback.late_rate
#print axioms Feedback.catch_zero
#print axioms Feedback.catch_one
#print axioms Feedback.rounded_unit
#print axioms Feedback.less_gain
#print axioms Feedback.outcome_shift
#print axioms Feedback.window_shift
#print axioms Feedback.foot_in
#print axioms Feedback.head_in
#print axioms Feedback.shifted_pays
#print axioms Feedback.trace_bound
#print axioms Feedback.trace_covers
#print axioms Feedback.exact_to_stream
#print axioms Feedback.late_online
