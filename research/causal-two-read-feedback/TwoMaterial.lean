import TwoAnyPrecision

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section LateAnti

variable {M K L : Type} {D : SDevice M K L} {A : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m : ℕ}

def leftPad (A : OrderedLoud) : OrderedLoud where
  v n := if n=0 then weak else A.v (n-1)
  inside n := by
    split
    · exact ⟨le_rfl,window_bounds.2.1.le⟩
    exact A.inside _
  asc := by
    intro i j h
    dsimp only
    split_ifs
    · exact le_rfl
    · exact (A.inside _).1
    · omega
    exact A.asc (by omega)

def rightPad (A : OrderedLoud) (k : ℕ) : OrderedLoud where
  v n := if n<k+4 then A.v n else strong
  inside n := by
    split
    · exact A.inside _
    exact ⟨window_bounds.2.1.le,le_rfl⟩
  asc := by
    intro i j h
    dsimp only
    split_ifs
    · exact A.asc h
    · exact (A.inside _).2
    · omega
    exact le_rfl

def leftList (H : ListsLoud D A k) : ListsLoud D (leftPad A) (k+1) where
  mark l := H.mark l+1
  exactAt l := by simpa [leftPad] using H.exactAt l
  distinct := by
    intro a b h
    exact H.distinct (Nat.add_right_cancel h)
  within l := by have := H.within l;omega

def rightList (H : ListsLoud D A k) : ListsLoud D (rightPad A k) (k+1) where
  mark := H.mark
  exactAt l := by simpa [rightPad,H.within l] using H.exactAt l
  distinct := H.distinct
  within l := by have := H.within l;omega

theorem pads_differ (A : OrderedLoud) (k : ℕ)
    (h : ∀ j,j≤k+1+3 → (leftPad A).v j=(rightPad A k).v j) : False := by
  have hh (j : ℕ) (hj : j<k+4) : A.v j=weak := by
    induction j with
    | zero => simpa [leftPad,rightPad] using (h 0 (by omega)).symm
    | succ j ih =>
      simpa [leftPad,rightPad,hj,ih (by omega)] using (h (j+1) (by omega)).symm
  have ht := h (k+4) (by omega)
  have he : weak=strong := by
    simpa [leftPad,rightPad,hh (k+3) (by omega)] using ht
  exact window_bounds.2.1.ne he

theorem loud_decreases : StrictAnti leastLoud := by
  apply strictAnti_nat_of_succ_lt
  intro k
  obtain ⟨M,K,L,_,_,_,D,_,_,hl,hd⟩ := late_end k false
  obtain ⟨I,hi,_,hp⟩ := raw_envelope hd
  obtain ⟨A,⟨H⟩⟩ := sorted_loud D hl
  have ha := necessary_windows (leftList H) hi hp (least_loud k).1
  have hb := necessary_windows (rightList H) hi hp (least_loud k).1
  apply lt_of_le_of_ne ((least_loud (k+1)).2.2 _ _ ha)
  intro he
  rw [←he] at ha hb
  exact pads_differ A k (loud_unique ha hb)

end LateAnti

section LateInterior

variable {M K L : Type} {D : SDevice M K L} {A : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m : ℕ}

theorem paid_last [Finite M] [Fintype L] (h : squareServes online s (leastLoud k) D) :
    k+4≤Fintype.card L := by
  obtain ⟨I,hi,_,hp⟩ := raw_envelope h
  cases k with
  | zero =>
    obtain ⟨_,_,hu⟩ := take_corners hi hp (Or.inr rfl) (least_loud 0).1
    have hh := Fintype.card_le_of_injective _ (key_injective hu.1)
    rw [key_card] at hh
    exact hh
  | succ k =>
    by_contra! hl
    obtain ⟨A,⟨H⟩⟩ := sorted_loud D (show Fintype.card L≤k+4 by omega)
    have hh := necessary_windows H hi hp (least_loud (k+1)).1
    exact (not_le.mpr (loud_decreases (show k<k+1 by omega)))
      ((least_loud k).2.2 _ _ hh)

theorem middle_test (h : pricedWindows A k (leastLoud k)) :
    ∃ i,i≤k ∧ pane A i middle≤leastLoud k := by
  obtain ⟨i,hi,hl,hr⟩ := adjacent_interval (edgeAt A k) (k+1)
    (show edgeAt A k 0≤middle from center_inside.1.le)
    (show middle<edgeAt A k (k+1) by rw [edge_last];exact center_inside.2)
  have hh := h i (by omega)
  have hs := pane_slack hh.1 hh.2 (show middle∈Set.Icc (edgeAt A k i)
    (edgeAt A k (i+1)) from ⟨hl,hr.le⟩)
  exact ⟨i,by omega,(le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le))).trans hs⟩

theorem has_interior (h : pricedWindows A k (leastLoud k)) :
    ∃ j,j≤k+3 ∧ weak<A.v j ∧ A.v j<strong := by
  by_cases hz : k=0
  · subst k
    have hf : pricedWindows flatLoud 0 (leastLoud 0) := by rw [four_exact];exact flat_price _
    refine ⟨0,by omega,?_⟩
    rw [loud_unique h hf 0 (by omega)]
    exact center_inside
  obtain ⟨i,hi,hh⟩ := middle_test h
  have hc := loud_decreases (show 0<k by omega)
  rw [four_exact] at hc
  by_contra! he
  have hu (j) (hj : j≤k+3) : (A.v j-middle)^2=halfSpan^2 := by
    rcases (A.inside j).1.eq_or_lt with hl|hl
    · rw [←hl,radial_values.1]
      ring
    rw [le_antisymm (A.inside j).2 (he j hj hl),radial_values.2]
    ring
  rw [pane,expand_four,hu i (by omega),hu (i+1) (by omega),
    hu (i+2) (by omega),hu (i+3) (by omega)] at hh
  linarith only [hh,hc]

theorem marked_interior [Fintype L] (H : ListsLoud D A k) (hl : Fintype.card L=k+4)
    (hm : m≤k+3) (h₁ : weak<A.v m) (h₂ : A.v m<strong) :
    ∃ l,loud D l=A.v m := by
  let f : L → Fin (k+4) := fun l => ⟨H.mark l,H.within l⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ h => H.distinct (congrArg Fin.val h),hl.trans (Fintype.card_fin _).symm⟩
  obtain ⟨l,he⟩ := hf.2 ⟨m,by omega⟩
  have hv : H.mark l=m := congrArg Fin.val he
  have hu := H.exactAt l
  rw [hv] at hu
  unfold shut at hu
  refine ⟨l,?_⟩
  by_cases hw : loud D l≤weak
  · rw [max_eq_left hw,min_eq_right window_bounds.2.1.le] at hu
    exact False.elim (h₁.ne hu.symm)
  rw [max_eq_right (le_of_not_ge hw)] at hu
  rcases le_total (loud D l) strong with hx|hx
  · rwa [min_eq_right hx,eq_comm] at hu
  rw [min_eq_left hx] at hu
  exact False.elim (h₂.ne hu)

end LateInterior

section LateIrrational

variable {M K L : Type} {D : SDevice M K L} {A : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m : ℕ}

theorem irrational_sum (q : ℚ) : (q:ℝ)≠weak+strong := by
  intro h
  let r : ℚ := (q^2-52)/16
  have hu : (r:ℝ)^2=10 := by
    have he : (r:ℝ)=weak*strong/8 := by
      unfold r
      push_cast
      rw [h]
      linarith only [weak_sq,strong_sq]
    rw [he,div_pow,mul_pow,weak_sq,strong_sq]
    norm_num
  have hf : ((r.num:ℝ)/r.den)^2=10 := by
    have hh : (r.num:ℝ)/r.den=(r:ℝ) := by exact_mod_cast Rat.num_div_den r
    rw [hh,hu]
  have hd : 0<(r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [div_pow,div_eq_iff (by positivity)] at hf
  exact ten_nonsquare r.den r.den_pos r.num (by exact_mod_cast hf)

theorem mirror_pair [Finite M] [Fintype L] (hl : Fintype.card L≤k+4)
    (h : squareServes online s (leastLoud k) D) :
    ∃ l r,weak<loud D l ∧ loud D l<strong ∧ loud D l+loud D r=weak+strong := by
  obtain ⟨I,hi,_,hp⟩ := raw_envelope h
  obtain ⟨A,⟨H⟩⟩ := sorted_loud D hl
  have hh := necessary_windows H hi hp (least_loud k).1
  have hv := le_antisymm hl (paid_last h)
  obtain ⟨j,hj,ha,hb⟩ := has_interior hh
  have he := loud_symmetry hh j hj
  obtain ⟨l,ht⟩ := marked_interior H hv hj ha hb
  obtain ⟨r,hs⟩ := marked_interior H hv (show k+3-j≤k+3 by omega)
    (by linarith only [he,hb]) (by linarith only [he,ha])
  refine ⟨l,r,?_⟩
  rw [ht,hs]
  exact ⟨ha,hb,he⟩

theorem irrational_reply [Finite M] [Fintype L] (hl : Fintype.card L≤k+4)
    (h : squareServes online s (leastLoud k) D) :
    ∃ l,∀ q : ℚ,(q:ℝ)≠(D.answer l).2 := by
  obtain ⟨l,r,_,_,he⟩ := mirror_pair hl h
  by_contra! hn
  obtain ⟨q,hq⟩ := hn l
  obtain ⟨t,ht⟩ := hn r
  apply irrational_sum (|q|+|t|)
  rw [Rat.cast_add,Rat.cast_abs,Rat.cast_abs,hq,ht]
  exact he

theorem grid_misses (online s : Bool) (a b k n : ℕ) :
    ¬gridAffordable online s a b (k+4) n (leastLoud k) := by
  rintro ⟨M,K,L,_,_,_,D,_,_,hl,ht,h⟩
  obtain ⟨l,he⟩ := irrational_reply hl h
  obtain ⟨_,y,hy⟩ := ht.1.2.2 l
  exact he y (congrArg Prod.snd hy.symm)

end LateIrrational

section LateMiddle

variable {M K L : Type} {D : SDevice M K L} {A B : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m n p : ℕ} {g t C : ℝ}

theorem central_amplitude (h : pricedWindows A k (leastLoud k)) :
    ∃ j,j≤k+3 ∧ weak+1/16≤A.v j ∧ A.v j≤strong-1/16 := by
  by_cases hz : k=0
  · subst k
    have hf : pricedWindows flatLoud 0 (leastLoud 0) := by rw [four_exact];exact flat_price _
    refine ⟨0,by omega,?_⟩
    rw [loud_unique h hf 0 (by omega)]
    simp only [flatLoud]
    constructor <;> linarith only [radial_values,span_range]
  obtain ⟨i,hi,hh⟩ := middle_test h
  have hc := loud_decreases.antitone (show 1≤k by omega)
  rw [five_exact,fiveCost] at hc
  by_contra! he
  have hu (j) (hj : j≤k+3) : (7/8*halfSpan)^2≤(A.v j-middle)^2 := by
    by_cases hl : weak+1/16≤A.v j
    · have hv : 7/8*halfSpan≤A.v j-middle := by
        linarith only [he j hj hl,radial_values.2,span_range]
      exact pow_le_pow_left₀ (by linarith only [span_range]) hv _
    have hv : 7/8*halfSpan≤middle-A.v j := by
      linarith only [hl,radial_values.1,span_range]
    rw [←neg_sq (A.v j-middle),neg_sub]
    exact pow_le_pow_left₀ (by linarith only [span_range]) hv _
  rw [pane,expand_four] at hh
  have ht : 0<halfSpan := by linarith only [span_range]
  linarith only [hh,hc,hu i (by omega),hu (i+1) (by omega),hu (i+2) (by omega),
    hu (i+3) (by omega),sq_pos_of_pos ht]

theorem mirror_almost [Fintype L] (hl : Fintype.card L=k+4) (H : ListsLoud D A k)
    (hp : pricedWindows A k (nearPrice k g)) (hg : 0<g)
    (hu : 40*((k:ℝ)+4)*g≤1/16) :
    ∃ l r,weak<loud D l ∧ loud D l<strong ∧ weak<loud D r ∧ loud D r<strong ∧
      |loud D l+loud D r-(weak+strong)|≤40*((k:ℝ)+4)*g := by
  have hh : g≤1 := by
    linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hg.le]
  obtain ⟨B,hB⟩ := (least_loud k).2.1
  obtain ⟨j,hj,ha,hb⟩ := central_amplitude hB
  have hs := loud_symmetry hB j hj
  have hc (m : ℕ) (hm : m≤k+3) :
      |A.v m-B.v m|≤20*((k:ℝ)+4)*g := by
    refine (loud_close hp (best_near hB g) hg (by nlinarith) m hm).trans ?_
    have ht : (m:ℝ)+1≤(k:ℝ)+4 := by exact_mod_cast (show m+1≤k+4 by omega)
    linarith only [mul_le_mul_of_nonneg_right ht hg.le]
  have hj' : k+3-j≤k+3 := by omega
  have h₁ := abs_le.mp (hc j hj)
  have h₂ := abs_le.mp (hc (k+3-j) hj')
  have ha' : weak<A.v j := by linarith only [ha,h₁,hu]
  have hb' : A.v j<strong := by linarith only [hb,h₁,hu]
  have hu' : weak<A.v (k+3-j) := by linarith only [hb,h₂,hu,hs]
  have hv' : A.v (k+3-j)<strong := by linarith only [ha,h₂,hu,hs]
  obtain ⟨l,he⟩ := marked_interior H hl hj ha' hb'
  obtain ⟨r,hf⟩ := marked_interior H hl hj' hu' hv'
  refine ⟨l,r,?_⟩
  rw [he,hf]
  refine ⟨ha',hb',hu',hv',abs_le.mpr ?_⟩
  constructor <;> linarith only [h₁,h₂,hs]

end LateMiddle

section LateQuartic

variable {M K L : Type} {D : SDevice M K L} {A B : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m n p : ℕ} {g t C : ℝ}

def sumQuartic (x : ℝ) := (x^2-52)^2-2560

theorem sum_coef (hn : 0<n) (z : ℤ) :
    1≤ |sumQuartic ((z:ℝ)/n)| *(n:ℝ)^4 := by
  let p := (z^2-52*(n:ℤ)^2)^2-2560*(n:ℤ)^4
  have hp : p≠0 := by
    intro he
    apply ten_nonsquare (16*n^2) (by positivity) (z^2-52*(n:ℤ)^2)
    push_cast
    unfold p at he
    linarith only [he]
  have ha : sumQuartic ((z:ℝ)/n)*(n:ℝ)^4=(p:ℝ) := by
    unfold p sumQuartic
    push_cast
    field_simp
  have ht : (1:ℝ)≤ |(p:ℝ)| := by exact_mod_cast Int.one_le_abs hp
  rwa [←ha,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)^4)] at ht

theorem sum_root : sumQuartic (weak+strong)=0 := by
  rw [sumQuartic,show (weak+strong)^2-52=2*weak*strong by linarith only [weak_sq,strong_sq],
    mul_pow,mul_pow,weak_sq,strong_sq]
  norm_num

theorem sum_lipschitz (ht : 8<t) (hu : t<12) :
    |sumQuartic t|≤2^15 * |t-(weak+strong)| := by
  have he : sumQuartic t=(t+ (weak+strong))*(t^2+(weak+strong)^2-104)*
      (t-(weak+strong)) := by
    have h := sum_root
    unfold sumQuartic at *
    linarith only [h]
  have ha : |t+(weak+strong)|≤32 := by
    apply abs_le.mpr;constructor <;> linarith only [window_bounds,ht,hu]
  have hb : |t^2+(weak+strong)^2-104|≤1024 := by
    have hx : weak+strong≤12 := by linarith only [window_bounds]
    have hy : 0≤weak+strong := by linarith only [window_bounds]
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg t,sq_nonneg (weak+strong)]
    linarith only [pow_le_pow_left₀ (show 0≤t by linarith only [ht]) hu.le 2,
      pow_le_pow_left₀ hy hx 2]
  rw [he,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)) (abs_nonneg _)

theorem sum_away (ht : 8<t) (hu : t<12) (hn : 0<n) (h : n≤2^p)
    (z : ℤ) (he : t=(z:ℝ)/n) : pix (4*p+15)≤ |t-(weak+strong)| := by
  have hx := sum_coef hn z
  rw [←he] at hx
  have hy : (n:ℝ)≤2^p := by exact_mod_cast h
  have hs := mul_le_mul (sum_lipschitz ht hu) (pow_le_pow_left₀ (by positivity) hy 4)
    (by positivity) (by positivity)
  rw [pix,div_le_iff₀ (by positivity),pow_add,mul_comm 4 p,pow_mul]
  linarith only [hx,hs]

end LateQuartic

section ReportGuard

variable {M K L : Type} {D : SDevice M K L} {A B : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m n p : ℕ} {g t C : ℝ}

def reportGuard (k p : ℕ) := pix (4*p+15)/(128*((k:ℝ)+4))

def reportDepth (k p : ℕ) := 8*p+45+4*Nat.clog 2 (k+4)

theorem report_guard (k p : ℕ) :
    0<reportGuard k p ∧ 40*((k:ℝ)+4)*reportGuard k p<pix (4*p+15) ∧
    40*((k:ℝ)+4)*reportGuard k p≤1/16 := by
  have hh := pix_pos (4*p+15)
  have ht : pix (4*p+15)≤1/16 :=
    (pix_le (show 4≤4*p+15 by omega)).trans (by norm_num [pix])
  have hu : 40*((k:ℝ)+4)*reportGuard k p<pix (4*p+15) := by
    unfold reportGuard
    field_simp
    norm_num
  exact ⟨by unfold reportGuard;positivity,hu,hu.le.trans ht⟩

theorem report_budget (k p : ℕ) :
    leastLoud k+pix (reportDepth k p)≤nearPrice k (reportGuard k p) := by
  unfold nearPrice
  apply add_le_add_right
  have h : (k:ℝ)+4≤2^Nat.clog 2 (k+4) := by
    exact_mod_cast Nat.le_pow_clog (show 1<2 by decide) (k+4)
  have h₁ := pow_le_pow_left₀ (by positivity) h 4
  have h₂ := mul_le_mul_of_nonneg_left h₁ (loud_band k).1.le
  have h₃ := mul_le_mul_of_nonneg_left (guard_lower k) (show 0≤((k:ℝ)+4)^2 from sq_nonneg _)
  have h₄ : ((k:ℝ)+4)^2 ≤ (2^Nat.clog 2 (k+4))^4*leastLoud k := by
    linarith only [h₂,h₃]
  rw [pix,reportDepth,show 8*p+45+4*Nat.clog 2 (k+4)=
    (4*p+15)*2+15+Nat.clog 2 (k+4)*4 by omega,pow_add,pow_add,pow_mul,pow_mul,
    reportGuard,pix]
  field_simp
  linarith only [h₄]

def pairedSize (D : SDevice M K L) (p : ℕ) :=
  ∀ l r,∃ (n : ℕ) (z : ℤ),0<n ∧ n≤2^p ∧ loud D l+loud D r=(z:ℝ)/n

theorem paid_reports [Finite M] [Fintype L] (hl : Fintype.card L=k+4)
    (hd : pairedSize D p) (h : squareServes online s C D) :
    leastLoud k+pix (reportDepth k p)<C := by
  by_contra! hc
  obtain ⟨I,hi,_,hp⟩ := raw_envelope h
  obtain ⟨A,⟨H⟩⟩ := sorted_loud D hl.le
  obtain ⟨hg,hr,hu⟩ := report_guard k p
  have hx := hc.trans (report_budget k p)
  have hh : C≤1 := by
    have hf : reportGuard k p≤1 := by
      linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hg.le]
    exact hx.trans (near_one k (by nlinarith))
  have hw := necessary_windows H hi hp hh
  have ha : pricedWindows A k (nearPrice k (reportGuard k p)) :=
    fun i h₁ => ⟨(hw i h₁).1.trans hx,(hw i h₁).2.trans hx⟩
  obtain ⟨l,r,h₁,h₂,h₃,h₄,he⟩ := mirror_almost hl H ha hg hu
  obtain ⟨n,z,hn,ht,hz⟩ := hd l r
  exact (not_le.mpr (he.trans_lt hr)) (sum_away
    (by linarith only [h₁,h₃,window_bounds]) (by linarith only [h₂,h₄,window_bounds]) hn ht z hz)

end ReportGuard

section HardwarePrice

variable {M K L : Type} {D : SDevice M K L} {A B : OrderedLoud}
    {I : Panel M} {s online : Bool} {k m n p : ℕ} {g t C : ℝ}

theorem hardware_price [Finite M] [Fintype L] (hl : Fintype.card L≤k+4)
    (hd : pairedSize D p) (h : squareServes online s C D) :
    leastLoud k+pix (reportDepth k p)<C := by
  by_cases hc : C≤1
  · obtain ⟨I,hi,_,hp⟩ := raw_envelope h
    obtain ⟨_,_,hu⟩ := take_corners hi hp (Or.inr rfl) hc
    have hh := Fintype.card_le_of_injective _ (key_injective hu.1)
    rw [key_card] at hh
    let r := Fintype.card L-4
    have hr : Fintype.card L=r+4 := by unfold r;omega
    have ht := paid_reports hr hd h
    have hm := loud_decreases.antitone (show r≤k by omega)
    have hj := Nat.clog_mono_right 2 (show r+4≤k+4 by omega)
    have hw : reportDepth r p≤reportDepth k p := by unfold reportDepth;omega
    exact (add_le_add hm (pix_le hw)).trans_lt ht
  have hh : pix (reportDepth k p)≤1/2 :=
    (pix_le (show 1≤reportDepth k p by unfold reportDepth;omega)).trans (by norm_num [pix])
  linarith only [hc,hh,(loud_band k).2]

theorem grid_pair (ht : smallTables D p) : pairedSize D p := by
  intro l r
  obtain ⟨a,_,ha⟩ := (ht.2 l).2
  obtain ⟨b,_,hb⟩ := (ht.2 r).2
  refine ⟨2^p,|a|+|b|,by positivity,le_rfl,?_⟩
  rw [loud,loud,ha,hb,abs_div,abs_div,abs_of_pos (show 0<(2:ℝ)^p by positivity)]
  push_cast
  rw [add_div]

theorem grid_required {a b : ℕ} (h : gridAffordable online s a b (k+4) p C) :
    leastLoud k+pix (reportDepth k p)<C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hl,ht,hh⟩ := h
  exact hardware_price hl (grid_pair ht) hh

theorem grid_depth {a b : ℕ} (h : gridAffordable online s a b (k+4) p
    (leastLoud k+pix n)) :
    n<8*p+45+4*Nat.clog 2 (k+4) := by
  by_contra! hn
  exact (not_le.mpr (grid_required h)) (add_le_add_right (pix_le hn) _)

def boundedRational (D : SDevice M K L) (p : ℕ) :=
  ∀ l,∃ (n : ℕ) (z : ℤ),0<n ∧ n≤2^p ∧ (D.answer l).2=(z:ℝ)/n

theorem rational_pair (ht : boundedRational D p) : pairedSize D (2*p) := by
  intro l r
  obtain ⟨a,x,h₁,h₂,ha⟩ := ht l
  obtain ⟨b,y,h₃,h₄,hb⟩ := ht r
  refine ⟨a*b,|x| *b+|y| *a,by positivity,?_,?_⟩
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul h₂ h₄
  rw [loud,loud,ha,hb,abs_div,abs_div,abs_of_pos (show 0<(a:ℝ) by positivity),
    abs_of_pos (show 0<(b:ℝ) by positivity)]
  push_cast
  field_simp

theorem rational_required [Finite M] [Fintype L] (hl : Fintype.card L≤k+4)
    (hd : boundedRational D p) (h : squareServes online s C D) :
    leastLoud k+pix (16*p+45+4*Nat.clog 2 (k+4))<C := by
  have hh := hardware_price hl (rational_pair hd) h
  simpa only [reportDepth,show 8*(2*p)=16*p by omega] using hh

end HardwarePrice

end Feedback

#print axioms Feedback.pads_differ
#print axioms Feedback.loud_decreases
#print axioms Feedback.paid_last
#print axioms Feedback.middle_test
#print axioms Feedback.has_interior
#print axioms Feedback.marked_interior
#print axioms Feedback.irrational_sum
#print axioms Feedback.mirror_pair
#print axioms Feedback.irrational_reply
#print axioms Feedback.grid_misses
#print axioms Feedback.central_amplitude
#print axioms Feedback.mirror_almost
#print axioms Feedback.sum_coef
#print axioms Feedback.sum_root
#print axioms Feedback.sum_lipschitz
#print axioms Feedback.sum_away
#print axioms Feedback.report_guard
#print axioms Feedback.report_budget
#print axioms Feedback.paid_reports
#print axioms Feedback.hardware_price
#print axioms Feedback.grid_pair
#print axioms Feedback.grid_required
#print axioms Feedback.grid_depth
#print axioms Feedback.rational_pair
#print axioms Feedback.rational_required
