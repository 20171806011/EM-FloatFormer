import TwoLittle

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section BlendFee

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

def blend (A B : OrderedLoud) (hu : u∈Set.Icc (0:ℝ) 1) : OrderedLoud where
  v j := (1-u)*A.v j+u*B.v j
  inside j := by
    have hh := sub_nonneg.mpr hu.2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (A.inside j).1 hh,
        mul_le_mul_of_nonneg_left (B.inside j).1 hu.1]
    linarith only [mul_le_mul_of_nonneg_left (A.inside j).2 hh,
      mul_le_mul_of_nonneg_left (B.inside j).2 hu.1]
  asc := fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (A.asc h) (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left (B.asc h) hu.1)

def feeAt (A : OrderedLoud) (k i j : ℕ) := pane A i (edgeAt A k j)

theorem fee_iff (A : OrderedLoud) (k : ℕ) (C : ℝ) :
    pricedWindows A k C ↔ ∀ i j,i≤k → i≤j → j≤ i+1 → feeAt A k i j≤C := by
  constructor
  · intro h i j hi hl hr
    rcases show j=i ∨ j=i+1 by omega with rfl|rfl
    · exact (h j hi).1
    exact (h i hi).2
  intro h i hi
  exact ⟨h i i hi le_rfl (by omega),h i (i+1) hi (by omega) le_rfl⟩

theorem blend_edge (A B : OrderedLoud) (hu : u∈Set.Icc (0:ℝ) 1) (k j : ℕ) :
    edgeAt (blend A B hu) k j=(1-u)*edgeAt A k j+u*edgeAt B k j := by
  unfold edgeAt
  split_ifs
  · ring
  · simp only [seamAt,blend]
    ring
  ring

theorem blend_fee (A B : OrderedLoud) (hu : u∈Set.Icc (0:ℝ) 1) (k i j : ℕ) :
    feeAt (blend A B hu) k i j ≤ (1-u)*feeAt A k i j+u*feeAt B k i j := by
  unfold feeAt pane
  rw [blend_edge]
  simp only [←mul_div_assoc,Finset.mul_sum,←add_div,←Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun l _ => ?_
  change ((1-u)*A.v l+u*B.v l-_)^2≤_
  linarith only [mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (sq_nonneg ((A.v l-edgeAt A k j)-(B.v l-edgeAt B k j)))]

theorem fee_range (A : OrderedLoud) (k i j : ℕ) :
    0≤feeAt A k i j ∧ feeAt A k i j≤4 := by
  have h (l : ℕ) : (A.v l-edgeAt A k j)^2≤4 := by
    have ha : -2≤A.v l-edgeAt A k j := by
      linarith only [(A.inside l).1,(edge_inside A k j).2,window_bounds]
    have hb : A.v l-edgeAt A k j≤2 := by
      linarith only [(A.inside l).2,(edge_inside A k j).1,window_bounds]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  simp only [feeAt,pane,expand_four]
  exact ⟨by positivity,by linarith only [h i,h (i+1),h (i+2),h (i+3)]⟩

theorem loud_band (k : ℕ) : 0<leastLoud k ∧ leastLoud k<1/2 := by
  obtain ⟨A,h⟩ := (least_loud k).2.1
  have h₀ : 0<strong-weak := sub_pos.mpr window_bounds.2.1
  refine ⟨lt_of_lt_of_le (by positivity) (ordered_floor h),?_⟩
  have hu := (least_loud k).2.2 _ _ (flat_price k)
  nlinarith only [hu,span_range]

end BlendFee

section SplitFee

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

def stepLoud (m : ℕ) : OrderedLoud where
  v j := if j<m then weak else strong
  inside j := by split <;> constructor <;> first | exact window_bounds.2.1.le | exact le_rfl
  asc := by
    intro i j h
    dsimp only
    split_ifs <;> first | exact window_bounds.2.1.le | exact le_rfl | omega

def bridges (k m j : ℕ) := j≤m ∧ (m≤j+3 ∨ k<j)

theorem split_free (hl : i≤j) (hr : j≤ i+1) (he : ¬bridges k m j) :
    feeAt (stepLoud m) k i j=0 := by
  unfold bridges at he
  by_cases h : j≤m
  · have ht : edgeAt (stepLoud m) k j=weak := by
      by_cases hj : j=0
      · rw [hj,edge_first]
      simp only [edgeAt,ite_eq_right hj,ite_eq_left (show j≤k by omega),seamAt,stepLoud,
        ite_eq_left (show j-1<m by omega),ite_eq_left (show j-1+4<m by omega)]
      ring
    rw [feeAt,ht,pane]
    rw [Finset.sum_eq_zero]
    · norm_num
    intro l h₁
    obtain ⟨_,_⟩ := Finset.mem_Ico.mp h₁
    simp [stepLoud,show l<m by omega]
  have ht : edgeAt (stepLoud m) k j=strong := by
    by_cases hj : j≤k
    · simp only [edgeAt,ite_eq_right (show j≠0 by omega),ite_eq_left hj,seamAt,stepLoud,
        ite_eq_right (show ¬j-1<m by omega),ite_eq_right (show ¬j-1+4<m by omega)]
      ring
    simp [edgeAt,hj,show j≠0 by omega]
  rw [feeAt,ht,pane]
  rw [Finset.sum_eq_zero]
  · norm_num
  intro l h₁
  obtain ⟨_,_⟩ := Finset.mem_Ico.mp h₁
  simp [stepLoud,show ¬l<m by omega]

def nearPrice (k : ℕ) (g : ℝ) := leastLoud k + leastLoud k*g^2/2

theorem split_contact (hg : 0<g) (hu : g^2≤1) (hp : pricedWindows A k (nearPrice k g))
    (m : ℕ) :
    ∃ i j,i≤k ∧ i≤j ∧ j≤ i+1 ∧ bridges k m j ∧ leastLoud k-5*g^2≤feeAt A k i j := by
  by_contra! hn
  have hb := loud_band k
  let D := blend A (stepLoud m) (show g^2∈Set.Icc (0:ℝ) 1 from ⟨sq_nonneg _,hu⟩)
  have hD : pricedWindows D k (leastLoud k-leastLoud k*g^2/2) := by
    apply (fee_iff _ _ _).2
    intro i j hi hl hr
    refine (blend_fee A (stepLoud m) _ k i j).trans ?_
    by_cases he : bridges k m j
    · have h₁ := hn i j hi hl hr he
      have h₂ := (fee_range A k i j).1
      have h₃ := (fee_range (stepLoud m) k i j).2
      linarith only [h₁,mul_nonneg (sq_nonneg g) h₂,
        mul_le_mul_of_nonneg_left h₃ (sq_nonneg g),
        mul_le_mul_of_nonneg_right hb.2.le (sq_nonneg g),sq_nonneg g]
    rw [split_free hl hr he,mul_zero,add_zero]
    have h₂ := mul_le_mul_of_nonneg_left ((fee_iff _ _ _).1 hp i j hi hl hr)
      (sub_nonneg.mpr hu)
    unfold nearPrice at h₂
    linarith only [h₂,mul_nonneg hb.1.le (sq_nonneg (g^2))]
  have h₁ := (least_loud k).2.2 _ _ hD
  linarith only [h₁,mul_pos hb.1 (sq_pos_of_pos hg)]

end SplitFee

section MidFee

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

def midLoud (A B : OrderedLoud) := blend A B (show (1:ℝ)/2∈Set.Icc (0:ℝ) 1 from
  ⟨by norm_num,by norm_num⟩)

theorem mid_ceiling (A B : OrderedLoud) (k i j : ℕ) :
    2*feeAt (midLoud A B) k i j ≤ feeAt A k i j+feeAt B k i j := by
  unfold midLoud
  linarith only [blend_fee A B
    (show (1:ℝ)/2∈Set.Icc (0:ℝ) 1 from ⟨by norm_num,by norm_num⟩) k i j]

theorem mid_cost (hA : pricedWindows A k C) (hB : pricedWindows B k C) :
    pricedWindows (midLoud A B) k C := by
  apply (fee_iff _ _ _).2
  intro i j hi hl hr
  linarith only [mid_ceiling A B k i j,(fee_iff _ _ _).1 hA i j hi hl hr,
    (fee_iff _ _ _).1 hB i j hi hl hr]

def feeResidual (A B : OrderedLoud) (k j l : ℕ) :=
  A.v l-B.v l-(edgeAt A k j-edgeAt B k j)

theorem mid_bill (A B : OrderedLoud) (k i j : ℕ) :
    ∑ l∈winset i,(feeResidual A B k j l)^2 =
    8*(feeAt A k i j+feeAt B k i j-2*feeAt (midLoud A B) k i j) := by
  simp only [midLoud,feeAt,pane,feeResidual,blend_edge,expand_four]
  simp only [blend]
  ring

theorem price_ceil (k : ℕ) (g : ℝ) : nearPrice k g≤leastLoud k+g^2 := by
  unfold nearPrice
  linarith only [mul_le_mul_of_nonneg_right (loud_band k).2.le (sq_nonneg g),sq_nonneg g]

theorem mid_residual (hA : pricedWindows A k (nearPrice k g))
    (hB : pricedWindows B k (nearPrice k g)) (hg : 0<g)
    (hi : i≤k) (hl : i≤j) (hr : j≤ i+1)
    (hp : leastLoud k-5*g^2≤feeAt (midLoud A B) k i j) (h₁ : i≤l) (h₂ : l≤ i+3) :
    |feeResidual A B k j l|≤10*g := by
  have h : (feeResidual A B k j l)^2≤∑ n∈winset i,(feeResidual A B k j n)^2 := by
    exact Finset.single_le_sum (f:=fun n => (feeResidual A B k j n)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_Ico.mpr ⟨h₁,by omega⟩)
  rw [mid_bill] at h
  have h₃ := (fee_iff _ _ _).1 hA i j hi hl hr
  have h₄ := (fee_iff _ _ _).1 hB i j hi hl hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h,h₃,h₄,hp,price_ceil k g,sq_nonneg g]

end MidFee

section SplitChain

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

theorem fee_neighbors (A : OrderedLoud) (hl : i≤j) (hr : j≤ i+1)
    (hj : 0<j) (h : j≤k) :
    feeAt A k (j-1) j=feeAt A k i j ∧ feeAt A k j j=feeAt A k i j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have ht : feeAt A k r (r+1)=feeAt A k (r+1) (r+1) :=
    neighbor_same A (show r<k from h)
  rcases show i=r ∨ i=r+1 by omega with rfl|rfl
  · exact ⟨rfl,ht.symm⟩
  exact ⟨ht,rfl⟩

theorem loud_close (hA : pricedWindows A k (nearPrice k g))
    (hB : pricedWindows B k (nearPrice k g)) (hg : 0<g) (hu : g^2≤1)
    (m : ℕ) (hm : m≤k+3) : |A.v m-B.v m|≤20*((m:ℝ)+1)*g := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨i,j,hi,hl,hr,hj,hp⟩ := split_contact hg hu (mid_cost hA hB) m
    unfold bridges at hj
    have hv : 10*g≤20*((m:ℝ)+1)*g := by
      linarith only [hg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hg.le]
    by_cases hz : j=0
    · subst j
      have hs := mid_residual hA hB hg hi hl hr hp (l:=m) (by omega) (by omega)
      simpa only [feeResidual,edge_first,sub_self,sub_zero] using hs.trans hv
    by_cases hz' : k<j
    · have ha : j=k+1 := by omega
      subst j
      have hs := mid_residual hA hB hg hi hl hr hp (l:=m) (by omega) (by omega)
      simpa only [feeResidual,edge_last,sub_self,sub_zero] using hs.trans hv
    obtain ⟨h₀,h₁⟩ := fee_neighbors (k:=k) (midLoud A B) hl hr (by omega) (by omega)
    have hx := mid_residual hA hB hg (i:=j-1) (j:=j) (by omega) (by omega) (by omega)
      (hp.trans_eq h₀.symm) (l:=j-1) le_rfl (by omega)
    have hy := mid_residual hA hB hg (i:=j) (by omega) le_rfl (by omega)
      (hp.trans_eq h₁.symm) (l:=m) (by omega) (by omega)
    have hw := ih (j-1) (by omega) (by omega)
    have ht : ((j-1:ℕ):ℝ)+1≤m := by
      exact_mod_cast (show j-1+1≤m by omega)
    unfold feeResidual at hx hy
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,abs_le.mp hw,
      mul_le_mul_of_nonneg_right ht hg.le]

theorem best_near (h : pricedWindows A k (leastLoud k)) (g : ℝ) :
    pricedWindows A k (nearPrice k g) := by
  have hh : leastLoud k≤nearPrice k g := by
    unfold nearPrice
    linarith only [mul_nonneg (loud_band k).1.le (sq_nonneg g)]
  exact fun n hn => ⟨(h n hn).1.trans hh,(h n hn).2.trans hh⟩

theorem loud_unique (hA : pricedWindows A k (leastLoud k))
    (hB : pricedWindows B k (leastLoud k)) (m : ℕ) (hm : m≤k+3) :
    A.v m=B.v m := by
  by_contra h
  let g := min (1:ℝ) (|A.v m-B.v m|/(40*((m:ℝ)+1)))
  have hh := abs_pos.mpr (sub_ne_zero.mpr h)
  have hg : 0<g := lt_min one_pos (by positivity)
  have hu : g≤1 := min_le_left _ _
  have he := loud_close (best_near hA g) (best_near hB g) hg (by nlinarith) m hm
  have hv := (le_div_iff₀ (show (0:ℝ)<40*((m:ℝ)+1) by positivity)).mp
    (show g≤_ from min_le_right _ _)
  linarith only [he,hv,hh]

end SplitChain

section TurnFee

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

def turnLoud (A : OrderedLoud) (k : ℕ) : OrderedLoud where
  v n := weak+strong-A.v (k+3-n)
  inside n := by
    constructor <;> linarith only [(A.inside (k+3-n)).1,(A.inside (k+3-n)).2]
  asc := by
    intro i j h
    exact sub_le_sub_left (A.asc (Nat.sub_le_sub_left h _)) _

theorem turn_edge (A : OrderedLoud) (hj : j≤k+1) :
    edgeAt (turnLoud A k) k j=weak+strong-edgeAt A k (k+1-j) := by
  by_cases hz : j=0
  · rw [hz,Nat.sub_zero,edge_first,edge_last]
    ring
  by_cases he : j=k+1
  · rw [he,Nat.sub_self,edge_last,edge_first]
    ring
  simp only [edgeAt,ite_eq_right hz,ite_eq_left (show j≤k by omega),
    ite_eq_right (show k+1-j≠0 by omega),ite_eq_left (show k+1-j≤k by omega),
    seamAt,turnLoud]
  rw [show k+3-(j-1)=k+1-j-1+4 by omega,show k+3-(j-1+4)=k+1-j-1 by omega]
  ring

theorem turn_fee (A : OrderedLoud) (hi : i≤k) (hj : j≤k+1) :
    feeAt (turnLoud A k) k i j=feeAt A k (k-i) (k+1-j) := by
  simp only [feeAt,pane,expand_four,turn_edge A hj]
  simp only [turnLoud]
  rw [show k+3-i=k-i+3 by omega,show k+3-(i+1)=k-i+2 by omega,
    show k+3-(i+2)=k-i+1 by omega,show k+3-(i+3)=k-i by omega]
  ring

theorem turn_price (h : pricedWindows A k C) : pricedWindows (turnLoud A k) k C := by
  rw [fee_iff] at h ⊢
  intro i j hi hl hr
  rw [turn_fee A hi (by omega)]
  exact h _ _ (by omega) (by omega) (by omega)

theorem loud_symmetry (h : pricedWindows A k (leastLoud k)) (m : ℕ) (hm : m≤k+3) :
    A.v m+A.v (k+3-m)=weak+strong := by
  have hs := loud_unique h (turn_price h) m hm
  rw [hs]
  simp only [turnLoud]
  ring

theorem near_symmetry (h : pricedWindows A k (nearPrice k g))
    (hg : 0<g) (hu : g^2≤1) (hj : j≤k+1) :
    |edgeAt A k j+edgeAt A k (k+1-j)-(weak+strong)|≤20*((k:ℝ)+4)*g := by
  rw [show edgeAt A k j+edgeAt A k (k+1-j)-(weak+strong)=
    edgeAt A k j-edgeAt (turnLoud A k) k j by rw [turn_edge _ hj];ring]
  by_cases hz : j=0
  · rw [hz,edge_first,edge_first,sub_self,abs_zero]
    positivity
  by_cases he : j=k+1
  · rw [he,edge_last,edge_last,sub_self,abs_zero]
    positivity
  have hh (m : ℕ) (hm : m≤k+3) : |A.v m-(turnLoud A k).v m|≤20*((k:ℝ)+4)*g := by
    refine (loud_close h (turn_price h) hg hu m hm).trans ?_
    have hv : (m:ℝ)+1≤(k:ℝ)+4 := by exact_mod_cast (show m+1≤k+4 by omega)
    linarith only [mul_le_mul_of_nonneg_right hv hg.le]
  simp only [edgeAt,ite_eq_right hz,ite_eq_left (show j≤k by omega),seamAt]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (hh (j-1) (by omega)),abs_le.mp (hh (j-1+4) (by omega))]

end TurnFee

section HotEdge

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

def hotEdge (A : OrderedLoud) (k j : ℕ) (g : ℝ) :=
  0<j ∧ j≤k ∧ leastLoud k-11*g^2≤feeAt A k j j

theorem hot_pair (hA : pricedWindows A k (nearPrice k g))
    (hg : 0<g) (hu : g^2≤1) (hk : 4≤k) :
    ∃ j,hotEdge A k j g ∧ hotEdge A k (k+1-j) g := by
  have hB := turn_price hA
  obtain ⟨i,j,hi,hl,hr,hj,hp⟩ := split_contact hg hu (mid_cost hA hB) 4
  unfold bridges at hj
  have hx := mid_ceiling A (turnLoud A k) k i j
  have hy := price_ceil k g
  have hb := (fee_iff _ _ _).1 hB i j hi hl hr
  have ha := (fee_iff _ _ _).1 hA i j hi hl hr
  refine ⟨j,⟨by omega,by omega,?_⟩,by omega,by omega,?_⟩
  · rw [(fee_neighbors (k:=k) A hl hr (by omega) (by omega)).2]
    linarith only [hp,hx,hy,hb]
  rw [(fee_neighbors (k:=k) (i:=k-i) A
    (show k-i≤k+1-j by omega) (by omega) (by omega) (by omega)).2,
    ←turn_fee A hi (show j≤k+1 by omega)]
  linarith only [hp,hx,hy,ha]

theorem spread_bound (A : OrderedLoud) (hj : 0<j) (hk : j≤k) :
    feeAt A k j j ≤ (edgeAt A k j-weak)^2 ∧
    feeAt A k j j ≤ (strong-edgeAt A k j)^2 := by
  have he : edgeAt A k j=(A.v (j-1)+A.v (j+3))/2 := by
    simp only [edgeAt,ite_eq_right hj.ne',ite_eq_left hk,seamAt,
      show j-1+4=j+3 by omega]
  have h (l : ℕ) (hl : j≤l) (hr : l≤j+3) :
      (A.v l-edgeAt A k j)^2≤ (edgeAt A k j-weak)^2 ∧
      (A.v l-edgeAt A k j)^2≤ (strong-edgeAt A k j)^2 := by
    have hh := A.asc (show j-1≤l by omega)
    have ht := A.asc hr
    have h₁ := (A.inside (j-1)).1
    have h₂ := (A.inside (j+3)).2
    have ha := mul_nonneg (show 0≤A.v l-weak by linarith only [hh,h₁])
      (show 0≤2*edgeAt A k j-weak-A.v l by linarith only [he,h₁,ht])
    have hb := mul_nonneg (show 0≤strong-A.v l by linarith only [ht,h₂])
      (show 0≤A.v l+strong-2*edgeAt A k j by linarith only [he,h₂,hh])
    constructor <;> linarith only [ha,hb]
  simp only [feeAt,pane,expand_four]
  constructor <;> linarith only [h j le_rfl (by omega),h (j+1) (by omega) (by omega),
    h (j+2) (by omega) (by omega),h (j+3) (by omega) le_rfl]

theorem hot_inside (h : hotEdge A k j g) (he : 22*g^2≤leastLoud k) :
    leastLoud k/8≤cutAt A k j ∧ cutAt A k j≤1-leastLoud k/8 := by
  have hs := spread_bound A h.1 h.2.1
  have hb := edge_inside A k j
  have h₀ : edgeAt A k j-weak≤2 := by linarith only [window_bounds,hb.2]
  have h₁ : strong-edgeAt A k j≤2 := by linarith only [window_bounds,hb.1]
  have hh := cut_unit A k j
  have ha := (intensity_diff hh (show unitPt 0 from ⟨le_rfl,zero_le_one⟩) hh.1).2
  have hz := (intensity_diff (show unitPt 1 from ⟨zero_le_one,le_rfl⟩) hh hh.2).2
  have hcut : intensity (cutAt A k j)=edgeAt A k j := intensity_peel hb
  rw [hcut,←weak] at ha
  rw [hcut,←strong] at hz
  constructor
  · linarith only [ha,he,h.2.2,hs.1,mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hb.1)]
  linarith only [hz,he,h.2.2,hs.2,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hb.2)]

end HotEdge

section HotBlock

variable {A B : OrderedLoud} {k i j m l : ℕ} {C g u : ℝ}

variable {M K L : Type} {D : SDevice M K L} {e s : Bool} {I : Panel M}

theorem near_one (k : ℕ) (hu : g^2≤1) : nearPrice k g≤1 := by
  unfold nearPrice
  linarith only [mul_le_mul_of_nonneg_left hu (loud_band k).1.le,(loud_band k).2]

theorem hot_blocked [Fintype L] (H : ListsLoud D A k) (h : hotEdge A k j g)
    (hg : 0<g) (hu : g^2≤1) (hp : rawPriced I D (nearPrice k g)) (e : Bool) :
    blocked I e (cutAt A k j) (2*g) := by
  intro m u v hx hy h₁ h₂
  obtain ⟨hh,_,_,ht,_⟩ := hp m e hx.1
  have hm := correctly_keyed hh (ht.trans (near_one k hu))
  have he : intensity (cutAt A k j)=edgeAt A k j := intensity_peel (edge_inside _ _ _)
  have hi : intensity (cutAt A k j)∈Set.Icc (edgeAt A k j) (edgeAt A k (j+1)) := by
    rw [he]
    exact ⟨le_rfl,edge_asc _ _ (by omega)⟩
  have h₃ := pane_bound H hm e h.2.1 (cut_unit A k j) hi
  rw [he] at h₃
  have hb := h.2.2.trans h₃
  have hz := gap_interval (raw_cost hp hx) (raw_cost hp hy)
    (show cutAt A k j∈Set.Icc u v from ⟨by linarith only [h₁,hg],by linarith only [h₂,hg]⟩)
  have hf : 2*g≤cutAt A k j-u := by linarith only [h₁]
  have ht' : 2*g≤v-cutAt A k j := by linarith only [h₂]
  have hl := mul_le_mul hf ht' (by positivity) (by linarith only [hg,hf])
  linarith only [hb,hz,hl,price_ceil k g,sq_pos_of_pos hg]

end HotBlock

end Feedback

#print axioms Feedback.fee_iff
#print axioms Feedback.blend_edge
#print axioms Feedback.blend_fee
#print axioms Feedback.fee_range
#print axioms Feedback.loud_band
#print axioms Feedback.split_free
#print axioms Feedback.split_contact
#print axioms Feedback.mid_ceiling
#print axioms Feedback.mid_cost
#print axioms Feedback.mid_bill
#print axioms Feedback.price_ceil
#print axioms Feedback.mid_residual
#print axioms Feedback.fee_neighbors
#print axioms Feedback.loud_close
#print axioms Feedback.best_near
#print axioms Feedback.loud_unique
#print axioms Feedback.turn_edge
#print axioms Feedback.turn_fee
#print axioms Feedback.turn_price
#print axioms Feedback.loud_symmetry
#print axioms Feedback.near_symmetry
#print axioms Feedback.hot_pair
#print axioms Feedback.spread_bound
#print axioms Feedback.hot_inside
#print axioms Feedback.near_one
#print axioms Feedback.hot_blocked
