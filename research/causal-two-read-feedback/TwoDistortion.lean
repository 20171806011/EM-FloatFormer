import TwoOrderedPrices
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section WallRanks

variable {G : Finset ℝ} {f : ℝ → ℝ} {x y a b D R : ℝ} {n : ℕ}

def Listed (G : Finset ℝ) (x : ℝ) := x=0 ∨ x=1 ∨ x∈G

def pointRank (G : Finset ℝ) (x : ℝ) :=
  ((insert 1 G : Finset ℝ).filter fun s => s≤x).card

theorem listed_left (j : Cell G) : Listed G j.val := by
  rcases Finset.mem_insert.mp j.property with h|h
  · exact Or.inl h
  exact Or.inr (Or.inr h)

theorem listed_right (hg : CutsIn G) (j : Cell G) : Listed G (boundary hg j) :=
  Or.inr (Finset.mem_insert.mp (boundary_mem hg j).1)

theorem listed_unit (hg : CutsIn G) (hx : Listed G x) : unitPt x := by
  rcases hx with rfl|rfl|h
  · exact atZero
  · exact atOne
  exact ⟨(hg _ h).1.le,(hg _ h).2.le⟩

theorem listed_twice (hf : Forward G) (hx : Listed G x)
    (hl : 0<x) (hu : x≤1/2) : Listed G (2*x) := by
  rcases hu.eq_or_lt with h|h
  · exact Or.inr (Or.inl (by linarith only [h]))
  have hv := (hx.resolve_left hl.ne').resolve_left (by linarith only [hu])
  have hh := hf _ hv
  rw [twice,ite_eq_left h] at hh
  exact hh.imp_right Or.inr

theorem listed_next (hg : CutsIn G) (j : Cell G) (hy : Listed G y) (h : j.val<y) :
    boundary hg j≤y := by
  have hh := hy.resolve_left ((cell_bounded hg j).1.trans_lt h).ne'
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr hh,h⟩)

theorem listed_index (hg : CutsIn G) (hx : Listed G x) (hy : Listed G y) (h : x<y) :
    pointRank G x<pointRank G y := by
  have hp := (listed_unit hg hx).1.trans_lt h
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hs,hl.trans h.le⟩
  intro hw
  have hh := hw (Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (hy.resolve_left hp.ne'),le_rfl⟩)
  exact h.not_ge (Finset.mem_filter.mp hh).2

theorem point_rank_bound (G : Finset ℝ) (x : ℝ) : pointRank G x≤G.card+1 :=
  (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)

end WallRanks

section RankWalk

variable {G : Finset ℝ} {f : ℝ → ℝ} {x y a b D R : ℝ} {n : ℕ}

theorem listed_walk (hg : CutsIn G) {V : ℝ → ℝ}
    (ha : Listed G a) (hb : Listed G b) (h : a≤b)
    (stepCost : ∀ j : Cell G,a≤j.val → boundary hg j≤b → V j.val≤V (boundary hg j)) :
    V a≤V b := by
  suffices hh : ∀ n : ℕ,∀ s,a≤s → s≤b → Listed G s →
      pointRank G b≤pointRank G s+n → V s≤V b by
    exact hh (pointRank G b) a le_rfl h ha (by omega)
  intro n
  induction n with
  | zero =>
    intro s _ hs hv hk
    rcases hs.eq_or_lt with rfl|h'
    · exact le_rfl
    have hu := listed_index hg hv hb h'
    omega
  | succ n ih =>
    intro s ht hs hv hk
    rcases hs.eq_or_lt with rfl|h'
    · exact le_rfl
    have hl : s<1 := h'.trans_le (listed_unit hg hb).2
    let j : Cell G := ⟨s,Finset.mem_insert.mpr (hv.imp_right (fun he => he.resolve_left hl.ne))⟩
    have hu := listed_next hg j hb h'
    have hr := listed_right hg j
    have hz : s<boundary hg j := (boundary_mem hg j).2
    have hw := listed_index hg hv hr hz
    exact (stepCost j ht hu).trans (ih _ (ht.trans hz.le) hu hr (by omega))

def metricMesh (f : ℝ → ℝ) {G : Finset ℝ} (hg : CutsIn G) (D : ℝ) :=
  ∀ j : Cell G,f (boundary hg j)-f j.val≤D

def unspent (G : Finset ℝ) (f : ℝ → ℝ) (D x : ℝ) :=
  D*pointRank G x-f x

theorem unspent_monotone {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hx : Listed G x) (hy : Listed G y) (h : x≤y) :
    unspent G f D x≤unspent G f D y := by
  apply listed_walk hg hx hy h
  intro j _ _
  have hh := listed_index hg (listed_left j) (listed_right hg j) (boundary_mem hg j).2
  have he : (pointRank G j.val:ℝ)+1≤pointRank G (boundary hg j) := by exact_mod_cast hh
  unfold unspent
  linarith only [hc j,mul_le_mul_of_nonneg_left he hD]

theorem mesh_lower {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hn : G.card+1≤n) : f 1-f 0≤D*n := by
  have hh := unspent_monotone hD hc (x:=0) (y:=1) (Or.inl rfl) (Or.inr (Or.inl rfl)) zero_le_one
  have he : (pointRank G 1:ℝ)≤n := by exact_mod_cast (point_rank_bound G 1).trans hn
  unfold unspent at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he hD,
    mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) (pointRank G 0))]

end RankWalk

section DoubleStep

variable {G : Finset ℝ} {f : ℝ → ℝ} {x y a b D R : ℝ} {n : ℕ}

def uneven (d g R : ℝ) :=
  ((1+2*R)*d≤g ∧ g≤(2-R)*d) ∨ ((2+2*R)*d≤g ∧ g≤(3-R)*d)

def distorted (f : ℝ → ℝ) (a b R : ℝ) :=
  0<a ∧ a<b ∧ b≤2*a ∧ b≤1/2 ∧ 0<R ∧
    ∀ x y,a≤x → x≤y → y≤b → uneven (f y-f x) (f (2*y)-f (2*x)) R

theorem unequal_step {d g : ℝ} {i j : ℕ} (h : uneven d g R)
    (hd : d≤D) (hp : 0≤D) (hg : g≤D*j-D*i) :
    R*d≤(D-d)+(D*j-D*i-g) := by
  rcases h with ⟨hl,hu⟩|⟨hl,hu⟩
  · by_cases he : j≤ i+1
    · have hh : (j:ℝ)≤ i+1 := by exact_mod_cast he
      linarith only [hl,hg,mul_le_mul_of_nonneg_left hh hp,hd]
    · have hh : (i:ℝ)+2≤j := by exact_mod_cast (show i+2≤j by omega)
      linarith only [hu,mul_le_mul_of_nonneg_left hh hp,hd]
  by_cases he : j≤ i+2
  · have hh : (j:ℝ)≤ i+2 := by exact_mod_cast he
    linarith only [hl,hg,mul_le_mul_of_nonneg_left hh hp,hd]
  have hh : (i:ℝ)+3≤j := by exact_mod_cast (show i+3≤j by omega)
  linarith only [hu,mul_le_mul_of_nonneg_left hh hp,hd]

def bothSlack (G : Finset ℝ) (f : ℝ → ℝ) (D R x : ℝ) :=
  unspent G f D x+unspent G f D (2*x)-R*f x

theorem double_step {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hf : Forward G) (ha : distorted f a b R)
    (j : Cell G) (hx : a≤j.val) (hy : boundary hg j≤b) :
    bothSlack G f D R j.val≤bothSlack G f D R (boundary hg j) := by
  have h₁ := listed_left j
  have h₂ := listed_right hg j
  have h₃ := (boundary_mem hg j).2
  have h₄ := listed_twice hf h₁ (ha.1.trans_le hx)
    (h₃.le.trans (hy.trans ha.2.2.2.1))
  have h₅ := listed_twice hf h₂ ((ha.1.trans_le hx).trans h₃) (hy.trans ha.2.2.2.1)
  have h₆ := unspent_monotone hD hc h₄ h₅ (by linarith only [h₃])
  unfold unspent at h₆
  have hh := unequal_step (i:=pointRank G (2*j.val)) (j:=pointRank G (2*boundary hg j))
    (ha.2.2.2.2.2 _ _ hx h₃.le hy) (hc j) hD (by linarith only [h₆])
  have h₇ : (pointRank G j.val:ℝ)+1≤pointRank G (boundary hg j) := by
    exact_mod_cast listed_index hg h₁ h₂ h₃
  unfold bothSlack unspent
  linarith only [hh,mul_le_mul_of_nonneg_left h₇ hD]

end DoubleStep

section DoubleBill

variable {G : Finset ℝ} {f : ℝ → ℝ} {x y a b D R : ℝ} {n : ℕ}

theorem double_slack {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hf : Forward G) (ha : distorted f a b R)
    (hx : Listed G x) (hy : Listed G y) (hl : a≤x) (hm : x≤y) (hu : y≤b) :
    R*(f y-f x)≤unspent G f D 1-unspent G f D 0 := by
  have h₁ := listed_twice hf hx (ha.1.trans_le hl)
    (hm.trans (hu.trans ha.2.2.2.1))
  have h₂ := listed_twice hf hy ((ha.1.trans_le hl).trans_le hm) (hu.trans ha.2.2.2.1)
  have hj := listed_walk hg (V:=bothSlack G f D R) hx hy hm
    (fun j h k => double_step hD hc hf ha j (hl.trans h) (k.trans hu))
  have h₃ := unspent_monotone hD hc (x:=0) (Or.inl rfl) hx (listed_unit hg hx).1
  have h₄ := unspent_monotone hD hc hy h₁
    (by linarith only [hu,hl,ha.2.2.1])
  have h₅ := unspent_monotone hD hc h₂ (y:=1) (Or.inr (Or.inl rfl)) (listed_unit hg h₂).2
  unfold bothSlack at hj
  linarith only [hj,h₃,h₄,h₅]

theorem double_interior {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hf : Forward G) (ha : distorted f a b R)
    (hs : MonotoneOn f (Set.Icc 0 1)) :
    R*(f b-f a-2*D)≤unspent G f D 1-unspent G f D 0 := by
  have ha' : unitPt a :=
    ⟨ha.1.le,by linarith only [ha.2.1,ha.2.2.2.1]⟩
  have hb' : unitPt b :=
    ⟨(ha.1.trans ha.2.1).le,by linarith only [ha.2.2.2.1]⟩
  let i := leftCell G ha'.1
  let j := leftCell G hb'.1
  have h₁ : i.val≤a := cell_lower _ _
  have h₂ : a≤boundary hg i :=
    (boundary_covers hg _ (by linarith only [ha.2.1,ha.2.2.2.1] : a<1)).le
  have h₃ : j.val≤b := cell_lower _ _
  have h₄ : b≤boundary hg j :=
    (boundary_covers hg _ (by linarith only [ha.2.2.2.1] : b<1)).le
  have h₅ := hs (listed_unit hg (listed_left i)) ha' h₁
  have h₆ := hs hb' (boundary_in hg j) h₄
  have hh : f b-f a-2*D≤f j.val-f (boundary hg i) := by
    linarith only [h₅,h₆,hc i,hc j]
  apply (mul_le_mul_of_nonneg_left hh ha.2.2.2.2.1.le).trans
  rcases le_total (boundary hg i) j.val with ht|ht
  · exact double_slack hD hc hf ha (listed_right hg _) (listed_left _) h₂ ht h₃
  exact (mul_nonpos_of_nonneg_of_nonpos ha.2.2.2.2.1.le
    (sub_nonpos.mpr (hs (listed_unit hg (listed_left j)) (boundary_in hg i) ht))).trans
    (sub_nonneg.mpr (unspent_monotone hD hc (Or.inl rfl) (Or.inr (Or.inl rfl)) zero_le_one))

theorem double_bill {hg : CutsIn G} (hD : 0≤D) (hc : metricMesh f hg D)
    (hf : Forward G) (ha : distorted f a b R)
    (hs : MonotoneOn f (Set.Icc 0 1)) (hn : G.card+1≤n) :
    f 1-f 0+R*(f b-f a)≤D*(n+2*R) := by
  have hh := double_interior hD hc hf ha hs
  have he : (pointRank G 1:ℝ)≤n := by exact_mod_cast (point_rank_bound G 1).trans hn
  unfold unspent at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he hD,
    mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) (pointRank G 0))]

end DoubleBill

section MovingScale

variable {f p g u : ℝ → ℝ} {x y a b R : ℝ}

def smoothScale (f p : ℝ → ℝ) :=
  ContinuousOn p (Set.Icc 0 1) ∧ ∀ x,unitPt x → 0<p x ∧ HasDerivAt f (p x) x

theorem scale_cont (h : smoothScale f p) : ContinuousOn f (Set.Icc 0 1) :=
  fun x hx => (h.2 x hx).2.continuousAt.continuousWithinAt

theorem smooth_increasing (h : smoothScale f p) : StrictMonoOn f (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (scale_cont h)
  intro x hx
  obtain ⟨hp,hq⟩ := h.2 x (interior_subset hx)
  rwa [hq.deriv]

theorem monotone_derivatives
    (h : ∀ x∈Set.Icc a b,0≤p x ∧ HasDerivAt f (p x) x) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (h x hx).2.continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).2.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hp,hq⟩ := h x (interior_subset hx)
  rwa [hq.deriv]

theorem slopes_compare
    (h : ∀ x∈Set.Icc a b,HasDerivAt f (p x) x ∧ HasDerivAt g (u x) x ∧ p x≤u x)
    (hx : a≤x) (hxy : x≤y) (hy : y≤b) :
    f y-f x≤g y-g x := by
  have hm : MonotoneOn (g-f) (Set.Icc a b) := by
    apply monotone_derivatives (p:=u-p)
    intro v hv
    exact ⟨sub_nonneg.mpr (h v hv).2.2,(h v hv).2.1.sub (h v hv).1⟩
  have he := hm (show x∈Set.Icc a b from ⟨hx,hxy.trans hy⟩)
    ⟨hx.trans hxy,hy⟩ hxy
  simp only [Pi.sub_apply] at he
  linarith only [he]

def doubleSlope (p : ℝ → ℝ) (x : ℝ) := 2*p (2*x)/p x

theorem double_derivative (h : smoothScale f p) (hx : x∈Set.Icc (0:ℝ) (1/2)) :
    HasDerivAt (fun x => f (2*x)) (2*p (2*x)) x := by
  have hu := (h.2 (2*x) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩).2
  rw [mul_comm (2:ℝ) (p _)]
  exact hu.comp x (show HasDerivAt (fun x : ℝ => 2*x) 2 x from by
    simpa using (hasDerivAt_id' x).const_mul 2)

end MovingScale

section CurveRatio

variable {f p g u : ℝ → ℝ} {x y a b R : ℝ}

theorem double_cont (h : smoothScale f p) :
    ContinuousOn (doubleSlope p) (Set.Icc 0 (1/2)) := by
  have hc : ContinuousOn (fun x => p (2*x)) (Set.Icc (0:ℝ) (1/2)) :=
    h.1.comp (continuous_const.mul continuous_id).continuousOn
      (fun x hx => ⟨by change 0≤2*x;linarith only [hx.1],
                      by change 2*x≤1;linarith only [hx.2]⟩)
  have hh : Set.Icc (0:ℝ) (1/2)⊆Set.Icc 0 1 := fun x hx => ⟨hx.1,by linarith only [hx.2]⟩
  exact (continuousOn_const.mul hc).div (h.1.mono hh) (fun x hx => (h.2 x (hh hx)).1.ne')

theorem doubling_flat (h : smoothScale f p)
    (he : ∀ y∈Set.Ioo (0:ℝ) (1/2),doubleSlope p y=2)
    (hx : x∈Set.Ioo (0:ℝ) 1) : p x=p 0 := by
  let u (n : ℕ) := x*(1/2)^n
  have hu (n : ℕ) : u n∈Set.Ioo (0:ℝ) 1 := by
    have he : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨mul_pos hx.1 (by positivity),(mul_le_of_le_one_right hx.1.le he).trans_lt hx.2⟩
  have ht : Tendsto u atTop (𝓝[Set.Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ⟨(hu n).1.le,(hu n).2.le⟩⟩
    simpa only [mul_zero] using (tendsto_const_nhds (x:=x)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  have hh (n : ℕ) : p (u n)=p x := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hb : 2*u (n+1)=u n := by unfold u;rw [pow_succ];ring
      have hc := he (u (n+1)) ⟨(hu _).1,by linarith only [hb,(hu n).2]⟩
      have hp := h.2 _ (show unitPt (u (n+1)) from ⟨(hu _).1.le,(hu _).2.le⟩)
      rw [doubleSlope,hb,div_eq_iff hp.1.ne'] at hc
      linarith only [ih,hc]
  have hw : Tendsto (p ∘ u) atTop (𝓝 (p 0)) := (h.1 0 atZero).tendsto.comp ht
  rw [show p ∘ u=(fun _ => p x) from funext hh] at hw
  exact tendsto_nhds_unique tendsto_const_nhds hw

theorem scale_departs (h : smoothScale f p)
    (hx : x∈Set.Ioo (0:ℝ) 1) (hne : p x≠p 0) :
    ∃ t∈Set.Ioo (0:ℝ) (1/2),
      doubleSlope p t∈Set.Ioo 1 2 ∨ doubleSlope p t∈Set.Ioo 2 3 := by
  obtain ⟨v,hv,hh⟩ : ∃ v∈Set.Ioo (0:ℝ) (1/2),doubleSlope p v≠2 := by
    by_contra! he
    exact hne (doubling_flat h he hx)
  have hz : doubleSlope p 0=2 := by
    rw [doubleSlope,mul_zero,mul_div_cancel_right₀ _ (h.2 0 atZero).1.ne']
  have hc := (double_cont h).mono (show Set.Icc (0:ℝ) v ⊆ Set.Icc 0 (1/2) from
    fun _ ht => ⟨ht.1,ht.2.trans hv.2.le⟩)
  rcases lt_or_gt_of_ne hh with hL|hR
  · obtain ⟨z,hz₁,hz₂⟩ := exists_between
      (show max 1 (doubleSlope p v)<2 from max_lt (by norm_num) hL)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hv.1.le hc
      ⟨(le_max_right _ _).trans hz₁.le,hz₂.le.trans_eq hz.symm⟩
    refine ⟨t,⟨?_,ht.2.trans_lt hv.2⟩,Or.inl ?_⟩
    · exact lt_of_le_of_ne ht.1 (by intro eq;rw [←eq,hz] at he;linarith only [he,hz₂])
    exact he.symm ▸ (show z∈Set.Ioo (1:ℝ) 2 from ⟨(lt_of_le_of_lt (le_max_left _ _) hz₁),hz₂⟩)
  obtain ⟨z,hz₁,hz₂⟩ := exists_between
    (show 2<min (3:ℝ) (doubleSlope p v) from lt_min (by norm_num) hR)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hv.1.le hc
    ⟨hz.le.trans hz₁.le,hz₂.le.trans (min_le_right _ _)⟩
  refine ⟨t,⟨?_,ht.2.trans_lt hv.2⟩,Or.inr ?_⟩
  · exact lt_of_le_of_ne ht.1 (by intro eq;rw [←eq,hz] at he;linarith only [he,hz₁])
  exact he.symm ▸ (show z∈Set.Ioo (2:ℝ) 3 from ⟨hz₁,hz₂.trans_le (min_le_left _ _)⟩)

end CurveRatio

section RatioWindow

variable {f p g u : ℝ → ℝ} {x y a b R : ℝ}

theorem ratio_window {t c : ℝ} (h : smoothScale f p)
    (ht : t∈Set.Ioo (0:ℝ) (1/2)) (hs : doubleSlope p t∈Set.Ioo c (c+1)) :
    ∃ b R,t<b ∧ b≤2*t ∧ b≤1/2 ∧ 0<R ∧
      ∀ x∈Set.Icc t b,c+2*R≤doubleSlope p x ∧ doubleSlope p x≤c+1-R := by
  obtain ⟨R,hR,hr⟩ := exists_between (lt_min
    (show (0:ℝ)<(doubleSlope p t-c)/2 from half_pos (sub_pos.mpr hs.1))
    (sub_pos.mpr hs.2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr
  have hc := ((double_cont h) t ⟨ht.1.le,ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨l,v,hl,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.preimage_mem_nhds
    (Icc_mem_nhds (by linarith only [h₁] : c+2*R<doubleSlope p t)
       (by linarith only [h₂] : doubleSlope p t<c+1-R)))
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hl.2 (lt_min
    (by linarith only [ht.1] : t<2*t) ht.2))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  exact ⟨b,R,hb,(lt_min_iff.mp hb₂).1.le,(lt_min_iff.mp hb₂).2.le,hR,
    fun x hx => hv ⟨hl.1.trans_le hx.1,hx.2.trans_lt hb₁⟩⟩

theorem window_in_unit (ha : 0<a) (hb : b≤1/2) (hx : x∈Set.Icc a b) :
    unitPt x ∧ x∈Set.Icc (0:ℝ) (1/2) :=
  ⟨⟨ha.le.trans hx.1,by linarith only [hx.2,hb]⟩,ha.le.trans hx.1,hx.2.trans hb⟩

theorem ratio_secants {c : ℝ} (h : smoothScale f p) (ha : 0<a) (hb : b≤1/2)
    (hs : ∀ x∈Set.Icc a b,c+2*R≤doubleSlope p x ∧ doubleSlope p x≤c+1-R)
    (hx : a≤x) (hxy : x≤y) (hy : y≤b) :
    (c+2*R)*(f y-f x)≤f (2*y)-f (2*x) ∧ f (2*y)-f (2*x)≤(c+1-R)*(f y-f x) := by
  have he (z : ℝ) (hz : z∈Set.Icc a b) := h.2 z (window_in_unit ha hb hz).1
  have ht (z : ℝ) (hz : z∈Set.Icc a b) := double_derivative h (window_in_unit ha hb hz).2
  constructor
  · rw [mul_sub]
    exact slopes_compare (f:=fun q => (c+2*R)*f q) (p:=fun q => (c+2*R)*p q)
      (g:=fun q => f (2*q)) (u:=fun q => 2*p (2*q))
      (fun z hz => ⟨(he z hz).2.const_mul _,ht z hz,
        (le_div_iff₀ (he z hz).1).mp (hs z hz).1⟩) hx hxy hy
  rw [mul_sub]
  exact slopes_compare (g:=fun q => (c+1-R)*f q) (u:=fun q => (c+1-R)*p q)
    (f:=fun q => f (2*q)) (p:=fun q => 2*p (2*q))
    (fun z hz => ⟨ht z hz,(he z hz).2.const_mul _,
      (div_le_iff₀ (he z hz).1).mp (hs z hz).2⟩) hx hxy hy

theorem curve_has_distortion (h : smoothScale f p)
    (hx : x∈Set.Ioo (0:ℝ) 1) (hne : p x≠p 0) :
    ∃ a b R,distorted f a b R := by
  obtain ⟨t,ht,hs⟩ := scale_departs h hx hne
  rcases hs with hs|hs
  · obtain ⟨b,R,hab,hb,hu,hr,hc⟩ := ratio_window (c:=1) h ht
      (by norm_num at hs ⊢;exact hs)
    refine ⟨t,b,R,ht.1,hab,hb,hu,hr,fun x y h₁ h₂ h₃ => Or.inl ?_⟩
    simpa only [one_add_one_eq_two] using ratio_secants h ht.1 hu hc h₁ h₂ h₃
  obtain ⟨b,R,hab,hb,hu,hr,hc⟩ := ratio_window (c:=2) h ht
    (by norm_num at hs ⊢;exact hs)
  refine ⟨t,b,R,ht.1,hab,hb,hu,hr,fun x y h₁ h₂ h₃ => Or.inr ?_⟩
  simpa only [show (2:ℝ)+1=3 by norm_num] using ratio_secants h ht.1 hu hc h₁ h₂ h₃

end RatioWindow

end Feedback

#print axioms Feedback.listed_left
#print axioms Feedback.listed_right
#print axioms Feedback.listed_unit
#print axioms Feedback.listed_twice
#print axioms Feedback.listed_next
#print axioms Feedback.listed_index
#print axioms Feedback.point_rank_bound
#print axioms Feedback.listed_walk
#print axioms Feedback.unspent_monotone
#print axioms Feedback.mesh_lower
#print axioms Feedback.unequal_step
#print axioms Feedback.double_step
#print axioms Feedback.double_slack
#print axioms Feedback.double_interior
#print axioms Feedback.double_bill
#print axioms Feedback.scale_cont
#print axioms Feedback.smooth_increasing
#print axioms Feedback.monotone_derivatives
#print axioms Feedback.slopes_compare
#print axioms Feedback.double_derivative
#print axioms Feedback.double_cont
#print axioms Feedback.doubling_flat
#print axioms Feedback.scale_departs
#print axioms Feedback.ratio_window
#print axioms Feedback.window_in_unit
#print axioms Feedback.ratio_secants
#print axioms Feedback.curve_has_distortion
