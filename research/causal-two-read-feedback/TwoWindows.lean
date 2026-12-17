import TwoPriceIndex
import TwoDyadics

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section WindowCore

def shut (x : ℝ) := min strong (max weak x)

theorem window_bounds : 4<weak ∧ weak<strong ∧ strong<6 := by
  have h := weak_range
  have q := strong_range
  constructor
  · linarith only [h]
  constructor <;> linarith only [h,q]

theorem shut_in (x : ℝ) : weak≤shut x ∧ shut x≤strong :=
  ⟨le_min window_bounds.2.1.le (le_max_left _ _),min_le_left _ _⟩

theorem shut_square {t : ℝ} (ht : t∈Set.Icc weak strong) (x : ℝ) :
    (shut x-t)^2≤(x-t)^2 := by
  by_cases h : x≤weak
  · have hh : shut x=weak := by rw [shut,max_eq_left h,min_eq_right window_bounds.2.1.le]
    rw [hh]
    nlinarith only [sub_nonneg.mpr h,sub_nonneg.mpr ht.1]
  by_cases hh : x≤strong
  · rw [shut,max_eq_right (le_of_not_ge h),min_eq_right hh]
  rw [shut,max_eq_right (le_of_not_ge h),min_eq_left (le_of_not_ge hh)]
  nlinarith only [sub_nonneg.mpr (le_of_not_ge hh),sub_nonneg.mpr ht.2]

structure OrderedLoud where
  v : ℕ → ℝ
  inside : ∀ j, v j ∈ Set.Icc weak strong
  asc : Monotone v

def seamAt (A : OrderedLoud) (i : ℕ) := (A.v i+A.v (i+4))/2

def edgeAt (A : OrderedLoud) (k i : ℕ) :=
  if i=0 then weak else if i≤k then seamAt A (i-1) else strong

def winset (i : ℕ) := Finset.Ico i (i+4)

def pane (A : OrderedLoud) (i : ℕ) (t : ℝ) :=
  (∑ j∈winset i,(A.v j-t)^2)/4

def pricedWindows (A : OrderedLoud) (k : ℕ) (C : ℝ) :=
  ∀ i,i≤k → pane A i (edgeAt A k i)≤C ∧ pane A i (edgeAt A k (i+1))≤C

variable {A : OrderedLoud} {i j k : ℕ} {t : ℝ}

theorem seam_between (A : OrderedLoud) (i : ℕ) :
    A.v i ≤ seamAt A i ∧ seamAt A i ≤ A.v (i+4) := by
  have h := A.asc (show i≤ i+4 by omega)
  unfold seamAt
  constructor <;> linarith only [h]

theorem seam_asc (A : OrderedLoud) : Monotone (seamAt A) := by
  intro i j hij
  unfold seamAt
  exact div_le_div_of_nonneg_right
    (add_le_add (A.asc hij) (A.asc (Nat.add_le_add_right hij 4))) (by norm_num)

theorem edge_inside (A : OrderedLoud) (k i : ℕ) :
    edgeAt A k i ∈ Set.Icc weak strong := by
  unfold edgeAt
  split_ifs
  · exact ⟨le_rfl,window_bounds.2.1.le⟩
  · exact ⟨(A.inside _).1.trans (seam_between A _).1,
      (seam_between A _).2.trans (A.inside _).2⟩
  exact ⟨window_bounds.2.1.le,le_rfl⟩

theorem edge_asc (A : OrderedLoud) (k : ℕ) : Monotone (edgeAt A k) := by
  intro i j hij
  by_cases h : i=0
  · rw [h,edgeAt,ite_eq_left rfl]
    exact (edge_inside A k j).1
  by_cases hh : j≤k
  · simp only [edgeAt,ite_eq_right h,ite_eq_right (show j≠0 by omega),ite_eq_left hh,
      ite_eq_left (hij.trans hh)]
    exact seam_asc A (by omega)
  rw [show edgeAt A k j=strong by simp [edgeAt,hh,show j≠0 by omega]]
  exact (edge_inside A k i).2

theorem edge_first (A : OrderedLoud) (k : ℕ) : edgeAt A k 0=weak := rfl

theorem edge_last (A : OrderedLoud) (k : ℕ) : edgeAt A k (k+1)=strong := by
  simp [edgeAt]

end WindowCore

section Closest

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem winset_card (i : ℕ) : (winset i).card=4 := by
  simp only [winset,Nat.card_Ico]
  omega

theorem before_wins {m : ℕ} (hi : i≤k) (hj : j∈winset i) (hm : m< i)
    (ht : edgeAt A k i≤t) : (A.v j-t)^2≤(A.v m-t)^2 := by
  obtain ⟨hj,hh⟩ := Finset.mem_Ico.mp hj
  rw [edgeAt,ite_eq_right (show i≠0 by omega),ite_eq_left hi,seamAt] at ht
  have h₁ := A.asc (show m≤ i-1 by omega)
  have h₂ := A.asc (show j≤ i-1+4 by omega)
  have h₃ := A.asc (show m≤j by omega)
  have h₄ : A.v m+A.v j≤2*t := by linarith only [ht,h₁,h₂]
  linarith only [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]

theorem after_wins {m : ℕ} (hj : j∈winset i) (hm : i+4≤m) (hm' : m<k+4)
    (ht : t≤edgeAt A k (i+1)) : (A.v j-t)^2≤(A.v m-t)^2 := by
  obtain ⟨hj,hh⟩ := Finset.mem_Ico.mp hj
  rw [edgeAt,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel,seamAt] at ht
  have h₁ := A.asc (show i+4≤m by omega)
  have h₂ := A.asc hj
  have h₃ := A.asc (show j≤m by omega)
  have h₄ : 2*t≤A.v m+A.v j := by linarith only [ht,h₁,h₂]
  linarith only [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]

theorem equal_exchange {S T : Finset ℕ} {u : ℕ → ℝ}
    (h : S.card=T.card) (hl : ∀ i∈S,∀ j∈T,j∉S → u i≤u j) :
    ∑ i∈S,u i ≤ ∑ j∈T,u j := by
  let e := Finset.equivOfCardEq (Finset.card_sdiff_comm h)
  have hs : ∑ i∈S \ T,u i ≤ ∑ j∈T \ S,u j := by
    rw [←Finset.sum_attach (S \ T),←Finset.sum_attach (T \ S)]
    change ∑ i : ↥(S \ T),u i.val ≤ ∑ j : ↥(T \ S),u j.val
    have ht := Fintype.sum_equiv e (fun i => u (e i).val) (fun j => u j.val) (fun _ => rfl)
    rw [←ht]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp (e i).property
    exact hl i.val (Finset.mem_sdiff.mp i.property).1 _ hm hn
  have h₁ := Finset.sum_sdiff (f:=u) (Finset.inter_subset_left (s₁:=S) (s₂:=T))
  have h₂ := Finset.sum_sdiff (f:=u) (Finset.inter_subset_right (s₁:=S) (s₂:=T))
  simp only [Finset.sdiff_inter_self_left,Finset.sdiff_inter_self_right] at h₁ h₂
  linarith only [hs,h₁,h₂]

theorem closest_four {S : Finset ℕ} (hk : S.card=4) (hm : ∀ j∈S,j<k+4)
    (hi : i≤k) (ht : t∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1))) :
    pane A i t ≤ (∑ j∈S,(A.v j-t)^2)/4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply equal_exchange ((winset_card i).trans hk.symm)
  intro j hj m ha hb
  rw [winset,Finset.mem_Ico] at hb
  by_cases h : m< i
  · exact before_wins hi hj h ht.1
  exact after_wins hj (by omega) (hm m ha) ht.2

end Closest

section SortNames

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}
  {M K L : Type} {D : SDevice M K L} {m : M} {e s online : Bool} {I : Panel M}


structure ListsLoud (D : SDevice M K L) (A : OrderedLoud) (k : ℕ) where
  mark : L → ℕ
  exactAt : ∀ l,A.v (mark l)=shut (loud D l)
  distinct : Function.Injective mark
  within : ∀ l,mark l<k+4

theorem reorder_loud [Fintype L] (D : SDevice M K L) :
    ∃ u : Fin (Fintype.card L) ≃ L,Monotone (fun j => shut (loud D (u j))) := by
  let f (l : L) := toLex (shut (loud D l),Fintype.equivFin L l)
  have hf : Function.Injective f := by
    intro a b h
    apply (Fintype.equivFin L).injective
    exact congrArg (fun p => (ofLex p).2) h
  let _ : LinearOrder L := LinearOrder.lift' f hf
  let h := Finset.orderIsoOfFin (Finset.univ : Finset L) (Finset.card_univ)
  let e : ↥(Finset.univ : Finset L) ≃ L :=
    ⟨Subtype.val,fun a => ⟨a,Finset.mem_univ a⟩,fun _ => rfl,fun _ => rfl⟩
  let u := h.toEquiv.trans e
  refine ⟨u,?_⟩
  intro i j hij
  have he : f (u i)≤f (u j) := h.monotone hij
  rcases Prod.Lex.le_iff.mp he with hh | hh
  · exact hh.le
  exact hh.1.le

theorem sorted_loud [Fintype L] (D : SDevice M K L) (hk : Fintype.card L≤k+4) :
    ∃ A,Nonempty (ListsLoud D A k) := by
  obtain ⟨u,hu⟩ := reorder_loud D
  let v (j : ℕ) := if hj : j<Fintype.card L then shut (loud D (u ⟨j,hj⟩)) else strong
  have hv (j) : v j ∈ Set.Icc weak strong := by
    unfold v
    split
    · exact shut_in _
    exact ⟨window_bounds.2.1.le,le_rfl⟩
  have hm : Monotone v := by
    intro i j hij
    by_cases h : j<Fintype.card L
    · change v i≤v j
      unfold v
      rw [dite_eq_left (hij.trans_lt h),dite_eq_left h]
      exact hu hij
    have hh : v j=strong := by unfold v;rw [dite_eq_right h]
    rw [hh]
    exact (hv i).2
  refine ⟨⟨v,hv,hm⟩,⟨⟨fun l => (u.symm l).val,?_,?_,?_⟩⟩⟩
  · intro l
    change v (u.symm l).val=_
    unfold v
    rw [dite_eq_left (u.symm l).isLt]
    exact congrArg (fun i => shut (loud D i)) (u.apply_symm_apply _)
  · intro a b he
    exact u.symm.injective (Fin.ext he)
  exact fun l => (u.symm l).isLt.trans_le hk

end SortNames

section WindowInverse

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


def peel (t : ℝ) := (√(t^2-16)-2)/2

theorem peel_unit (ht : t∈Set.Icc weak strong) : unitPt (peel t) := by
  have hp : 0<weak := by linarith only [window_bounds]
  have ht' : 0<t := hp.trans_le ht.1
  have h₁ : 20≤t^2 := by rw [←weak_sq];exact pow_le_pow_left₀ hp.le ht.1 _
  have h₂ : t^2≤32 := by rw [←strong_sq];exact pow_le_pow_left₀ ht'.le ht.2 _
  have hsq := Real.sq_sqrt (show 0≤t^2-16 by linarith only [h₁])
  have h := Real.sqrt_nonneg (t^2-16)
  unfold unitPt peel
  constructor <;> nlinarith only [h,h₁,h₂,hsq]

theorem intensity_peel (ht : t∈Set.Icc weak strong) : intensity (peel t)=t := by
  have hp : 0<weak := by linarith only [window_bounds]
  have ht' : 0<t := hp.trans_le ht.1
  have h₁ : 20≤t^2 := by rw [←weak_sq];exact pow_le_pow_left₀ hp.le ht.1 _
  have hsq := Real.sq_sqrt (show 0≤t^2-16 by linarith only [h₁])
  rw [←sq_eq_sq₀ (intensity_pos _).le ht'.le,intensity_sq]
  unfold scaleAt ripple peel
  linarith only [hsq]

theorem intensity_inside (hx : unitPt x) : intensity x∈Set.Icc weak strong := by
  have hi := intensity_pos x
  have hs := intensity_sq x
  have hm := scale_range hx
  constructor
  · nlinarith only [hi,hs,hm,weak_sq]
  nlinarith only [hi,hs,hm,strong_sq,window_bounds]

theorem peel_intensity (hx : unitPt x) : peel (intensity x)=x := by
  unfold peel
  rw [intensity_sq,add_sub_cancel_left,Real.sqrt_sq
    (show 0≤scaleAt x by linarith only [scale_range hx])]
  unfold scaleAt ripple
  ring

theorem peel_mono {u : ℝ} (ht : t∈Set.Icc weak strong) (hu : u∈Set.Icc weak strong)
    (h : t≤u) : peel t≤peel u := by
  by_contra! hh
  have hv := (intensity_diff (peel_unit ht) (peel_unit hu) hh.le).1
  rw [intensity_peel ht,intensity_peel hu] at hv
  linarith only [h,hh,hv]

def cutAt (A : OrderedLoud) (k i : ℕ) := peel (edgeAt A k i)

theorem cut_unit (A : OrderedLoud) (k i : ℕ) : unitPt (cutAt A k i) :=
  peel_unit (edge_inside _ _ _)

theorem cut_asc (A : OrderedLoud) (k : ℕ) : Monotone (cutAt A k) :=
  fun _ _ h => peel_mono (edge_inside _ _ _) (edge_inside _ _ _) (edge_asc _ _ h)

theorem cut_left (A : OrderedLoud) (k : ℕ) : cutAt A k 0=0 := by
  have h : intensity 0=weak := by
    rw [←sq_eq_sq₀ (intensity_pos _).le (show 0≤weak by linarith only [window_bounds]),
      intensity_sq,weak_sq]
    norm_num [scaleAt,ripple]
  rw [cutAt,edge_first,←h,peel_intensity ⟨le_rfl,zero_le_one⟩]

theorem cut_right (A : OrderedLoud) (k : ℕ) : cutAt A k (k+1)=1 := by
  have h : intensity 1=strong := by
    rw [←sq_eq_sq₀ (intensity_pos _).le (show 0≤strong by linarith only [window_bounds]),
      intensity_sq,strong_sq]
    norm_num [scaleAt,ripple]
  rw [cutAt,edge_last,←h,peel_intensity ⟨zero_le_one,le_rfl⟩]

end WindowInverse

section PaneBound

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}
  {M K L : Type} {D : SDevice M K L} {m : M} {e s online : Bool} {I : Panel M}


theorem pane_bound (H : ListsLoud D A k) (hm : properly D m) (e : Bool)
    (hi : i≤k) (hx : unitPt x)
    (ht : intensity x∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1))) :
    pane A i (intensity x)≤gap x e (testRow D m) := by
  let f (p : Key) := H.mark (readCode D m p)
  have hf : Function.Injective f := H.distinct.comp (key_injective hm)
  let S := Finset.univ.image f
  have hs : S.card=4 := by rw [Finset.card_image_of_injective _ hf,Finset.card_univ,key_card]
  have hw (j) (hj : j∈S) : j<k+4 := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hj
    exact H.within _
  apply (closest_four hs hw hi ht).trans
  rw [div_le_iff₀ (by norm_num)]
  apply le_trans _ (by linarith only [radial_bill D m e hx] :
    billAt D m (intensity x)≤gap x e (testRow D m)*4)
  unfold S billAt
  rw [Finset.sum_image hf.injOn]
  apply Finset.sum_le_sum
  intro p _
  rw [show f p=H.mark (readCode D m p) from rfl,H.exactAt]
  exact shut_square (intensity_inside hx) _

theorem pane_available (H : ListsLoud D A k) (hs : spans I s)
    (hp : rawPriced I D C) (hc : C≤1) (hi : i≤k)
    (ht : t∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1))) :
    pane A i t≤C := by
  have hd : t ∈ Set.Icc weak strong :=
    ⟨(edge_inside A k i).1.trans ht.1,ht.2.trans (edge_inside A k (i+1)).2⟩
  obtain ⟨m,hm⟩ := hs true (Or.inr rfl) _ (peel_unit hd)
  have hh := raw_cost hp hm
  have hv := correctly_keyed (peel_unit hd) (hh.trans hc)
  rw [←intensity_peel hd]
  exact (pane_bound H hv true hi (peel_unit hd) (by rw [intensity_peel hd];exact ht)).trans hh

theorem necessary_windows (H : ListsLoud D A k) (hs : spans I s)
    (hp : rawPriced I D C) (hc : C≤1) : pricedWindows A k C := by
  intro i hi
  have he := edge_asc A k (show i≤ i+1 by omega)
  exact ⟨pane_available H hs hp hc hi ⟨le_rfl,he⟩,pane_available H hs hp hc hi ⟨he,le_rfl⟩⟩

end PaneBound

section Compulsory

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}
  {M K L : Type} {D : SDevice M K L} {m : M} {e s online : Bool} {I : Panel M}


theorem finite_digits_rational {E : Finset ℝ} (h : ∀ i,stripDigit x i∈E) :
    ∃ q : ℚ,(q:ℝ)=x := by
  by_contra hx
  have hi : Function.Injective (stripDigit x) := by
    intro i j h
    rcases lt_trichotomy i j with he|he|he
    · exact (hx (same_tail_rational he h)).elim
    · exact he
    exact (hx (same_tail_rational he h.symm)).elim
  have hs : (Finset.range (E.card+1)).image (stripDigit x) ⊆ E := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact h i
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_range] at hc
  omega

theorem cut_rational [Fintype M] (hs : spans I s) (ho : stable I s)
    (he : enabled s e) (hx : unitPt x) (hb : blocked I e x 0) :
    ∃ q : ℚ,(q:ℝ)=x := by
  rcases hx.2.eq_or_lt with hg|hg
  · exact ⟨1,by rw [hg,Rat.cast_one]⟩
  apply finite_digits_rational (E:=insert 0 (ends I e))
  intro j
  obtain ⟨ha,ht⟩ := digit_bounds x j
  rcases ha.eq_or_lt with hf|hf
  · exact Finset.mem_insert.mpr (Or.inl hf.symm)
  have hd := blocked_self ho he hb hx.1 hg j
  rw [mul_zero] at hd
  exact Finset.mem_insert_of_mem (pays_exact hs he hd hf ht.le)

def windowPlaces (A : OrderedLoud) (k : ℕ) (C : ℝ) :=
  ∀ i,i≤k → ∀ t∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1)),
    pane A i t=C → ∃ q : ℚ,(q:ℝ)=peel t

theorem pane_blocked (H : ListsLoud D A k) (hp : rawPriced I D C) (hc : C≤1)
    (hi : i≤k) (ht : t∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1)))
    (hw : pane A i t=C) (e : Bool) : blocked I e (peel t) 0 := by
  have hd : t∈Set.Icc weak strong :=
    ⟨(edge_inside A k i).1.trans ht.1,ht.2.trans (edge_inside A k (i+1)).2⟩
  intro m u v hu hv ha hb
  rw [sub_zero] at ha
  rw [add_zero] at hb
  obtain ⟨hl,_,_,h₁,_⟩ := hp m e hu.1
  have hm := correctly_keyed hl (h₁.trans hc)
  have hh := pane_bound H hm e hi (peel_unit hd) (by rw [intensity_peel hd];exact ht)
  rw [intensity_peel hd,hw] at hh
  have g := gap_interval (raw_cost hp hu) (raw_cost hp hv) ⟨ha.le,hb.le⟩
  linarith only [hh,g,mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

theorem ordered_lower {m b : ℕ} (hc : C≤1) (h : affordable online s m b (k+4) C) :
    ∃ A,pricedWindows A k C ∧ (online=true → windowPlaces A k C) := by
  obtain ⟨M,K,L,_,_,_,D,_,_,hk,hD⟩ := h
  obtain ⟨A,⟨H⟩⟩ := sorted_loud D hk
  obtain ⟨I,hs,ho,hp⟩ := raw_envelope hD
  refine ⟨A,necessary_windows H hs hp hc,?_⟩
  intro h i hi t ht hw
  have hd : t∈Set.Icc weak strong :=
    ⟨(edge_inside A k i).1.trans ht.1,ht.2.trans (edge_inside A k (i+1)).2⟩
  exact cut_rational hs (ho h) (e:=true) (Or.inr rfl) (peel_unit hd)
    (pane_blocked H hp hc hi ht hw true)

end Compulsory

section WindowColor

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


def fourIndex := Fintype.equivFinOfCardEq key_card

def ink (j : ℕ) := fourIndex.symm ⟨j%4,by omega⟩

def pick (i : ℕ) (p : Key) :=
  i+(((fourIndex p).val+4-i%4)%4)

theorem pick_in (i : ℕ) (p : Key) : pick i p∈winset i := by
  rw [winset,Finset.mem_Ico,pick]
  omega

theorem ink_pick (i : ℕ) (p : Key) : ink (pick i p)=p := by
  unfold ink
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  change pick i p%4=(fourIndex p).val
  have hp := (fourIndex p).isLt
  rw [pick]
  omega

theorem pick_inj (i : ℕ) : Function.Injective (pick i) :=
  Function.LeftInverse.injective (g:=ink) (ink_pick i)

theorem pick_set (i : ℕ) : Finset.univ.image (pick i)=winset i := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hj
    exact pick_in _ _
  rw [Finset.card_image_of_injective _ (pick_inj _),Finset.card_univ,key_card,winset_card]

theorem keyed_pane (A : OrderedLoud) (i : ℕ) (t : ℝ) :
    pane A i t=(∑ p : Key,(A.v (pick i p)-t)^2)/4 := by
  rw [pane,←pick_set,Finset.sum_image (pick_inj i).injOn]

def windowName (i : Fin (k+1)) (p : Key) : Fin (k+4) :=
  ⟨pick i.val p,by
    have h := (Finset.mem_Ico.mp (pick_in i.val p)).2
    omega⟩

def colored (A : OrderedLoud) (l : Fin (k+4)) : Report :=
  promised (ink l.val).1 (A.v l.val) (ink l.val).2

theorem read_colored (A : OrderedLoud) (i : Fin (k+1)) (p : Key) :
    colored A (windowName i p)=promised p.1 (A.v (pick i.val p)) p.2 := by
  simp only [colored,windowName,ink_pick]

end WindowColor

section WindowRow

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem radial_steer (x : ℝ) (ht : unitPt t) :
    2*(intensity x-alignment x t)≤(x-t)^2 := by
  have h₁ := intensity_sq x
  have h₂ := intensity_sq t
  have h₃ : intensity t*alignment x t=16+scaleAt x*scaleAt t := by
    rw [alignment,mul_div_cancel₀ _ (intensity_pos _).ne']
  have h₄ : 2*intensity t*(intensity x-alignment x t)=
      4*(x-t)^2-(intensity x-intensity t)^2 := by
    rw [scale_line] at h₁ h₂
    rw [scale_line,scale_line] at h₃
    linarith only [h₁,h₂,h₃]
  apply le_of_mul_le_mul_left _ (intensity_pos t)
  linarith only [h₄,sq_nonneg (intensity x-intensity t),
    mul_le_mul_of_nonneg_right (intensity_range ht).1 (sq_nonneg (x-t))]

theorem keyed_square (x : ℝ) (ht : unitPt t) (e z y : Bool) (u : ℝ)
    (hu : u∈Set.Icc weak strong) :
    squareFee x e axis z (aimAt e z (ripple t)) y (promised z u y)≤
      (u-intensity x)^2+6*(x-t)^2 := by
  have hl : 0≤u := by linarith only [hu.1,window_bounds]
  have hh : u≤6 := hu.2.trans window_bounds.2.2.le
  have he := (mul_le_mul_of_nonneg_left (radial_steer x ht) hl).trans
    (mul_le_mul_of_nonneg_right hh (sq_nonneg (x-t)))
  rw [squareFee,alignment_exact]
  simp only [promised,axis]
  linarith only [he,intensity_sq x,sg_sq z,
    congrArg (fun a : ℝ => u^2*a) (sg_sq y),
    congrArg (fun a : ℝ => u*a*alignment x t) (sg_sq y)]

def windowTest (A : OrderedLoud) (e : Bool) (i : ℕ) (t : ℝ) : Test where
  a := axis
  b z := aimAt e z (ripple t)
  output z y := promised z (A.v (pick i (z,y))) y

theorem keyed_error (A : OrderedLoud) (e : Bool) (i : ℕ) (x : ℝ) (ht : unitPt t) :
    gap x e (windowTest A e i t)≤pane A i (intensity x)+6*(x-t)^2 := by
  have hh (z y : Bool) := keyed_square x ht e z y (A.v (pick i (z,y))) (A.inside _)
  rw [keyed_pane,Fintype.sum_prod_type]
  simp only [gap,fair,chargeZ,windowTest,Fintype.sum_bool]
  linarith only [hh true true,hh true false,hh false true,hh false false]

def windowDevice {M : Type} (A : OrderedLoud) (s : Bool) (f : M → Fin (k+1) × ℝ) :
    SDevice (Context s × M) ((Context s × M) × Bool) (Fin (k+4)) where
  first _ := axis
  write m z := (m,z)
  next j := aimAt j.1.1.val j.2 (ripple (f j.1.2).2)
  save j y := windowName (f j.1.2).1 (j.2,y)
  answer := colored A

theorem window_row {M : Type} {s : Bool} (A : OrderedLoud) (e : Context s)
    (f : M → Fin (k+1) × ℝ) (m : M) : testRow (windowDevice A s f) (e,m)=
    windowTest A e.val (f m).1.val (f m).2 := by
  unfold testRow windowTest
  rw [Test.mk.injEq]
  refine ⟨rfl,rfl,?_⟩
  funext z y
  exact read_colored A _ (z,y)

end WindowRow

section PaneSpring

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem expand_four (i : ℕ) (f : ℕ → ℝ) :
    ∑ j∈winset i,f j=f i+f (i+1)+f (i+2)+f (i+3) := by
  unfold winset
  rw [Finset.sum_Ico_succ_top (a:=i) (b:=i+3) (by omega),
    Finset.sum_Ico_succ_top (a:=i) (b:=i+2) (by omega),
    Finset.sum_Ico_succ_top (a:=i) (b:=i+1) (by omega)]
  simp

theorem pane_formula (A : OrderedLoud) (i : ℕ) (u v t : ℝ) :
    (v-u)*(pane A i t+(t-u)*(v-t))=(v-t)*pane A i u+(t-u)*pane A i v := by
  simp only [pane,expand_four]
  ring

theorem pane_slack {u v : ℝ} (hu : pane A i u≤C) (hv : pane A i v≤C)
    (ht : t ∈ Set.Icc u v) : pane A i t+(t-u)*(v-t)≤C := by
  rcases (ht.1.trans ht.2).eq_or_lt with he|he
  · have hh := le_antisymm ht.1 (ht.2.trans he.symm.le)
    rw [←hh,sub_self,zero_mul,add_zero]
    exact hu
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  rw [pane_formula]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.1)]

theorem intensity_asc {y : ℝ} (hx : unitPt x) (hy : unitPt y) (h : x≤y) :
    intensity x≤ intensity y := by linarith only [(intensity_diff hy hx h).1,h]

theorem piece_slack (h : pricedWindows A k C) (hi : i≤k)
    (hx : x∈Set.Icc (cutAt A k i) (cutAt A k (i+1))) :
    pane A i (intensity x)+4/9*(x-cutAt A k i)*(cutAt A k (i+1)-x)≤C := by
  have hl := cut_unit A k i
  have hr := cut_unit A k (i+1)
  have hy : unitPt x := ⟨hl.1.trans hx.1,hx.2.trans hr.2⟩
  have hh := mul_le_mul (intensity_diff hy hl hx.1).1 (intensity_diff hr hy hx.2).1
    (show 0≤2/3*(cutAt A k (i+1)-x) by linarith only [hx.2])
    (sub_nonneg.mpr (intensity_asc hl hy hx.1))
  have hv : intensity x∈Set.Icc (intensity (cutAt A k i)) (intensity (cutAt A k (i+1))) :=
    ⟨intensity_asc hl hy hx.1,intensity_asc hy hr hx.2⟩
  have he (j : ℕ) : intensity (cutAt A k j)=edgeAt A k j := intensity_peel (edge_inside _ _ _)
  rw [he,he] at hh hv
  linarith only [hh,pane_slack (h i hi).1 (h i hi).2 hv]

end PaneSpring

end Feedback

#print axioms Feedback.window_bounds
#print axioms Feedback.shut_in
#print axioms Feedback.shut_square
#print axioms Feedback.seam_between
#print axioms Feedback.seam_asc
#print axioms Feedback.edge_inside
#print axioms Feedback.edge_asc
#print axioms Feedback.edge_first
#print axioms Feedback.edge_last
#print axioms Feedback.winset_card
#print axioms Feedback.before_wins
#print axioms Feedback.after_wins
#print axioms Feedback.equal_exchange
#print axioms Feedback.closest_four
#print axioms Feedback.reorder_loud
#print axioms Feedback.sorted_loud
#print axioms Feedback.peel_unit
#print axioms Feedback.intensity_peel
#print axioms Feedback.intensity_inside
#print axioms Feedback.peel_intensity
#print axioms Feedback.peel_mono
#print axioms Feedback.cut_unit
#print axioms Feedback.cut_asc
#print axioms Feedback.cut_left
#print axioms Feedback.cut_right
#print axioms Feedback.pane_bound
#print axioms Feedback.pane_available
#print axioms Feedback.necessary_windows
#print axioms Feedback.finite_digits_rational
#print axioms Feedback.cut_rational
#print axioms Feedback.pane_blocked
#print axioms Feedback.ordered_lower
#print axioms Feedback.pick_in
#print axioms Feedback.ink_pick
#print axioms Feedback.pick_inj
#print axioms Feedback.pick_set
#print axioms Feedback.keyed_pane
#print axioms Feedback.read_colored
#print axioms Feedback.radial_steer
#print axioms Feedback.keyed_square
#print axioms Feedback.keyed_error
#print axioms Feedback.window_row
#print axioms Feedback.expand_four
#print axioms Feedback.pane_formula
#print axioms Feedback.pane_slack
#print axioms Feedback.intensity_asc
#print axioms Feedback.piece_slack
