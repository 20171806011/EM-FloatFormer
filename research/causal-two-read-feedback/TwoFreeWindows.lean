import TwoMaterial
import Mathlib.Analysis.LocallyConvex.Separation

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Unordered

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

def freePane (V : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  (∑ j∈winset i,(V j-t)^2)/4

def freeEdge (V : ℕ → ℝ) (k i : ℕ) :=
  gateForm k i (0,V)

def freePrice (V : ℕ → ℝ) (k : ℕ) (C : ℝ) :=
  ∀ i,i≤k → freePane V i (freeEdge V k i)≤C ∧ freePane V i (freeEdge V k (i+1))≤C

theorem from_ordered (h : pricedWindows A k C) : freePrice A.v k C := h

theorem free_formula (V : ℕ → ℝ) (i : ℕ) (u v t : ℝ) :
    (v-u)*(freePane V i t+(t-u)*(v-t))=
      (v-t)*freePane V i u+(t-u)*freePane V i v := by
  simp only [freePane,expand_four]
  ring

theorem free_hit (h : freePrice V k C) (ht : t∈Set.Icc weak strong) :
    ∃ i,i≤k ∧ freePane V i t≤C := by
  have ha : freeEdge V k 0=weak := rfl
  have hb : freeEdge V k (k+1)=strong := by simp [freeEdge,gateForm]
  rcases ht.2.eq_or_lt with hh|hh
  · rw [hh,←hb]
    exact ⟨k,le_rfl,(h k le_rfl).2⟩
  obtain ⟨i,hi,h₁,h₂⟩ := adjacent_interval (freeEdge V k) (k+1)
    (ha.trans_le ht.1) (hh.trans_eq hb.symm)
  have hg : i≤k := by omega
  obtain ⟨hu,hv⟩ := h i hg
  have hx := sub_nonneg.mpr h₁
  have hy := sub_nonneg.mpr h₂.le
  refine ⟨i,hg,(le_add_of_nonneg_right (mul_nonneg hx hy)).trans ?_⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h₁.trans_lt h₂))
  rw [free_formula]
  linarith only [mul_le_mul_of_nonneg_left hu hy,mul_le_mul_of_nonneg_left hv hx]

def rawDevice (V : ℕ → ℝ) (k : ℕ) : SDevice Unit Unit (Fin (k+4)) where
  first _ := axis
  write _ _ := ()
  next _ := axis
  save _ _ := ⟨0,by omega⟩
  answer l := (0,shut (V l.val))

theorem shut_fixed (x : ℝ) :
    shut |shut x|=shut x := by
  have h := shut_in x
  rw [abs_of_nonneg (by linarith only [window_bounds,h]),shut,
    max_eq_right h.1,min_eq_right h.2]

theorem rearranged (V : ℕ → ℝ) (k : ℕ) :
    ∃ (A : OrderedLoud) (d : ℕ → ℕ),
      (∀ i,i<k+4 → A.v (d i)=shut (V i)) ∧
      (∀ i,i<k+4 → d i<k+4) ∧
      (∀ i j,i<k+4 → j<k+4 → d i=d j → i=j) := by
  obtain ⟨A,⟨H⟩⟩ := sorted_loud (rawDevice V k) (Fintype.card_fin (k+4)).le
  let d (i) := if hi : i<k+4 then H.mark ⟨i,hi⟩ else 0
  refine ⟨A,d,?_,?_,?_⟩
  · intro i hi
    rw [show d i=H.mark ⟨i,hi⟩ by simp [d,hi],H.exactAt]
    exact shut_fixed _
  · intro i hi
    rw [show d i=H.mark ⟨i,hi⟩ by simp [d,hi]]
    exact H.within _
  intro i j hi hj he
  simp only [d,dite_eq_left hi,dite_eq_left hj] at he
  exact congrArg Fin.val (H.distinct he)

end Unordered

section SlotFloor

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

theorem reorder_price (h : freePrice V k C) : ∃ A,pricedWindows A k C := by
  obtain ⟨A,d,hd,hw,hj⟩ := rearranged V k
  have hh (i : ℕ) (hi : i≤k) (t : ℝ)
      (ht : t∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1))) : pane A i t≤C := by
    have hs : t∈Set.Icc weak strong :=
      ⟨(edge_inside A k i).1.trans ht.1,ht.2.trans (edge_inside A k (i+1)).2⟩
    obtain ⟨l,hl,hf⟩ := free_hit h hs
    have h₀ (j) (h : j∈winset l) : j<k+4 := by
      have hv := Finset.mem_Ico.mp h
      omega
    have hu : Set.InjOn d (winset l) := fun a ha b hb he => hj a b (h₀ _ ha) (h₀ _ hb) he
    have h₁ : ((winset l).image d).card=4 := by
      rw [Finset.card_image_of_injOn hu,winset_card]
    have h₂ (j) (hm : j∈(winset l).image d) : j<k+4 := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
      exact hw q (h₀ _ hq)
    refine (closest_four h₁ h₂ hi ht).trans (le_trans ?_ hf)
    rw [Finset.sum_image hu]
    unfold freePane
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine Finset.sum_le_sum fun j hm => ?_
    rw [hd j (h₀ j hm)]
    exact shut_square hs _
  refine ⟨A,fun i hi => ?_⟩
  have he := edge_asc A k (show i≤ i+1 by omega)
  exact ⟨hh i hi _ ⟨le_rfl,he⟩,hh i hi _ ⟨he,le_rfl⟩⟩

theorem free_floor (h : freePrice V k C) : leastLoud k≤C := by
  obtain ⟨_,hp⟩ := reorder_price h
  exact (least_loud k).2.2 _ _ hp

abbrev Slot (k : ℕ) := Fin (k+1) × Bool

def lip {k : ℕ} (r : Slot k) := if r.2 then r.1.val+1 else r.1.val

def quadRow (V : ℕ → ℝ) (r : Slot k) := freePane V r.1.val (freeEdge V k (lip r))

theorem slot_iff (V : ℕ → ℝ) (k : ℕ) (C : ℝ) :
    freePrice V k C ↔ ∀ r : Slot k,quadRow V r≤C := by
  constructor
  · rintro h ⟨i,z⟩
    have hh := h i.val (by omega)
    cases z
    · exact hh.1
    exact hh.2
  intro h i hi
  exact ⟨h (⟨i,by omega⟩,false),h (⟨i,by omega⟩,true)⟩

theorem slot_max (V : ℕ → ℝ) (k : ℕ) :
    ∃ r : Slot k,leastLoud k≤quadRow V r := by
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun t : Slot k => quadRow V t)
    Finset.univ_nonempty
  exact ⟨r,free_floor ((slot_iff V k _).2 (fun t => hr t (Finset.mem_univ t)))⟩

end SlotFloor

section SlotConvex

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

theorem free_linear (V U : ℕ → ℝ) (k i : ℕ) (u : ℝ) :
    freeEdge (fun j => (1-u)*V j+u*U j) k i=
    (1-u)*freeEdge V k i+u*freeEdge U k i := by
  unfold freeEdge gateForm
  split_ifs <;> ring

theorem free_jensen (V U : ℕ → ℝ) (r : Slot k) (hu : 0≤u) (hv : u≤1) :
    quadRow (fun j => (1-u)*V j+u*U j) r≤(1-u)*quadRow V r+u*quadRow U r := by
  unfold quadRow freePane
  rw [free_linear]
  simp only [←mul_div_assoc,Finset.mul_sum,←add_div,←Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun l _ => ?_
  linarith only [mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv))
    (sq_nonneg ((V l-freeEdge V k (lip r))-(U l-freeEdge U k (lip r))))]

def quadUp (k : ℕ) := {y : Slot k → ℝ | ∃ V,∀ r : Slot k,quadRow V r≤y r}

def strictBox {S : Type} (C : ℝ) := {y : S → ℝ | ∀ r,y r<C}

theorem upper_convex (k : ℕ) : Convex ℝ (quadUp k) := by
  rintro x ⟨V,hV⟩ y ⟨U,hU⟩ a b ha hb he
  rw [show a=1-b by linarith only [he]]
  refine ⟨fun j => (1-b)*V j+b*U j,fun r => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (free_jensen V U r hb (by linarith only [ha,he])).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hV r) (by linarith only [ha,he]))
      (mul_le_mul_of_nonneg_left (hU r) hb))

theorem lower_convex {S : Type} (C : ℝ) : Convex ℝ (strictBox (S:=S) C) := by
  intro x hx y hy a b ha hb he i
  have h₁ := hx i
  have h₂ := hy i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases ha.eq_or_lt with hh|hh
  · rw [←hh,show b=1 by linarith only [he,hh],zero_mul,zero_add,one_mul]
    exact h₂
  linarith only [mul_lt_mul_of_pos_left h₁ hh,mul_le_mul_of_nonneg_left h₂.le hb,
    congrArg (fun t : ℝ => t*C) he]

theorem lower_open {S : Type} [Finite S] (C : ℝ) :
    IsOpen (strictBox (S:=S) C) := by
  rw [show strictBox (S:=S) C=⋂ i : S,{y : S → ℝ | y i<C} by
    ext x;simp [strictBox]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const

theorem below_disjoint (k : ℕ) :
    Disjoint (strictBox (leastLoud k)) (quadUp k) := by
  apply Set.disjoint_left.mpr
  rintro y hy ⟨V,hV⟩
  obtain ⟨r,hr⟩ := slot_max V k
  exact (not_lt.mpr (hr.trans (hV r))) (hy r)

end SlotConvex

section FlagRead

variable {S : Type} [Fintype S] [DecidableEq S]

def flag (i : S) : S → ℝ := fun j => if j=i then 1 else 0

theorem flag_decomposition (x : S → ℝ) :
    ∑ i : S,x i • flag i=x := by
  ext j
  simp [Finset.sum_apply,flag]

theorem flag_read (f : (S → ℝ) →L[ℝ] ℝ) (x : S → ℝ) :
    ∑ i : S,f (flag i)*x i=f x := by
  calc
    _=f (∑ i : S,x i • flag i) := by
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _=_ := by rw [flag_decomposition]

omit [Fintype S] [DecidableEq S] in
theorem exact_level {C u : ℝ} (hc : 0<C) (f : (S → ℝ) →L[ℝ] ℝ)
    (hs : ∀ y∈strictBox C,f y<u) (hv : u≤f (fun _ => C)) :
    0<f 1 ∧ f (fun _ => C)=u := by
  have hu : 0<u := by simpa only [map_zero] using hs 0 (fun _ => hc)
  have he (t : ℝ) : f (fun _ => t)=t*f 1 := by
    rw [show (fun _ : S => t)=t • (1 : S → ℝ) by ext;simp,map_smul,smul_eq_mul]
  have ht := hv
  rw [he] at ht
  have hp : 0<f 1 := by
    by_contra! hn
    linarith only [hu,ht,mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  refine ⟨hp,le_antisymm ?_ hv⟩
  rw [he]
  by_contra! hn
  have hh : u/f 1<C := (div_lt_iff₀ hp).mpr hn
  have h₁ := hs (fun _ => u/f 1) (fun _ => hh)
  rw [he,div_mul_cancel₀ _ hp.ne'] at h₁
  exact lt_irrefl _ h₁

def distribution (w : S → ℝ) := (∀ i,0≤w i) ∧ ∑ i,w i=1

theorem pmf_normalize (f : (S → ℝ) →L[ℝ] ℝ) (hf : 0<f 1)
    (hn : ∀ i,0≤f (flag i)) : distribution (fun i => f (flag i)/f 1) := by
  refine ⟨fun i => div_nonneg (hn _) hf.le,?_⟩
  rw [←Finset.sum_div]
  have he := flag_read f 1
  simp only [Pi.one_apply,mul_one] at he
  rw [he,div_self hf.ne']

theorem pmf_lower (f : (S → ℝ) →L[ℝ] ℝ) (hf : 0<f 1)
    (C : ℝ) (x : S → ℝ) (h : f (fun _ => C)≤f x) :
    C≤∑ i,f (flag i)/f 1*x i := by
  simp only [div_mul_eq_mul_div,←Finset.sum_div,flag_read]
  rw [le_div_iff₀ hf]
  rw [show (fun _ : S => C)=C • (1 : S → ℝ) by ext;simp,map_smul,smul_eq_mul] at h
  exact h

end FlagRead

section LoudDual

variable {A : OrderedLoud} {V U : ℕ → ℝ} {k i j m l : ℕ} {C u t : ℝ}

variable {w : Slot k → ℝ}

def lsFee (w : Slot k → ℝ) (V : ℕ → ℝ) := ∑ r : Slot k,w r*quadRow V r

def minorant (w : Slot k → ℝ) (C : ℝ) := distribution w ∧ ∀ V,C≤lsFee w V

theorem upper_const (k : ℕ) : (fun _ => leastLoud k)∈quadUp k := by
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  exact ⟨A.v,(slot_iff _ _ _).1 (from_ordered hA)⟩

theorem exact_minorant (k : ℕ) : ∃ w : Slot k → ℝ,minorant w (leastLoud k) := by
  obtain ⟨f,u,hs,ht⟩ := geometric_hahn_banach_open (lower_convex _) (lower_open _)
    (upper_convex k) (below_disjoint k)
  obtain ⟨hf,he⟩ := exact_level (loud_band k).1 f hs (ht _ (upper_const k))
  have hn (r : Slot k) : 0≤f (flag r) := by
    obtain ⟨V,hV⟩ := upper_const k
    have hh : ((fun _ => leastLoud k)+flag r)∈quadUp k := by
      refine ⟨V,fun t => (hV t).trans (le_add_of_nonneg_right ?_)⟩
      change 0≤flag r t
      unfold flag
      split <;> norm_num
    have ha := ht _ hh
    rw [map_add,he] at ha
    exact nonneg_of_le_add_right ha
  refine ⟨_,pmf_normalize f hf hn,fun V => pmf_lower f hf _ _ ?_⟩
  rw [he]
  exact ht _ ⟨V,fun _ => le_rfl⟩

theorem average_bound (hw : distribution w) (h : freePrice V k C) :
    lsFee w V≤C := by
  calc
    _ ≤ ∑ r,w r*C := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((slot_iff _ _ _).1 h r) (hw.1 r)
    _ = C := by rw [←Finset.sum_mul,hw.2,one_mul]

theorem dual_bound (h : minorant w C) : C≤leastLoud k := by
  obtain ⟨A,hA⟩ := (least_loud k).2.1
  exact (h.2 _).trans (average_bound h.1 (from_ordered hA))

theorem strong_dual (k : ℕ) (C : ℝ) :
    C≤leastLoud k ↔ ∃ w : Slot k → ℝ,minorant w C := by
  constructor
  · intro hc
    obtain ⟨w,h⟩ := exact_minorant k
    exact ⟨w,h.1,fun V => hc.trans (h.2 V)⟩
  rintro ⟨_,h⟩
  exact dual_bound h

theorem positive_active (h : minorant w (leastLoud k)) (hV : freePrice V k (leastLoud k))
    {r : Slot k} (hr : 0<w r) : quadRow V r=leastLoud k := by
  have hs := (slot_iff _ _ _).1 hV
  apply le_antisymm (hs r)
  by_contra! hn
  have he : lsFee w V< ∑ j,w j*leastLoud k := by
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hs j) (h.1.1 j))
      ⟨r,Finset.mem_univ _,mul_lt_mul_of_pos_left hn hr⟩
  rw [←Finset.sum_mul,h.1.2,one_mul] at he
  exact (not_lt.mpr (h.2 V)) he

end LoudDual

end Feedback

#print axioms Feedback.from_ordered
#print axioms Feedback.free_formula
#print axioms Feedback.free_hit
#print axioms Feedback.shut_fixed
#print axioms Feedback.rearranged
#print axioms Feedback.reorder_price
#print axioms Feedback.free_floor
#print axioms Feedback.slot_iff
#print axioms Feedback.slot_max
#print axioms Feedback.free_linear
#print axioms Feedback.free_jensen
#print axioms Feedback.upper_convex
#print axioms Feedback.lower_convex
#print axioms Feedback.lower_open
#print axioms Feedback.below_disjoint
#print axioms Feedback.flag_decomposition
#print axioms Feedback.flag_read
#print axioms Feedback.exact_level
#print axioms Feedback.pmf_normalize
#print axioms Feedback.pmf_lower
#print axioms Feedback.upper_const
#print axioms Feedback.exact_minorant
#print axioms Feedback.average_bound
#print axioms Feedback.dual_bound
#print axioms Feedback.strong_dual
#print axioms Feedback.positive_active
