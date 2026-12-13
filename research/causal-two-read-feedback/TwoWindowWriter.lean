import TwoWindows
import TwoCycles

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section WindowSlices

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ} {u v a b : ℝ}


def strand (u v : ℝ) (j : ℕ) := u+(j:ℝ)*(v-u)/16

def steer (u v : ℝ) (j : ℕ) :=
  if j=15 then strand u v (j+1) else strand u v j

theorem strand_first (u v : ℝ) : strand u v 0=u := by simp [strand]
theorem strand_last (u v : ℝ) : strand u v 16=v := by unfold strand;push_cast;ring

theorem strand_inside (h : u≤v) (hj : j≤16) :
    strand u v j∈Set.Icc u v := by
  have hh : (j:ℝ)≤16 := by exact_mod_cast hj
  have hp : 0≤(j:ℝ) := by positivity
  unfold strand
  constructor <;> linarith only [mul_nonneg hp (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h)]

theorem steer_inside (h : u≤v) (hj : j<16) :
    steer u v j∈Set.Icc u v := by
  unfold steer
  split <;> exact strand_inside h (by omega)

theorem strand_clearance (h : u<v) (hl : 0<j) (hr : j<16) :
    6*((v-u)/16)^2<4/9*(strand u v j-u)*(v-strand u v j) := by
  have ha : (1:ℝ)≤j := by exact_mod_cast hl
  have hb : (j:ℝ)≤15 := by exact_mod_cast (show j≤15 by omega)
  have hc : 6<4/9*(j:ℝ)*(16-j) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have ht := mul_lt_mul_of_pos_right hc (sq_pos_of_pos (show 0<(v-u)/16 by
    linarith only [h]))
  unfold strand
  linarith only [ht]

theorem steer_corner (h : u≤v) (hj : j<16) (ht : t=strand u v j ∨ t=strand u v (j+1)) :
    t=steer u v j ∨ 6*(t-steer u v j)^2<4/9*(t-u)*(v-t) := by
  rcases h.eq_or_lt with rfl | h
  · left
    simp [steer,strand] at ht ⊢
    exact ht
  rw [steer]
  by_cases he : j=15
  · rw [ite_eq_left he]
    rcases ht with rfl|ht
    · right
      rw [show strand u v j-strand u v (j+1)= -((v-u)/16) by
        unfold strand;push_cast;ring,neg_sq]
      exact strand_clearance h (by omega) hj
    exact Or.inl ht
  rw [ite_eq_right he]
  rcases ht with ht|rfl
  · exact Or.inl ht
  right
  rw [show strand u v (j+1)-strand u v j=(v-u)/16 by unfold strand;push_cast;ring]
  exact strand_clearance h (by omega) (by omega)

abbrev Slice (k : ℕ) := Fin (k+1) × Fin 16

def limb (A : OrderedLoud) (k i j : ℕ) :=
  strand (cutAt A k i) (cutAt A k (i+1)) j

def helm (A : OrderedLoud) (k i j : ℕ) :=
  steer (cutAt A k i) (cutAt A k (i+1)) j

def pointAtSlice (A : OrderedLoud) (p : Slice k) : Fin (k+1) × ℝ :=
  (p.1,helm A k p.1.val p.2.val)

end WindowSlices

section SafeSlice

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ} {u v a b : ℝ}


def goodEnd (online : Bool) (x y C : ℝ) :=
  y≤C ∧ (online=true → y=C → ∃ q : ℚ,(q:ℝ)=x)

theorem cut_in (h : x∈Set.Icc (cutAt A k i) (cutAt A k (i+1))) : unitPt x :=
  ⟨(cut_unit _ _ _).1.trans h.1,h.2.trans (cut_unit _ _ _).2⟩

theorem between_cuts (h : x∈Set.Icc (cutAt A k i) (cutAt A k (i+1))) :
    intensity x∈Set.Icc (edgeAt A k i) (edgeAt A k (i+1)) := by
  have ha := intensity_asc (cut_unit A k i) (cut_in h) h.1
  have hb := intensity_asc (cut_in h) (cut_unit A k (i+1)) h.2
  have he (j : ℕ) : intensity (cutAt A k j)=edgeAt A k j :=
    intensity_peel (edge_inside _ _ _)
  rw [he] at ha hb
  exact ⟨ha,hb⟩

theorem slice_end {online : Bool} (h : pricedWindows A k C)
    (ho : online=true → windowPlaces A k C)
    (hi : i≤k) (hj : j<16)
    (hx : x=limb A k i j ∨ x=limb A k i (j+1)) (e : Bool) :
    goodEnd online x (gap x e (windowTest A e i (helm A k i j))) C := by
  have h₀ := cut_asc A k (show i≤ i+1 by omega)
  have ha : x ∈ Set.Icc (cutAt A k i) (cutAt A k (i+1)) := by
    rcases hx with rfl|rfl <;> exact strand_inside h₀ (by omega)
  have hb := cut_in (steer_inside h₀ hj)
  have hg := keyed_error A e i x hb
  have hh := piece_slack h hi ha
  unfold helm
  obtain he|he := steer_corner h₀ hj hx
  · have hv : gap x e (windowTest A e i (steer (cutAt A k i) (cutAt A k (i+1)) j))≤
        pane A i (intensity x) := by
      rw [←he] at hg ⊢
      simpa using hg
    have hp : pane A i (intensity x)≤C := by
      linarith only [hh,mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)]
    refine ⟨hv.trans hp,fun h' hz => ?_⟩
    have hh' := ho h' i hi _ (between_cuts ha) (le_antisymm hp (hz.ge.trans hv))
    rwa [peel_intensity (cut_in ha)] at hh'
  have hh' := (hg.trans_lt (add_lt_add_right he _)).trans_le hh
  exact ⟨hh'.le,fun _ hz => (hh'.ne hz).elim⟩

end SafeSlice

section SliceRule

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ} {u v a b : ℝ}


variable {z : ℝ → ℝ} {p : Slice k}

def foot (A : OrderedLoud) (p : Slice k) := limb A k p.1.val p.2.val
def headPt (A : OrderedLoud) (p : Slice k) := limb A k p.1.val (p.2.val+1)

def laneTest (A : OrderedLoud) (p : Slice k) (e : Bool) :=
  windowTest A e p.1.val (helm A k p.1.val p.2.val)

def acceptsSlice (A : OrderedLoud) (k : ℕ) (z : ℝ → ℝ) (C : ℝ) :=
  z 0=0 ∧ z 1=1 ∧ ∀ p : Slice k,∀ e,
    gap (z (foot A p)) e (laneTest A p e)≤C ∧
    gap (z (headPt A p)) e (laneTest A p e)≤C

theorem slice_unchanged (h : pricedWindows A k C) : acceptsSlice A k id C := by
  refine ⟨rfl,rfl,fun p e => ?_⟩
  have hs (t : ℝ) := slice_end (x:=t) (online:=false) h (fun he => (Bool.false_ne_true he).elim)
    (Nat.le_of_lt_succ p.1.isLt) p.2.isLt
  exact ⟨(hs _ (Or.inl rfl) e).1,(hs _ (Or.inr rfl) e).1⟩

theorem adjacent_interval (f : ℕ → ℝ) (n : ℕ) (h : f 0≤x) (h' : x<f n) :
    ∃ i,i<n ∧ f i≤x ∧ x<f (i+1) := by
  induction n with
  | zero => exact (h.not_gt h').elim
  | succ n ih =>
    rcases le_or_gt (f n) x with ha|ha
    · exact ⟨n,Nat.lt_succ_self _,ha,h'⟩
    obtain ⟨i,hi,hl,hr⟩ := ih ha
    exact ⟨i,by omega,hl,hr⟩

theorem slice_for (h : acceptsSlice A k z C) (hx : 0≤x ∧ x<1) :
    ∃ p : Slice k,z (foot A p)≤x ∧ x<z (headPt A p) := by
  obtain ⟨i,hi,hl,hr⟩ := adjacent_interval (fun i => z (cutAt A k i)) (k+1)
    (x:=x) (by rw [cut_left,h.1];exact hx.1) (by rw [cut_right,h.2.1];exact hx.2)
  obtain ⟨j,hj,ha,hb⟩ := adjacent_interval (fun j => z (limb A k i j)) 16 (x:=x)
    (by rw [limb,strand_first];exact hl) (by rw [limb,strand_last];exact hr)
  exact ⟨(⟨i,hi⟩,⟨j,hj⟩),ha,hb⟩

theorem slice_pays (h : acceptsSlice A k z C)
    (hx : x∈Set.Icc (z (foot A p)) (z (headPt A p))) (e : Bool) :
    gap x e (laneTest A p e)≤C := by
  have hh := gap_interval (h.2.2 p e).1 (h.2.2 p e).2 hx
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

end SliceRule

section SliceTable

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ} {u v a b : ℝ}


def sliceSize (s : Bool) (k : ℕ) := copies s ((k+1)*16)

def sliceTable {R : Type} (A : OrderedLoud) (s : Bool) (f : R → Slice k) :
    SDevice (Context s × R) ((Context s × Slice k) × Bool) (Fin (k+4)) where
  first _ := axis
  write m a := ((m.1,f m.2),a)
  next := (windowDevice A s (pointAtSlice (k:=k) A)).next
  save := (windowDevice A s (pointAtSlice (k:=k) A)).save
  answer := colored A

theorem slice_row {R : Type} {s : Bool} (A : OrderedLoud) (e : Context s)
    (f : R → Slice k) (m : R) : testRow (sliceTable A s f) (e,m)=
    laneTest A (f m) e.val :=
  window_row A e (pointAtSlice A) (f m)

theorem afford_slices {online s : Bool} {R : Type} [Fintype R]
    (f : R → Slice k) (u : Word → R)
    (hu : online=true → ∃ T : Process R,T.run=u)
    (hh : ∀ w,∀ e,gap (coord w) e (laneTest A (f (u w)) e)≤C) :
    affordable online s (copies s (Fintype.card R)) (2*sliceSize s k) (k+4) C := by
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,sliceTable A s f,
    ?_,?_,?_,tagged s u,?_,?_⟩
  · rw [copied_size]
  · rw [Fintype.card_prod,copied_size,Fintype.card_bool,Nat.mul_comm]
    simp [sliceSize,Slice]
  · rw [Fintype.card_fin]
  · intro w
    unfold tagged
    rw [slice_row]
    exact hh w _
  intro he
  obtain ⟨T,hT⟩ := hu he
  exact ⟨addContext s T,by rw [context_updates,hT]⟩

theorem slice_terminal (h : pricedWindows A k C) (s : Bool) :
    affordable false s (sliceSize s k) (2*sliceSize s k) (k+4) C := by
  have hh := slice_unchanged h
  choose p hp using (fun w => slice_for hh ⟨(coord_in w).1,coord_lt w⟩)
  have he : sliceSize s k=copies s (Fintype.card (Slice k)) := by simp [sliceSize,Slice]
  nth_rw 1 [he]
  refine afford_slices (A:=A) (id : Slice k → Slice k) p (fun hv => (Bool.false_ne_true hv).elim) ?_
  intro w e
  exact slice_pays hh (p:=p w) ⟨(hp w).1,(hp w).2.le⟩ e

end SliceTable

section RationalEnd

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


open Classical in
def adjust (n : ℕ) (x : ℝ) :=
  if ∃ q : ℚ,(q:ℝ)=x then x else roundedGate x n

theorem preserve_fraction (n : ℕ) (h : ∃ q : ℚ,(q:ℝ)=x) : adjust n x=x := by
  rw [adjust,ite_eq_left h]

theorem adjusted_fraction (x : ℝ) (n : ℕ) : ∃ q : ℚ,(q:ℝ)=adjust n x := by
  unfold adjust
  split
  · assumption
  refine ⟨(⌊(2:ℝ)^n*x⌋:ℚ)/2^n,?_⟩
  unfold roundedGate
  push_cast
  rfl

theorem adjust_keeps {e : Bool} {T : Test} (h : goodEnd true x (gap x e T) C) :
    ∀ᶠ n : ℕ in atTop,gap (adjust n x) e T≤C := by
  by_cases hh : ∃ q : ℚ,(q:ℝ)=x
  · exact Eventually.of_forall (fun n => by rw [preserve_fraction n hh];exact h.1)
  have hl := h.1.lt_of_ne (fun he => hh (h.2 rfl he))
  obtain ⟨δ,hd,hp⟩ := Metric.continuousAt_iff.mp
    (gap_continuous e T).continuousAt (C-gap x e T) (sub_pos.mpr hl)
  obtain ⟨N,hN⟩ := pick_depth hd
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs := (rounded_distance x n).2.trans (pix_le hn)
  have ht : dist (adjust n x) x<δ := by
    rw [dist_comm,Real.dist_eq,adjust,ite_eq_right hh,
      abs_of_nonneg (rounded_distance x n).1]
    exact hs.trans_lt hN
  have hh' : dist (gap (adjust n x) e T) (gap x e T)<C-gap x e T := hp ht
  rw [Real.dist_eq] at hh'
  linarith only [le_abs_self (gap (adjust n x) e T-gap x e T),hh']

theorem fraction_slices (h : pricedWindows A k C) (ho : windowPlaces A k C) :
    ∃ n,acceptsSlice A k (adjust n) C := by
  have HH (p : Slice k) (e : Bool) :
      ∀ᶠ n : ℕ in atTop,gap (adjust n (foot A p)) e (laneTest A p e)≤C ∧
        gap (adjust n (headPt A p)) e (laneTest A p e)≤C := by
    have hs (t : ℝ) := slice_end (x:=t) (online:=true) h (fun _ => ho)
      (Nat.le_of_lt_succ p.1.isLt) p.2.isLt
    exact (adjust_keeps (hs _ (Or.inl rfl) e)).and (adjust_keeps (hs _ (Or.inr rfl) e))
  have hg : ∀ᶠ n : ℕ in atTop,∀ p : Slice k,∀ e,
      gap (adjust n (foot A p)) e (laneTest A p e)≤C ∧
      gap (adjust n (headPt A p)) e (laneTest A p e)≤C :=
    eventually_all.mpr (fun p => eventually_all.mpr (HH p))
  obtain ⟨n,hn⟩ := hg.exists
  exact ⟨n,preserve_fraction n ⟨0,Rat.cast_zero⟩,preserve_fraction n ⟨1,Rat.cast_one⟩,hn⟩

end RationalEnd

section Capture

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem rational_capture {R : Type} [Finite R] (f : R → ℝ)
    (h : ∀ p,∃ q : ℚ,(q:ℝ)=f p) :
    ∃ E : Finset ℝ,CutsIn E ∧ Forward E ∧ ∀ p,0<f p → f p<1 → f p∈E := by
  let S := ⋃ p,Set.range (stripDigit (f p))
  have hf : S.Finite := Set.finite_iUnion (fun p => digit_finite (h p))
  let E := hf.toFinset.erase 0
  have hm (t : ℝ) : t∈E ↔ t≠0 ∧ ∃ p j,stripDigit (f p) j=t := by
    simp only [E,Finset.mem_erase,Set.Finite.mem_toFinset,S,Set.mem_iUnion,Set.mem_range]
  refine ⟨E,?_,?_,?_⟩
  · intro c hc
    obtain ⟨hh,p,j,rfl⟩ := (hm c).mp hc
    have ha := digit_bounds (f p) j
    exact ⟨ha.1.lt_of_ne hh.symm,ha.2⟩
  · intro c hc
    obtain ⟨_,p,j,rfl⟩ := (hm c).mp hc
    rw [strip_twice]
    exact or_iff_not_imp_left.mpr (fun ht => (hm _).mpr ⟨ht,p,j+1,rfl⟩)
  intro p hl hr
  exact (hm _).mpr ⟨hl.ne',p,0,digit_zero hl.le hr⟩

def captures (A : OrderedLoud) (k : ℕ) (z : ℝ → ℝ) (E : Finset ℝ) :=
  ∀ p : Slice k,0<z (headPt A p) → z (headPt A p)<1 → z (headPt A p)∈E

theorem covered_cell {E : Finset ℝ} {z : ℝ → ℝ}
    (h : acceptsSlice A k z C) (he : CutsIn E) (hf : captures A k z E) (j : Cell E) :
    ∃ p : Slice k,∀ x∈Set.Icc j.val (boundary he j),∀ e,gap x e (laneTest A p e)≤C := by
  obtain ⟨p,hl,hr⟩ := slice_for h (cell_bounded he j)
  have ht : boundary he j≤z (headPt A p) := by
    by_contra! hb
    have hh := hf p ((cell_bounded he j).1.trans_lt hr)
      (hb.trans_le (boundary_in he j).2)
    exact boundary_gap he j _ hh hr hb
  exact ⟨p,fun _ hx => slice_pays h (p:=p) ⟨hl.trans hx.1,hx.2.trans ht⟩⟩

theorem slice_online {E : Finset ℝ} {z : ℝ → ℝ}
    (h : acceptsSlice A k z C) (he : CutsIn E) (ho : Forward E) (hf : captures A k z E)
    (s : Bool) :
    affordable true s (copies s (E.card+1)) (2*sliceSize s k) (k+4) C := by
  choose f hg using covered_cell h he hf
  rw [←cell_count he]
  refine afford_slices (A:=A) f (rankRun he).run (fun _ => ⟨_,rfl⟩) ?_
  intro w e
  rw [rank_exact he ho w]
  exact hg _ _ (rank_hit he w) e

end Capture

section Ruler

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


def registeredEnds (A : OrderedLoud) (k : ℕ) (C : ℝ) :=
  ∀ i,i≤k → ∀ j,i≤j → j≤ i+1 →
    pane A i (edgeAt A k j)=C → ∃ q : ℚ,(q:ℝ)=cutAt A k j

theorem only_endpoints (h : pricedWindows A k C) :
    windowPlaces A k C ↔ registeredEnds A k C := by
  constructor
  · intro hp i hi j hl hr hj
    exact hp i hi _ ⟨edge_asc A k hl,edge_asc A k hr⟩ hj
  intro hp i hi t ht he
  rcases ht.1.eq_or_lt with rfl|hl
  · exact hp i hi i le_rfl (by omega) he
  rcases ht.2.eq_or_lt with rfl|hr
  · exact hp i hi (i+1) (by omega) le_rfl he
  have hh := pane_slack (h i hi).1 (h i hi).2 ht
  linarith only [hh,he,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)]

theorem run_windows (h : pricedWindows A k C) (ho : registeredEnds A k C) (s : Bool) :
    ∃ m,affordable true s m (2*sliceSize s k) (k+4) C := by
  obtain ⟨n,hn⟩ := fraction_slices h ((only_endpoints h).mpr ho)
  obtain ⟨E,he,hf,hc⟩ := rational_capture (fun p : Slice k => adjust n (headPt A p))
    (fun _ => adjusted_fraction _ _)
  exact ⟨_,slice_online hn he hf hc s⟩

theorem ordered_iff (online s : Bool) (hc : C≤1) :
    (∃ m b,affordable online s m b (k+4) C) ↔
    ∃ A,pricedWindows A k C ∧ (online=true → registeredEnds A k C) := by
  constructor
  · rintro ⟨m,b,h⟩
    obtain ⟨B,hb,hh⟩ := ordered_lower hc h
    exact ⟨B,hb,fun he => (only_endpoints hb).mp (hh he)⟩
  rintro ⟨B,hb,hh⟩
  cases online
  · exact ⟨_,_,slice_terminal hb s⟩
  obtain ⟨m,hm⟩ := run_windows hb (hh rfl) s
  exact ⟨_,_,hm⟩

theorem window_approach {C' : ℝ} (h : pricedWindows A k C) (hc : C<C') (s : Bool) :
    ∃ m,affordable true s m (2*sliceSize s k) (k+4) C' := by
  have hh : pricedWindows A k C' :=
    fun i hi => ⟨(h i hi).1.trans hc.le,(h i hi).2.trans hc.le⟩
  apply run_windows hh
  intro i hi j hj hv he
  rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl
  · exact ((h _ hi).1.trans_lt hc).ne he |>.elim
  exact ((h _ hi).2.trans_lt hc).ne he |>.elim

end Ruler

end Feedback

#print axioms Feedback.strand_first
#print axioms Feedback.strand_last
#print axioms Feedback.strand_inside
#print axioms Feedback.steer_inside
#print axioms Feedback.strand_clearance
#print axioms Feedback.steer_corner
#print axioms Feedback.cut_in
#print axioms Feedback.between_cuts
#print axioms Feedback.slice_end
#print axioms Feedback.slice_unchanged
#print axioms Feedback.adjacent_interval
#print axioms Feedback.slice_for
#print axioms Feedback.slice_pays
#print axioms Feedback.slice_row
#print axioms Feedback.afford_slices
#print axioms Feedback.slice_terminal
#print axioms Feedback.preserve_fraction
#print axioms Feedback.adjusted_fraction
#print axioms Feedback.adjust_keeps
#print axioms Feedback.fraction_slices
#print axioms Feedback.rational_capture
#print axioms Feedback.covered_cell
#print axioms Feedback.slice_online
#print axioms Feedback.only_endpoints
#print axioms Feedback.run_windows
#print axioms Feedback.ordered_iff
#print axioms Feedback.window_approach
