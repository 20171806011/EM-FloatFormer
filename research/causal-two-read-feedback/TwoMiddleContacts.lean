import TwoCriticalLabels
import TwoPriceIndex

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ChartTrail

variable {M K : Type} {I : Panel M} {B : Chart M K} {n i j : ℕ} {e s : Bool}
  {x u v : ℝ} {m : M}

def contactTrail (I : Panel M) (e : Bool) (u : Fin n → M) :=
  ∀ i,I.active (u i) e ∧ I.lo (u i) e<seam n i.val ∧ I.hi (u i) e=seam n i.val

variable [Fintype M] {u : Fin n → M}

theorem chart_trail (h : HeldChart I B e s n) :
    ∃ u : Fin n → M,contactTrail I e u := by
  have hh (i : Fin n) : ∃ m,I.active m e ∧ I.lo m e<seam n i.val ∧ I.hi m e=seam n i.val := by
    have ht := seam_reached i.isLt
    obtain ⟨m,hm,hl,hr⟩ := left_room h.whole h.active ht.1 ht.2
    exact ⟨m,hm,hl,(seam_uncrossed h i.isLt hm hl).antisymm hr⟩
  choose u hu using hh
  exact ⟨u,hu⟩

theorem trail_hit (h : HeldChart I B e s n) (hu : contactTrail I e u) (i : Fin n) :
    B.fee (u i) (I.hi (u i) e)=floorCost true n := by
  refine le_antisymm (h.cost _ _ (hu i).1).2.2.2.2.2 ?_
  rw [(hu i).2.2]
  exact peak_charge h.whole h.cost h.active h.count i.isLt (hu i).1 (hu i).1

theorem trail_sorted (h : HeldChart I B e s n) (hu : contactTrail I e u)
    {i j : Fin n} (hij : i<j) (r : Bool) : B.rate (u i) r≤B.rate (u j) r := by
  have hw (i : Fin n) := trail_hit h hu i
  simp only [fun i => (hu i).2.2,Chart.fee,lens] at hw
  have hc (i j k : Fin n) :=
    peak_charge h.whole h.cost h.active h.count i.isLt (hu j).1 (hu k).1
  unfold lens at hc
  apply nearer_pivot (seam_strict hij j.isLt)
  · cases r <;> linarith only [hw i,hc i j i,hc i i j]
  cases r <;> linarith only [hw j,hc j j i,hc j i j]

theorem trail_rises (h : HeldChart I B e s n) (hu : contactTrail I e u)
    {i j : Fin n} (hij : i<j) : ∃ r,B.rate (u i) r<B.rate (u j) r := by
  by_contra! hh
  have he (r) := (trail_sorted h hu hij r).antisymm (hh r)
  have hp := (h.cost _ _ (hu j).1).2.2.2.2.2
  rw [Chart.fee,(hu j).2.2,←he,←he] at hp
  have hv := lens_slack (hu i).2.1 (seam_strict hij j.isLt)
    (h.cost _ _ (hu i).1).2.2.2.2.1 hp
  have hc := peak_charge h.whole h.cost h.active h.count i.isLt (hu i).1 (hu i).1
  linarith only [hv,hc,mul_pos (sub_pos.mpr (hu i).2.1) (sub_pos.mpr (seam_strict hij j.isLt))]

end ChartTrail

section TrailSpots

variable {M K : Type} {I : Panel M} {B : Chart M K} {n i j : ℕ} {e s : Bool}
  {x u v : ℝ} {m : M}

def trailSpot (B : Chart M K) (u : Fin n → M) (p : Fin n × Bool) :=
  (p.2,B.rate (u p.1) p.2)

theorem trail_spots [Fintype M] {u : Fin n → M} (hn : 0<n)
    (h : HeldChart I B e s n) (hu : contactTrail I e u) :
    ∃ w : Option (Fin n) → Fin n × Bool,Function.Injective (fun j => trailSpot B u (w j)) := by
  have each (j : Fin n) : ∃ r,(j.val=0 → r=true) ∧
      ∀ i,i<j → B.rate (u i) r<B.rate (u j) r := by
    by_cases hj : j.val=0
    · exact ⟨true,fun _ => rfl,fun i hi => by omega⟩
    let k : Fin n := ⟨j.val-1,by omega⟩
    have hk : k<j := by change j.val-1<j.val;omega
    obtain ⟨r,hr⟩ := trail_rises h hu hk
    refine ⟨r,fun h => (hj h).elim,fun i hi => ?_⟩
    have hv : i≤k := by change i.val≤j.val-1;omega
    rcases lt_or_eq_of_le hv with ht|rfl
    · exact (trail_sorted h hu ht r).trans_lt hr
    exact hr
  choose v hv using each
  have distinct {i j : Fin n} {r : Bool} (h : i<j) :
      trailSpot B u (i,r)≠trailSpot B u (j,v j) := by
    simp only [trailSpot,ne_eq,Prod.mk.injEq]
    rintro ⟨he,hq⟩
    rw [he] at hq
    exact ((hv j).2 _ h).ne hq
  have zero (j : Fin n) : trailSpot B u (⟨0,hn⟩,false)≠trailSpot B u (j,v j) := by
    by_cases hj : j.val=0
    · simp [trailSpot,(hv j).1 hj]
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

theorem passes_all [Fintype M] [Fintype K] {u : Fin n → M} (hn : 0<n)
    (h : HeldChart I B e s n) (hu : contactTrail I e u) (hk : Fintype.card K≤n+1) :
    (∀ j : K,∃ i r,B.atSlot (u i) r=j) ∧
    Function.Injective (fun j => ((B.owner j).2,B.value j)) := by
  obtain ⟨w,hw⟩ := trail_spots hn h hu
  let g := fun z => B.atSlot (u (w z).1) (w z).2
  let f := fun j => ((B.owner j).2,B.value j)
  have hv : Function.Injective (f ∘ g) := by
    have he : f ∘ g=fun z => trailSpot B u (w z) := by
      funext z
      have hh := (h.cost _ _ (hu (w z).1).1).2.2.2.1 (w z).2
      simp only [Function.comp_apply,f,g,hh,trailSpot,Chart.rate]
    rw [he]
    exact hw
  have hg := Function.Injective.of_comp hv
  have he : Function.Surjective g := by
    have ha : Fintype.card (Option (Fin n))=Fintype.card K :=
      le_antisymm (Fintype.card_le_of_injective g hg) (by simpa using hk)
    exact ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,ha⟩).2
  constructor
  · intro j
    obtain ⟨z,rfl⟩ := he j
    exact ⟨(w z).1,(w z).2,rfl⟩
  intro i j
  obtain ⟨p,rfl⟩ := he i
  obtain ⟨q,rfl⟩ := he j
  exact fun h => congrArg g (hv h)

end TrailSpots

section UnitLine

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}

def normValue (f : ℝ → ℝ) (x : ℝ) := (x-f 0)/spanSize f
def unitLine (f : ℝ → ℝ) (x : ℝ) := normValue f (f x)

theorem value_inside (h : 0<spanSize f) (hx : x∈Set.Icc (f 0) (f 1)) :
    unitPt (normValue f x) :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) h.le,(div_le_one h).mpr (sub_le_sub_right hx.2 _)⟩

theorem unitLine_dial (hw : linearAxis W f) : dial (unitLine f) := by
  refine ⟨fun x hx y hy he => div_lt_div_of_pos_right
    (sub_lt_sub_right (hw.1 hx hy he) _) (span_size hw),?_,?_,?_⟩
  · exact (hw.2.1.sub continuousOn_const).div_const _
  · simp [unitLine,normValue]
  exact div_self (span_size hw).ne'

theorem dial_covers (hf : dial f) (hx : unitPt x) : ∃ y,unitPt y ∧ f y=x :=
  intermediate_value_Icc zero_le_one hf.2.1
    (show x∈Set.Icc (f 0) (f 1) by rw [hf.2.2.1,hf.2.2.2];exact hx)

def dialPanel (f : ℝ → ℝ) {G : Finset ℝ} (hg : CutsIn G) : Panel (Cell G) where
  active _ e := e=true
  lo i _ := f i.val
  hi i _ := f (boundary hg i)

theorem panel_span (hf : dial f) (hg : CutsIn G) : spans (dialPanel f hg) false := by
  intro e he x hx
  have hh := he.resolve_left Bool.false_ne_true
  obtain ⟨y,hy,rfl⟩ := dial_covers hf hx
  rcases hy.2.eq_or_lt with rfl|hy'
  · obtain ⟨i,hi⟩ := last_wall hg
    exact ⟨i,hh,hf.1.monotoneOn (listed_unit hg (listed_left i)) atOne
      (cell_bounded hg i).2.le,(congrArg f hi.symm).le⟩
  exact ⟨leftCell G hy.1,hh,hf.1.monotoneOn (listed_unit hg (listed_left _)) hy
    (cell_lower G hy.1),hf.1.monotoneOn hy (boundary_in hg _) (boundary_covers hg hy.1 hy').le⟩

def dialColumns (h : 0<spanSize f) (v : Plane J) (t : Facing J) (B : BallTables J M K L) :
    Chart M K where
  atSlot := B.pick
  value j := ripple (normValue f ((priceColumns f v t B).point j))
  owner j := (true,(B.slot j).sign)
  safe _ := ripple_range (value_inside h (clip_line_in (sub_pos.mp h).le _))

theorem dial_columns_fee (h : 0<spanSize f) (v : Plane J) (t : Facing J)
    (B : BallTables J M K L) (i : M) (x : ℝ) :
    spanSize f^2*(dialColumns h v t B).fee i (unitLine f x)=
      2*columnCost (priceColumns f v t B) i (f x) := by
  simp only [Chart.fee,Chart.rate,dialColumns,lens,ripple,normValue,unitLine,columnCost,priceColumns]
  field_simp
  ring

theorem thin_value (f : ℝ → ℝ) {n : ℕ} (hn : 0<n) :
    spanSize f^2*floorCost true n=4*(spanSize f/railCap n)^2 := by
  have hp := rail_pos hn
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero _ hp.ne'),rail_reach,mul_pow]
  linarith only [congrArg (fun x : ℝ => 4*spanSize f^2*x) (floor_reach hn)]

end UnitLine

section ThinPressure

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}

variable [Fintype K]

theorem thin_panel (hw : linearAxis W f) (hn : 0<n) (hk : Fintype.card K=n+1)
    (h : lineEnds f v t hg B (spanSize f/railCap n)) :
    HeldChart (dialPanel (unitLine f) hg) (dialColumns (span_size hw) v t B) true false n := by
  have ht (i : Cell G) (x : ℝ) (hh : axisCharge f v t B i (f x)≤
      2*(9*(spanSize f/railCap n)^2)) :
      (dialColumns (span_size hw) v t B).fee i (unitLine f x)≤floorCost true n := by
    apply le_of_mul_le_mul_left _ (pow_pos (span_size hw) 2)
    rw [dial_columns_fee,thin_value f hn]
    linarith only [hh,price_simple (f:=f) v t B i (f x)]
  have hp : priced (dialPanel (unitLine f) hg) (dialColumns (span_size hw) v t B)
      (floorCost true n) := by
    intro i e he
    change e=true at he
    subst e
    have hu := unitLine_dial hw
    have hv := listed_unit hg (listed_left i)
    exact ⟨dial_unit hu hv,dial_unit hu (boundary_in hg i),
      hu.1.monotoneOn hv (boundary_in hg i) (boundary_mem hg i).2.le,
      fun r => Prod.ext rfl (((h i).1 r).1),ht i _ (h i).2.1,ht i _ (h i).2.2⟩
  exact ⟨panel_span (unitLine_dial hw) hg,hp,Or.inr rfl,(entries_over hp true).trans_eq hk⟩

theorem thin_exhausted (hw : linearAxis W f) (hn : 0<n) (hk : Fintype.card K=n+1)
    (h : lineEnds f v t hg B (spanSize f/railCap n)) :
    (∀ j,lineLoss (f 0) (f 1) v t (B.slot j)=0 ∧ ∃ i r,B.pick i r=j) ∧
    Function.Injective (fun j => ((B.slot j).sign,(priceColumns f v t B).point j)) := by
  have hh := thin_panel hw hn hk h
  obtain ⟨u,hu⟩ := chart_trail hh
  obtain ⟨ha,hi⟩ := passes_all hn hh hu hk.le
  constructor
  · intro j
    obtain ⟨i,r,hj⟩ := ha j
    change B.pick (u i) r=j at hj
    have he := trail_hit hh hu i
    change (dialColumns (span_size hw) v t B).fee (u i) (unitLine f (boundary hg (u i)))=_ at he
    have hp := dial_columns_fee (span_size hw) v t B (u i) (boundary hg (u i))
    rw [he,thin_value f hn] at hp
    have hb := (h (u i)).2.2
    unfold axisCharge at hb
    refine ⟨?_,u i,r,hj⟩
    rw [←hj]
    change lineLoss _ _ _ _ (laneSlot B (u i) r)=0
    have hz q := line_loss_pos (f 0) (f 1) v t (laneSlot B (u i) q)
    cases r <;> linarith only [hp,hb,hz false,hz true]
  intro i j he
  apply hi
  obtain ⟨hs,hp⟩ := Prod.mk.inj he
  exact Prod.ext hs (congrArg (fun x => ripple (normValue f x)) hp)

theorem thin_seams (hw : linearAxis W f) (hn : 0<n) (hk : Fintype.card K=n+1)
    (h : lineEnds f v t hg B (spanSize f/railCap n)) :
    ∀ j,j+1<n → ∃ x∈G,unitLine f x=seam n j := by
  intro j hj
  obtain ⟨i,_,he,_⟩ := seam_fixed (thin_panel hw hn hk h) (by omega : j<n)
  change unitLine f (boundary hg i)=_ at he
  refine ⟨boundary hg i,?_,he⟩
  rcases Finset.mem_insert.mp (boundary_mem hg i).1 with h'|h'
  · rw [h',(unitLine_dial hw).2.2.2] at he
    exact ((seam_open hj).2.ne he.symm).elim
  exact h'

end ThinPressure

section ThinLabels

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}

variable [Fintype K]

theorem thin_book (hw : linearAxis W f) (hn : 0<n) (hk : Fintype.card K=n+1)
    (h : lineEnds f v t hg B (spanSize f/railCap n)) (j : K) (y : Bool) :
    B.book (B.last j y)=labelAt v t (priceColumns f v t B) (j,y) := by
  obtain ⟨hl,i,r,hr⟩ := (thin_exhausted hw hn hk h).1 j
  have ha : B.book (B.last j y)=((B.slot j).sign,y,(B.slot j).p y) := by
    rw [←hr]
    have hh := (h i).1 r
    change B.book _=((laneSlot B i r).sign,_,_)
    rw [hh.1]
    exact hh.2 y
  have he := line_loss_exact hl
  have hh := he.2.2 y
  rw [he.1] at hh
  rw [ha]
  change ((B.slot j).sign,y,(B.slot j).p y)=((B.slot j).sign,y,
    √(16+9*‖v+clipLine (f 0) (f 1) (linePoint v t (B.slot j)) • t.v‖^2))
  rw [←hh,Real.sqrt_sq ((B.slot j).radial y)]

theorem thin_labels [Fintype L] (hw : linearAxis W f) (hn : 0<n) (hk : Fintype.card K=n+1)
    (h : lineEnds f v t hg B (spanSize f/railCap n)) (hp : separateRadius f v t) :
    2*Fintype.card K≤Fintype.card L := by
  have hi : Function.Injective (fun p : K × Bool => B.last p.1 p.2) := by
    rintro ⟨i,y⟩ ⟨j,z⟩ he
    have hh := (thin_book hw hn hk h i y).symm.trans
      ((congrArg B.book he).trans (thin_book hw hn hk h j z))
    simp only [labelAt,Prod.mk.injEq] at hh
    have ht (i) : (priceColumns f v t B).point i∈Set.Icc (f 0) (f 1) :=
      clip_line_in (sub_pos.mp (span_size hw)).le _
    exact Prod.ext ((thin_exhausted hw hn hk h).2
      (Prod.ext hh.1 (hp (ht i) (ht j) hh.2.2))) hh.2.1
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  omega

variable [Fintype M] [Fintype L] [Nonempty M]

theorem thin_rails (hw : linearAxis W f) (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (hb : Function.Surjective b) (hn : 0<n) (hk : Fintype.card K=n+1)
    (hm : n≤Fintype.card M)
    (h : fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K))) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      ∃ B : BallTables J (Cell G) K L,lineEnds f v t hg B (spanSize f/railCap n) := by
  have hk' : 2≤Fintype.card K := by omega
  have hl := joint_four hw hb hk' h
  rw [railTarget,joint_thin hk' (by omega),hk,Nat.add_sub_cancel] at h
  exact price_rails hw hv hb hk' hl h

theorem middle_labels (hw : linearAxis W f) (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (hb : Function.Surjective b) (hp : separateRadius f v t)
    (hk : 2≤Fintype.card K) (hu : Fintype.card K≤2*Fintype.card M)
    (h : fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K))) :
    2*Fintype.card K≤Fintype.card L := by
  rcases le_total (Fintype.card M+1) (Fintype.card K) with h'|h'
  · exact rail_labels_needed hw hv hb hp h' hu h
  have hn : 0<Fintype.card K-1 := by omega
  have he : Fintype.card K=Fintype.card K-1+1 := by omega
  obtain ⟨G,hg,_,B,hB⟩ := thin_rails hw hv hb hn he (by omega) h
  exact thin_labels hw hn he hB hp

end ThinLabels

section PruneMiddle

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}

theorem prune_middle {U : List I → Fog J H} (h : fogFits online U M K L E) :
    fogFits online U M (M × Bool) L E := by
  obtain ⟨z,D,hz,ht⟩ := h
  let T : VectorTables J M (M × Bool) L :=
    ⟨D.first,Prod.mk,fun p => D.second (D.hand p.1 p.2),
      fun p => D.save (D.hand p.1 p.2),D.decode⟩
  exact ⟨z,T,hz,ht⟩

variable [Fintype M] [Fintype K] [Fintype L] [Nonempty M]

theorem full_cap (hm : 0<m) : jointCap m (2*m)=2*m := joint_full hm le_rfl

theorem needed_labels (hw : linearAxis W f) (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (hb : Function.Surjective b) (hp : separateRadius f v t) (hk : 2≤Fintype.card K)
    (h : fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K))) :
    2*min (Fintype.card K) (2*Fintype.card M)≤Fintype.card L := by
  rcases le_total (Fintype.card K) (2*Fintype.card M) with hu|hu
  · rw [min_eq_left hu]
    exact middle_labels hw hv hb hp hk hu h
  have hm := Fintype.card_pos (α:=M)
  have hc : Fintype.card (M × Bool)=2*Fintype.card M := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
  have ht := prune_middle h
  rw [railTarget,joint_full hm hu,←full_cap hm,←hc,←railTarget] at ht
  rw [min_eq_right hu,←hc]
  exact middle_labels hw hv hb hp (by omega) hc.le ht

theorem pay_labels (hw : linearAxis W f) (b : I → Bool) (hk : 2≤Fintype.card K)
    (hl : 2*min (Fintype.card K) (2*Fintype.card M)≤Fintype.card L) :
    fogFits false (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K)) := by
  rcases le_total (Fintype.card K) (2*Fintype.card M) with hu|hu
  · rw [min_eq_left hu] at hl
    exact rail_terminal hw b hk hl
  have hm := Fintype.card_pos (α:=M)
  have hc : Fintype.card (M × Bool)=2*Fintype.card M := by
    rw [Fintype.card_prod,Fintype.card_bool,mul_comm]
  rw [min_eq_right hu,←hc] at hl
  rw [railTarget,joint_full hm hu,←full_cap hm,←hc,←railTarget]
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (hc.le.trans hu)
  have : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  exact fog_extend (Function.Embedding.refl M) j (Function.Embedding.refl L)
    (rail_terminal hw b (by omega) hl)

theorem exact_rail_terminal (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (hb : Function.Surjective b) (hp : separateRadius f v t) (hk : 2≤Fintype.card K) :
    fogFits false (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K)) ↔
    2*min (Fintype.card K) (2*Fintype.card M)≤Fintype.card L :=
  ⟨needed_labels hw hv hb hp hk,pay_labels hw b hk⟩

end PruneMiddle

section PriceMinimum

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}

variable [Fintype M] [Fintype K] [Fintype L] [Nonempty M]

theorem all_rail_lower (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : 2≤Fintype.card K) (h : fogFits online (W ∘ axisAt b) M K L E) :
    railTarget f (Fintype.card M) (Fintype.card K)≤E := by
  by_contra! he
  exact he.not_ge (rail_lower hw hb hk (joint_four hw hb hk (raise_risk h he.le)) h)

theorem radius_separates (t : Facing J) (hf : 0≤f 0) : separateRadius f 0 t := by
  intro x hx y hy he
  have hu : 0≤x := hf.trans hx.1
  have hv : 0≤y := hf.trans hy.1
  rw [axisAmplitude,axisAmplitude,zero_add,zero_add,norm_smul,norm_smul,t.norm,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] at he
  have hh := congrArg (fun u : ℝ => u^2) he
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)] at hh
  nlinarith only [hu,hv,hh]

theorem rate_facing (t : Facing J) (x : Action) :
    fogMean (rateFog t x)=0+signalRate x.val • t.v := by rw [rate_mean,zero_add];rfl

variable [Nonempty K] [Nonempty L]

theorem rail_best_iff (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v) (hb : Function.Surjective b)
    (hp : separateRadius f v t) (hk : 2≤Fintype.card K) :
    optimalExtra false (W ∘ axisAt b) M K L=railTarget f (Fintype.card M) (Fintype.card K) ↔
    2*min (Fintype.card K) (2*Fintype.card M)≤Fintype.card L := by
  have ht := (ordered_best (M:=M) (K:=K) (L:=L) (online:=false) (line_segments hw) hb).mpr le_rfl
  refine ⟨fun he => ?_,fun hl => le_antisymm (floor_value (pay_labels hw b hk hl))
    (all_rail_lower hw hb hk ht)⟩
  rw [he] at ht
  exact needed_labels hw hv hb hp hk ht

theorem rate_best_iff (t : Facing J) (hb : Function.Surjective b) (hk : 2≤Fintype.card K) :
    optimalExtra false (rateFog t ∘ axisAt b) M K L=
      9*((265/819)/jointCap (Fintype.card M) (Fintype.card K))^2 ↔
    2*min (Fintype.card K) (2*Fintype.card M)≤Fintype.card L := by
  rw [←span_rate]
  exact rail_best_iff (rate_linear t) (rate_facing t) hb
    (radius_separates _ (by norm_num [signalRate,speedQ])) hk

end PriceMinimum

end Feedback

#print axioms Feedback.chart_trail
#print axioms Feedback.trail_hit
#print axioms Feedback.trail_sorted
#print axioms Feedback.trail_rises
#print axioms Feedback.trail_spots
#print axioms Feedback.passes_all
#print axioms Feedback.value_inside
#print axioms Feedback.unitLine_dial
#print axioms Feedback.dial_covers
#print axioms Feedback.panel_span
#print axioms Feedback.dial_columns_fee
#print axioms Feedback.thin_value
#print axioms Feedback.thin_panel
#print axioms Feedback.thin_exhausted
#print axioms Feedback.thin_seams
#print axioms Feedback.thin_book
#print axioms Feedback.thin_labels
#print axioms Feedback.thin_rails
#print axioms Feedback.middle_labels
#print axioms Feedback.prune_middle
#print axioms Feedback.full_cap
#print axioms Feedback.needed_labels
#print axioms Feedback.pay_labels
#print axioms Feedback.exact_rail_terminal
#print axioms Feedback.all_rail_lower
#print axioms Feedback.radius_separates
#print axioms Feedback.rate_facing
#print axioms Feedback.rail_best_iff
#print axioms Feedback.rate_best_iff
