import TwoScalarWriter
import TwoTailCuts
import TwoStressed
import TwoOuter
import TwoTriad
import TwoSmallBudgets
import TwoIntervals

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RouteBits

variable {I M : Type} {b : I → Bool} {a : Bool → I}
  {online : Bool} {u : List I → M}

/-- Observable symbols may carry nuisance data besides a surjective rate bit. -/
def axisAt (b : I → Bool) : List I → Action
  | [] => zeroCoordinate
  | i::w => pushDigit (axisAt b w) (b i)

theorem axis_lt (b : I → Bool) (w : List I) : (axisAt b w).val<1 := by
  induction w with
  | nil => exact zero_lt_one
  | cons i w ih => exact push_strict ih _

def pathAxis (a : Bool → I) (w : Word) := w.map (fun i => a i.1)

theorem path_coord (h : Function.RightInverse a b) (w : Word) :
    (axisAt b (pathAxis a w)).val=coord w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change step (axisAt b (pathAxis a w)).val (b (a i.1))=step (coord w) i.1
    rw [h _,ih]

def pathDevice (a : Bool → I) (P : Writer I M) : Process M :=
  ⟨P.start,fun m i => P.move m (a i.1)⟩

theorem path_run (a : Bool → I) (P : Writer I M) (w : Word) :
    (pathDevice a P).run w=P.atWord (pathAxis a w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Process.run,ih]
    rfl

def axisName (b : I → Bool) (G : Finset ℝ) (w : List I) : Cell G :=
  leftCell G (axisAt b w).property.1

def axisWriter (b : I → Bool) {G : Finset ℝ} (hg : CutsIn G) :
    Writer I (Cell G) :=
  ⟨leftCell G (show (0:ℝ)≤0 from le_rfl),
    fun j i => leftCell _ (step_nonnegative (cell_bounded hg j).1 (b i))⟩

theorem axis_run (b : I → Bool) {G : Finset ℝ} (hg : CutsIn G) (hf : Forward G)
    (w : List I) : (axisWriter b hg).atWord w=axisName b G w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Writer.atWord,ih]
    exact rank_shift hg hf (axisAt b w).property.1 (axis_lt b w) _

theorem axis_writes (b : I → Bool) {G : Finset ℝ} (hg : CutsIn G)
    (hf : online=true → Forward G) :
    writes online (axisName b G) :=
  fun ho => ⟨axisWriter b hg,funext (axis_run _ hg (hf ho))⟩

end RouteBits

section RouteCuts

variable {I M : Type} {b : I → Bool} {a : Bool → I}
  {online : Bool} {u : List I → M}

variable [Fintype M]

def axisCuts (u : Word → M) := inUnit (ends (envelope u false) true)

theorem cuts_close (P : Process M) : Forward (axisCuts P.run) := by
  intro x hx
  obtain ⟨hm,h₀,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,_,ht,hu⟩ := step_preimage h₀.le h₁
  rcases ht.eq_or_lt with he|he
  · exact Or.inl he.symm
  have hi : x∈upperEnds P := Finset.mem_insert_of_mem hm
  have hh : twice x∈upperEnds P := by
    by_cases hb : x<1/2
    · have hj : twice x=2*x-(0:ℤ) := by rw [twice,ite_eq_left hb,Int.cast_zero,sub_zero]
      rw [hj]
      exact (level_closed P).2.2.2 _ hi 0 (hj ▸ he) (hj ▸ hu)
    have hj : twice x=2*x-(1:ℤ) := by rw [twice,ite_eq_right hb,Int.cast_one]
    rw [hj]
    exact (level_closed P).2.2.2 _ hi 1 (hj ▸ he) (hj ▸ hu)
  exact Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hh).resolve_left he.ne',he,hu⟩)

theorem cuts_arity (v : Word → M) :
    (axisCuts v).card+1≤Fintype.card M := by
  let G := ends (envelope v false) true
  obtain ⟨m,hm⟩ := trace_span v false true (Or.inr rfl) 1 atOne
  have he : 1∈G := by
    have hc := (endpoint_in hm.1 isClosed_Icc (trace_range _ _ _ _)).2
    exact (le_antisymm hc.2 hm.2.2) ▸ end_present hm.1
  have hh : insert 1 (axisCuts v) ⊆ G := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact he
    exact (Finset.mem_filter.mp h).1
  have ht := (Finset.card_le_card hh).trans (ends_cap (I:=envelope v false) (e:=true))
  have hz : 1∉axisCuts v := fun h => lt_irrefl _ (inside_filter _ _ h).2
  rw [Finset.card_insert_of_notMem hz] at ht
  exact ht.trans (Finset.card_le_univ _)

theorem cuts_forward (a : Bool → I) (hp : writes online u) :
    online=true → Forward (axisCuts (u ∘ pathAxis a)) := by
  intro ho
  obtain ⟨P,rfl⟩ := hp ho
  have he : (P.atWord ∘ pathAxis a)=(pathDevice a P).run := (funext (path_run a P)).symm
  rw [he]
  exact cuts_close _

theorem cuts_span (v : Word → M) (j : Cell (axisCuts v)) :
    ∃ m,holds (envelope v false) m true j.val ∧
      holds (envelope v false) m true (boundary (inside_filter _) j) := by
  let h : CutsIn (axisCuts v) := inside_filter _
  by_contra! hh
  obtain ⟨x,hx,hg⟩ := end_between (trace_span v false) (e:=true) (Or.inr rfl)
    (cell_bounded h j).1 (boundary_mem h j).2 (boundary_in h j).2 hh
  exact boundary_gap h j x (Finset.mem_filter.mpr
    ⟨hg,(cell_bounded h j).1.trans_lt hx.1,hx.2.trans_le (boundary_in h j).2⟩) hx.1 hx.2

end RouteCuts

section AxisRegions

variable {I M : Type} {b : I → Bool} {a : Bool → I}
  {online : Bool} {u : List I → M}

def isIntervalTest (S : Set ℝ) := IsClosed S ∧
  ∀ x y z : ℝ,x∈S → y∈S → z∈Set.Icc x y → z∈S

theorem trace_region {v : Word → M} {S : M → Set ℝ} (hs : ∀ m,isIntervalTest (S m))
    (hv : ∀ w,coord w∈S (v w)) {m : M} {x : ℝ} (hx : holds (envelope v false) m true x) :
    x∈S m := by
  have hh : traces v false m true ⊆ S m := by
    rintro _ ⟨w,rfl,_,rfl⟩
    exact hv w
  have he := endpoint_in hx.1 (hs m).1 hh
  exact (hs m).2 _ _ _ he.1 he.2 hx.2

def routeDomain (online : Bool) (G : Finset ℝ) (m : ℕ) :=
  G.card+1≤m ∧ (online=true → Forward G)

theorem axis_partition [Fintype M] {S : M → Set ℝ}
    (hb : Function.Surjective b) (hs : ∀ m,isIntervalTest (S m))
    (hu : writes online u) (hv : ∀ w,(axisAt b w).val∈S (u w)) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      ∀ j : Cell G,∃ m,j.val∈S m ∧ boundary hg j∈S m := by
  obtain ⟨a,ha⟩ := hb.hasRightInverse
  let v := u ∘ pathAxis a
  have he (w : Word) : coord w∈S (v w) := by
    rw [←path_coord ha]
    exact hv _
  refine ⟨axisCuts v,inside_filter _,⟨cuts_arity _,cuts_forward a hu⟩,fun j => ?_⟩
  obtain ⟨m,hh,hk⟩ := cuts_span v j
  exact ⟨m,trace_region hs he hh,trace_region hs he hk⟩

theorem axis_accept {G : Finset ℝ} (hg : CutsIn G) {S : Cell G → Set ℝ}
    (hs : ∀ j,isIntervalTest (S j))
    (h : ∀ j,j.val∈S j ∧ boundary hg j∈S j)
    (b : I → Bool) (w : List I) : (axisAt b w).val∈S (axisName b G w) :=
  (hs _).2 _ _ _ (h _).1 (h _).2 ⟨cell_lower _ _,
    (boundary_covers hg _ (axis_lt _ _)).le⟩

end AxisRegions

section OrderedFog

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}
variable {W : Action → Fog J H} {E : ℝ} {online : Bool} {b : I → Bool}

def axisSegments (W : Action → Fog J H) :=
  Continuous (fun x => fogMean (W x)) ∧
  ∀ x y z : Action,x.val≤z.val → z.val≤y.val →
    ∃ r,unitPt r ∧ fogMean (W z)=chordBlend (fogMean (W x)) (fogMean (W y)) r

theorem lane_interpolates (F G H' : Fog J H) {r : ℝ}
    (h : fogMean H'=chordBlend (fogMean F) (fogMean G) r)
    (T : VectorTest J) (z : Bool) :
    fogSlice H' T z=mix (fogSlice F T z) (fogSlice G T z) r-
       9*r*(1-r)*‖fogMean F-fogMean G‖^2 := by
  simp only [fogSlice,fog_expanded,h,chordBlend_square,mix]
  rw [chordBlend,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  ring

theorem fog_interpolates (F G H' : Fog J H) {r : ℝ} (hr : unitPt r)
    (h : fogMean H'=chordBlend (fogMean F) (fogMean G) r)
    (T : VectorTest J) (hf : fogCost F T≤E) (hg : fogCost G T≤E) :
    fogCost H' T≤E := by
  have he := mix_le hr hf hg
  have hh : 0≤9*r*(1-r)*‖fogMean F-fogMean G‖^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.1)
      (sub_nonneg.mpr hr.2)) (sq_nonneg _)
  simp only [fog_decomposition,fair,lane_interpolates F G H' h,mix] at he ⊢
  linarith only [he,hh]

def rowRegion (W : Action → Fog J H) (T : VectorTest J) (E : ℝ) : Set ℝ :=
  Subtype.val '' {x | fogCost (W x) T≤E}

theorem region_iff (x : Action) (T : VectorTest J) :
    x.val∈rowRegion W T E ↔ fogCost (W x) T≤E := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (show y=x from Subtype.ext he) ▸ hy

theorem region_test (hw : axisSegments W) (T : VectorTest J) (E : ℝ) :
    isIntervalTest (rowRegion W T E) := by
  constructor
  · have hc : Continuous (fun x => fogCost (W x) T) := by
      have hm := hw.1
      simp only [fog_decomposition,fair,fogSlice,fog_expanded]
      fun_prop
    let _ : CompactSpace Action := isCompact_iff_compactSpace.mp
      (show IsCompact {x | unitPt x} from isCompact_Icc)
    exact ((isClosed_le hc continuous_const).isCompact.image continuous_subtype_val).isClosed
  rintro _ _ z ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hz
  let t : Action := ⟨z,x.property.1.trans hz.1,hz.2.trans y.property.2⟩
  obtain ⟨r,hr,he⟩ := hw.2 x y t hz.1 hz.2
  exact ⟨t,fog_interpolates _ _ _ hr he T hx hy,rfl⟩

end OrderedFog

section WallFits

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}
variable {W : Action → Fog J H} {E : ℝ} {online : Bool} {b : I → Bool}

variable {G : Finset ℝ}

def rankWall (hg : CutsIn G) (j : Cell G) (a : Bool) : Action :=
  if a then ⟨boundary hg j,boundary_in hg j⟩
  else ⟨j.val,(cell_bounded hg j).1,(cell_bounded hg j).2.le⟩

def panelAt (W : Action → Fog J H) (hg : CutsIn G) (i : Cell G × Bool) :=
  W (rankWall hg i.1 i.2)

def wallFits (W : Action → Fog J H) (hg : CutsIn G) (K L : Type) (E : ℝ) :=
  ∃ T : VectorTables J (Cell G) K L,∀ i,
    fogCost (panelAt W hg i) (vectorRow T i.1)≤E

theorem wall_necessary [Fintype M] (hw : axisSegments W) (hb : Function.Surjective b)
    (h : fogFits online (W ∘ axisAt b) M K L E) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      wallFits W hg K L E := by
  obtain ⟨f,T,hf,ht⟩ := h
  obtain ⟨G,hg,hd,hc⟩ := axis_partition hb
    (S:=fun m => rowRegion W (vectorRow T m) E) (fun m => region_test hw _ _) hf
    (fun w => (region_iff _ _).mpr (ht w))
  choose p hp using hc
  let D : VectorTables J (Cell G) K L :=
    ⟨T.first ∘ p,T.hand ∘ p,T.second,T.save,T.decode⟩
  refine ⟨G,hg,hd,D,?_⟩
  rintro ⟨j,a⟩
  change fogCost (W (rankWall hg j a)) (vectorRow T (p j))≤E
  apply (region_iff _ _).mp
  cases a
  · exact (hp j).1
  exact (hp j).2

theorem wall_sufficient [Fintype M] {hg : CutsIn G} (hw : axisSegments W)
    (hd : routeDomain online G (Fintype.card M))
    (h : wallFits W hg K L E) (b : I → Bool) :
    fogFits online (W ∘ axisAt b) M K L E := by
  obtain ⟨T,ht⟩ := h
  have hv : fogFits online (W ∘ axisAt b) (Cell G) K L E := by
    refine ⟨axisName b G,T,axis_writes _ hg hd.2,fun w => (region_iff (W:=W) (axisAt b w) _).mp ?_⟩
    apply axis_accept hg (S:=fun j => rowRegion W (vectorRow T j) E) (fun j => region_test hw _ _)
    intro j
    exact ⟨(region_iff (rankWall hg j false) _).mpr (ht (j,false)),
      (region_iff (rankWall hg j true) _).mpr (ht (j,true))⟩
  let j := axisName b G []
  let _ : Nonempty (Cell G) := ⟨j⟩
  let _ : Nonempty K := ⟨T.hand j false⟩
  let _ : Nonempty L := ⟨T.save (T.hand j false) false⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Cell G)≤Fintype.card M from (cell_count hg).trans_le hd.1)
  exact fog_extend i (Function.Embedding.refl K) (Function.Embedding.refl L) hv

theorem ordered_memory [Fintype M] (hw : axisSegments W) (hb : Function.Surjective b) :
    fogFits online (W ∘ axisAt b) M K L E ↔
      ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
        wallFits W hg K L E := by
  refine ⟨wall_necessary hw hb,?_⟩
  rintro ⟨G,hg,hd,ht⟩
  exact wall_sufficient hw hd ht b

end WallFits

section WallGrid

/-- Finite candidate set when M has m states. A repeated orbit
within m steps forces a denominator of the displayed form. -/
def wallGrid (m : ℕ) :=
  (Finset.range (m+1)).biUnion fun k =>
    (Finset.range k).biUnion fun i => lattice (2^k-2^i)

variable {m i k : ℕ} {x : ℝ} {G : Finset ℝ}

theorem wall_grid_in (m : ℕ) : CutsIn (wallGrid m) := by
  intro x hx
  obtain ⟨k,_,hh⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hh
  exact lattice_in _ _ hi

theorem wall_from_repeat (hx : x∈Set.Ioo (0:ℝ) 1)
    (hi : i<k) (hk : k≤m) (he : stripDigit x i=stripDigit x k) :
    x∈wallGrid m := by
  have hp : (2:ℕ)^i<2^k := pow_lt_pow_right₀ (by norm_num) hi
  refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩⟩
  apply scaled_member (Nat.sub_pos_of_lt hp) hx
  refine ⟨⌊(2:ℝ)^k*x⌋-⌊(2:ℝ)^i*x⌋,?_⟩
  rw [Nat.cast_sub hp.le]
  push_cast
  unfold stripDigit at he
  linarith only [he]

theorem wall_orbit (hg : CutsIn G) (hf : Forward G) (hx : x∈G) (i : ℕ) :
    stripDigit x i∈(insert 0 G : Finset ℝ) := by
  induction i with
  | zero =>
    rw [digit_zero (hg _ hx).1.le (hg _ hx).2]
    exact Finset.mem_insert_of_mem hx
  | succ i ih =>
    rw [←strip_twice]
    rcases Finset.mem_insert.mp ih with he|hh
    · rw [he]
      norm_num [twice]
    exact Finset.mem_insert.mpr (hf _ hh)

theorem wall_grid (hg : CutsIn G) (hd : routeDomain true G m) : G⊆wallGrid m := by
  intro x hx
  let f (i : Fin (m+1)) : Cell G := ⟨_,wall_orbit hg (hd.2 rfl) hx i.val⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [cell_count hg,Fintype.card_fin];exact Nat.lt_succ_of_le hd.1)
  have hu : stripDigit x i.val=stripDigit x j.val := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact wall_from_repeat (hg _ hx) hh (Nat.le_of_lt_succ j.isLt) hu
  exact wall_from_repeat (hg _ hx) hh (Nat.le_of_lt_succ i.isLt) hu.symm

end WallGrid

section OrderedFinite

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}
variable {W : Action → Fog J H} {E : ℝ} {online : Bool} {b : I → Bool}

theorem ordered_finite [Fintype M] (hw : axisSegments W) (hb : Function.Surjective b) :
    fogFits true (W ∘ axisAt b) M K L E ↔
      ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
        routeDomain true G (Fintype.card M) ∧ wallFits W hg K L E := by
  rw [ordered_memory hw hb]
  constructor
  · rintro ⟨G,hg,hd,ht⟩
    exact ⟨G,Finset.mem_powerset.mpr (wall_grid hg hd),hg,hd,ht⟩
  rintro ⟨G,_,hg,hd,ht⟩
  exact ⟨G,hg,hd,ht⟩

theorem reliability_order (x y : Action) (h : x.val≤y.val) :
    reliability x≤reliability y := by
  apply sub_nonpos.mp
  rw [rate_difference]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (le_trans (by norm_num) (rate_scales x y).1)

theorem axis_reliable (t : Facing J) : axisSegments (rateFog t) := by
  constructor
  · simp only [rate_mean,starVec,reliability]
    have hd : Continuous rateDen := by unfold rateDen rateParam;fun_prop
    have hp : Continuous rateParam := by unfold rateParam;fun_prop
    exact (Continuous.div (continuous_const.mul hp) (continuous_const.mul hd)
      (fun x => mul_ne_zero (show (3:ℝ)≠0 by norm_num) (rate_den_pos x).ne')).smul continuous_const
  intro x y z hx hy
  obtain ⟨r,hr,he⟩ := blend_between
    (show reliability z∈Set.Icc (reliability x) (reliability y) from
      ⟨reliability_order _ _ hx,reliability_order _ _ hy⟩)
  refine ⟨r,hr,?_⟩
  simp only [rate_mean,starVec,chordBlend,smul_smul,←add_smul,←he,mix]

theorem muted_axis (d r : ℕ) :
    starWorld (fun _ : Fin d => zeroCoordinate) r=
      rateFog (sphereChart (0 : Plane (Fin d))) ∘ axisAt Prod.snd := by
  funext w
  rw [starWorld,mute_world,Function.comp_apply]
  have hh : (bankAt w).rate=axisAt Prod.snd w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change pushDigit (bankAt w).rate a.2=pushDigit (axisAt Prod.snd w) a.2
      rw [ih]
  rw [hh]

theorem muted_walls [Fintype M] (d r : ℕ) :
    fogFits true (starWorld (fun _ : Fin d => zeroCoordinate) r) M K L E ↔
      ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
        routeDomain true G (Fintype.card M) ∧
        wallFits (rateFog (sphereChart (0 : Plane (Fin d)))) hg K L E := by
  rw [muted_axis]
  exact ordered_finite (axis_reliable _) (fun a => ⟨(fun _ _ => false,a),rfl⟩)

end OrderedFinite

end Feedback

#print axioms Feedback.axis_lt
#print axioms Feedback.path_coord
#print axioms Feedback.path_run
#print axioms Feedback.axis_run
#print axioms Feedback.axis_writes
#print axioms Feedback.cuts_close
#print axioms Feedback.cuts_arity
#print axioms Feedback.cuts_forward
#print axioms Feedback.cuts_span
#print axioms Feedback.trace_region
#print axioms Feedback.axis_partition
#print axioms Feedback.axis_accept
#print axioms Feedback.lane_interpolates
#print axioms Feedback.fog_interpolates
#print axioms Feedback.region_iff
#print axioms Feedback.region_test
#print axioms Feedback.wall_necessary
#print axioms Feedback.wall_sufficient
#print axioms Feedback.ordered_memory
#print axioms Feedback.wall_grid_in
#print axioms Feedback.wall_from_repeat
#print axioms Feedback.wall_orbit
#print axioms Feedback.wall_grid
#print axioms Feedback.ordered_finite
#print axioms Feedback.reliability_order
#print axioms Feedback.axis_reliable
#print axioms Feedback.muted_axis
#print axioms Feedback.muted_walls
