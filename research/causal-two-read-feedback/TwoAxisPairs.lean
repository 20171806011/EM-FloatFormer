import TwoIntervalCompression
import TwoStack

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section GridRails

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

def railGrid (hs : StrictMonoOn f (Set.Icc 0 1)) (hg : CutsIn G) :
    RailIntervals (Cell G) where
  lo i := f i.val
  hi i := f (boundary hg i)
  pos i := hs (listed_unit hg (listed_left i)) (boundary_in hg i) (boundary_mem hg i).2
  split i j h := by
    rcases (show i.val≠j.val from fun h' => h (Subtype.ext h')).lt_or_gt with hi|hi
    · exact Or.inl (hs.monotoneOn (boundary_in hg i) (listed_unit hg (listed_left j))
        (listed_next hg i (listed_left j) hi))
    exact Or.inr (hs.monotoneOn (boundary_in hg j) (listed_unit hg (listed_left i))
      (listed_next hg j (listed_left i) hi))

theorem collapse_includes {A : Type} {P : RailIntervals A} {i : A} {S : Finset A}
    (h : i∈S) : P.hi i-P.lo i≤collapseAt P S (P.hi i)-collapseAt P S (P.lo i) := by
  rw [collapseAt,collapseAt,←Finset.sum_sub_distrib]
  have hh : P.hi i-P.lo i=(min (P.hi i) (P.hi i)-min (P.lo i) (P.hi i))-
      (min (P.hi i) (P.lo i)-min (P.lo i) (P.lo i)) := by
    rw [min_self,min_eq_left (P.pos i).le,min_eq_right (P.pos i).le,min_self,sub_self,sub_zero]
  rw [hh]
  refine Finset.single_le_sum (f:=fun j => (min (P.hi j) (P.hi i)-min (P.lo j) (P.hi i))-
    (min (P.hi j) (P.lo i)-min (P.lo j) (P.lo i))) ?_ h
  intro j _
  have hu := squeeze_ant (P.pos i).le (P.pos j).le
  change 0≤_ - _
  dsimp only at hu
  linarith only [hu]

theorem trains_exact (hs : StrictMonoOn f (Set.Icc 0 1)) (hg : CutsIn G) :
    trains (railGrid hs hg) Finset.univ=spanSize f := by
  let P := railGrid hs hg
  have hx : collapseAt P Finset.univ (f 0)=0 := collapse_zero fun i _ =>
    hs.monotoneOn atZero (listed_unit hg (listed_left i)) (cell_bounded hg i).1
  have hy : collapseAt P Finset.univ (f 1)=trains P Finset.univ := collapse_full fun i _ =>
    hs.monotoneOn (boundary_in hg i) atOne (boundary_in hg i).2
  have hh := (collapse_delta P Finset.univ (hs atZero atOne zero_lt_one).le).2
  have he := listed_walk hg (V:=fun x => collapseAt P Finset.univ (f x)-f x)
    (Or.inl (rfl : (0:ℝ)=0)) (Or.inr (Or.inl rfl)) zero_le_one
    (fun i _ _ => by
      have hv := collapse_includes (P:=P) (Finset.mem_univ i)
      change f (boundary hg i)-f i.val≤collapseAt P Finset.univ (f (boundary hg i))-
        collapseAt P Finset.univ (f i.val) at hv
      linarith only [hv])
  change trains P _=f 1-f 0
  linarith only [hx,hy,hh,he]

theorem column_convex {A : Type} (C : ColumnRows A K) (i : A) {u : ℝ}
    (hx : columnCost C i x≤E) (hy : columnCost C i y≤E) (hu : u∈Set.Icc x y) :
    columnCost C i u≤E := by
  unfold columnCost at *
  by_cases h : C.point (C.pick i false)+C.point (C.pick i true)≤2*u
  · have hh := mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+y-C.point (C.pick i false)-
        C.point (C.pick i true) by linarith only [h,hu.2])
    linarith only [hh,hy]
  have hh := mul_nonneg (sub_nonneg.mpr hu.1) (show 0≤C.point (C.pick i false)+
      C.point (C.pick i true)-x-u by linarith only [h,hu.1])
  linarith only [hh,hx]

end GridRails

section AxisColumn

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

def columnFit (online : Bool) (W : List I → ℝ) (M K : Type) (R : ℝ) :=
  ∃ (z : List I → M) (C : ColumnRows M K),writes online z ∧ ∀ w,
    columnValid C (z w) ∧ columnCost C (z w) (W w)≤2*R^2

def lineRail (f : ℝ → ℝ) (b : I → Bool) (w : List I) := f (axisAt b w).val

theorem rail_project (t : Facing J) (v p : Plane J) (x : ℝ) :
    (x-⟪t.v,p-v⟫_ℝ)^2≤‖v+x • t.v-p‖^2 := by
  have ht := abs_real_inner_le_norm t.v (v+x • t.v-p)
  rw [t.norm,one_mul,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,t.norm] at ht
  rw [inner_sub_right,←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [show x-(⟪t.v,p⟫_ℝ-⟪t.v,v⟫_ℝ)=⟪t.v,v⟫_ℝ+x*1^2-⟪t.v,p⟫_ℝ by ring]
  exact ht

theorem column_needed [Fintype K] [Fintype L] (hw : linearAxis W f)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (h : fogFits online (W ∘ axisAt b) M K L (9*R^2)) :
    columnFit online (lineRail f b) M K R := by
  obtain ⟨v,t,hv⟩ := hw.2.2
  obtain ⟨z,P,hz,he⟩ := paired_any hk hl h
  let C : ColumnRows M K := ⟨fun j => ⟪t.v,P.point j-v⟫_ℝ,P.mark,P.pick⟩
  refine ⟨z,C,hz,fun w => ⟨(he w).1,?_⟩⟩
  have hh := (he w).2
  simp only [fair,Function.comp_apply,hv] at hh
  unfold columnCost lineRail
  dsimp only [C]
  have ht (q) := rail_project t v (P.point (P.pick (z w) q)) (f (axisAt b w).val)
  linarith only [hh,ht true,ht false]

theorem column_deploy (hw : linearAxis W f)
    (h : columnFit online (lineRail f b) M K R) :
    fogFits online (W ∘ axisAt b) M K (K × Bool) (9*R^2) := by
  obtain ⟨v,t,hv⟩ := hw.2.2
  obtain ⟨z,C,hz,he⟩ := h
  let P : Partners J M K := ⟨fun j => v+C.point j • t.v,C.tag,C.pick⟩
  apply fog_deploy
  refine ⟨z,separateEnds P,hz,fun w => ⟨fun r => ?_,?_⟩⟩
  · simp [separateEnds,laneSlot,centerSocket,P,(he w).1 r]
  have hh := (he w).2
  unfold columnCost lineRail at hh
  simp only [laneSlot,separateEnds,star_center_cost,fair,Function.comp_apply,hv,P,
    add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,t.norm,mul_one,sq_abs]
  linarith only [hh]

theorem column_supply [Fintype K] [Fintype L] (hw : linearAxis W f)
    (hl : 2*Fintype.card K≤Fintype.card L) (h : columnFit online (lineRail f b) M K R) :
    fogFits online (W ∘ axisAt b) M K L (9*R^2) := by
  have hm : Nonempty M := by obtain ⟨z,_⟩ := h;exact ⟨z []⟩
  have hk : Nonempty K := by obtain ⟨z,C,_⟩ := h;exact ⟨C.pick (z []) false⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (K × Bool)≤Fintype.card L by
      rw [Fintype.card_prod,Fintype.card_bool];omega)
  exact fog_extend (Function.Embedding.refl M) (Function.Embedding.refl K) i (column_deploy hw h)

end AxisColumn

section RankColumns

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

def columnRange (f : ℝ → ℝ) (C : ColumnRows M K) (m : M) (R : ℝ) :=
  {x | x∈Set.Icc (0:ℝ) 1 ∧ columnCost C m (f x)≤2*R^2 ∧ columnValid C m}

theorem column_closed (hw : linearAxis W f) (C : ColumnRows M K) (m : M) :
    isIntervalTest (columnRange f C m R) := by
  constructor
  · by_cases h : columnValid C m
    · simp only [columnRange,h,and_true]
      have ht : Continuous (columnCost C m) := by unfold columnCost;fun_prop
      exact isClosed_Icc.isClosed_le (ht.comp_continuousOn hw.2.1) continuousOn_const
    simp [columnRange,h]
  rintro x y u ⟨hx,hx',hh⟩ ⟨hy,hy',_⟩ hu
  have ha : u∈Set.Icc (0:ℝ) 1 := ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩
  exact ⟨ha,column_convex C m hx' hy'
    ⟨hw.1.monotoneOn hx ha hu.1,hw.1.monotoneOn ha hy hu.2⟩,hh⟩

theorem rank_columns [Fintype M] (hw : linearAxis W f) (hb : Function.Surjective b)
    (h : columnFit online (lineRail f b) M K R) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      ∃ C : ColumnRows (Cell G) K,railServes C (railGrid hw.1 hg) R := by
  obtain ⟨z,P,hz,he⟩ := h
  obtain ⟨G,hg,hd,hc⟩ := axis_partition hb (fun m => column_closed (R:=R) hw P m) hz
    (fun w => ⟨(axisAt b w).property,(he w).2,(he w).1⟩)
  choose m hm using hc
  let C : ColumnRows (Cell G) K := ⟨P.point,P.tag,fun i => P.pick (m i)⟩
  exact ⟨G,hg,hd,C,fun i => ⟨(hm i).1.2.2,fun x hx =>
    column_convex P (m i) (hm i).1.2.1 (hm i).2.2.1 hx⟩⟩

theorem columns_pay [Fintype M] [Fintype K] [Fintype L] (hw : linearAxis W f)
    (hb : Function.Surjective b) (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (hr : 0≤R) (h : fogFits online (W ∘ axisAt b) M K L (9*R^2)) :
    spanSize f≤R*jointCap (Fintype.card M) (Fintype.card K) := by
  obtain ⟨G,hg,hd,C,hc⟩ := rank_columns hw hb (column_needed hw hk hl h)
  have hn : Nonempty (Cell G) := ⟨axisName b G []⟩
  have ht := column_pay hr hc Finset.univ_nonempty
  rw [trains_exact,Finset.card_univ,cell_count hg] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (joint_le (by omega) hk hd.1 le_rfl) hr)

theorem ranks_supply [Fintype M] [Fintype K] [Fintype L] (hw : linearAxis W f)
    {hg : CutsIn G} (hb : I → Bool) (hd : routeDomain online G (Fintype.card M))
    {C : ColumnRows (Cell G) K} (hc : railServes C (railGrid hw.1 hg) R)
    (hl : 2*Fintype.card K≤Fintype.card L) :
    fogFits online (W ∘ axisAt hb) M K L (9*R^2) := by
  have ht : columnFit online (lineRail f hb) (Cell G) K R := by
    refine ⟨axisName hb G,C,axis_writes hb hg hd.2,fun w => ⟨(hc _).1,(hc _).2 _ ?_⟩⟩
    exact ⟨hw.1.monotoneOn (listed_unit hg (listed_left _)) (axisAt hb w).property
      (cell_lower G (axisAt hb w).property.1),
      hw.1.monotoneOn (axisAt hb w).property (boundary_in hg _)
        (boundary_covers hg _ (axis_lt _ _)).le⟩
  have hm : Nonempty (Cell G) := ⟨axisName hb G []⟩
  have hk : Nonempty K := ⟨C.pick (axisName hb G []) false⟩
  have hn : Nonempty L := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le
    (Nat.mul_pos (by decide) Fintype.card_pos) hl)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Cell G)≤Fintype.card M from (cell_count hg).trans_le hd.1)
  exact fog_extend i (Function.Embedding.refl K) (Function.Embedding.refl L) (column_supply hw hl ht)

theorem columns_online_iff [Fintype M] [Fintype K] [Fintype L] (hw : linearAxis W f)
    (hb : Function.Surjective b) (hk : 2≤Fintype.card K) (hl : 2*Fintype.card K≤Fintype.card L) :
    fogFits true (W ∘ axisAt b) M K L (9*R^2) ↔
      ∃ G∈(wallGrid (Fintype.card M)).powerset,∃ hg : CutsIn G,
        routeDomain true G (Fintype.card M) ∧
        ∃ C : ColumnRows (Cell G) K,railServes C (railGrid hw.1 hg) R := by
  constructor
  · intro h
    obtain ⟨G,hg,hd,C,hc⟩ := rank_columns hw hb (column_needed hw hk (by omega) h)
    exact ⟨G,Finset.mem_powerset.mpr (wall_grid hg hd),hg,hd,C,hc⟩
  rintro ⟨G,_,hg,hd,C,hc⟩
  exact ranks_supply hw b hd hc hl

end RankColumns

section ColumnBoard

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

theorem rail_reach (n : ℕ) : railCap n=2*reach n := by
  rw [←sq_eq_sq₀ (rail_nn _) (mul_nonneg (by norm_num : (0:ℝ)≤2) (reach_nonnegative _)),
    rail_sq,mul_pow,reach_sq]
  simp only [denom,ite_true]
  ring

theorem joint_span (m k : ℕ) : jointCap m k=2*spanCost m k := by
  have ht : railSingles m k=singles m k := min_comm _ _
  have hh : railRun m k=remainder m k := by rw [railRun,remainder,ht]
  rw [jointCap,ht,hh,rail_reach,spanCost]
  ring

def railTarget (f : ℝ → ℝ) (m k : ℕ) := 9*(spanSize f/jointCap m k)^2

def columnBoard (A : Chart M K) (a v : ℝ) : ColumnRows M K :=
  ⟨fun j => a+(A.value j+1)*v/2,fun j => (A.owner j).2,A.atSlot⟩

theorem column_rescale (A : Chart M K) (m : M) (a v x : ℝ) :
    columnCost (columnBoard A a v) m (a+v*x)=v^2/2*A.fee m x := by
  unfold columnCost columnBoard Chart.fee Chart.rate lens ripple
  dsimp only
  ring

theorem line_columns (hw : linearAxis W f) {A : Chart M K} {e : Bool}
    {m k : ℕ} (ha : validBoard A e (trade m k)) (b : I → Bool) :
    columnFit false (lineRail f b) M K (spanSize f/jointCap m k) := by
  let C := columnBoard A (f 0) (spanSize f)
  have hh (w : List I) : ∃ i,columnValid C i ∧
      columnCost C i (lineRail f b w)≤2*(spanSize f/jointCap m k)^2 := by
    let x := (lineRail f b w-f 0)/spanSize f
    have hx : unitPt x := by
      unfold x
      rw [unitPt,le_div_iff₀ (span_size hw),div_le_iff₀ (span_size hw),zero_mul,one_mul]
      exact ⟨sub_nonneg.mpr (hw.1.monotoneOn atZero (axisAt b w).property (axisAt b w).property.1),
        sub_le_sub_right (hw.1.monotoneOn (axisAt b w).property atOne (axisAt b w).property.2) _⟩
    obtain ⟨i,hi,he⟩ := ha _ hx
    refine ⟨i,fun z => congrArg Prod.snd (hi z),?_⟩
    have ht : lineRail f b w=f 0+spanSize f*x := by
      unfold x
      rw [mul_div_cancel₀ _ (span_size hw).ne']
      ring
    rw [ht,column_rescale]
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤spanSize f^2/2)).trans
    rw [trade,joint_span]
    exact (by ring : spanSize f^2/2*(1/spanCost m k^2)=2*(spanSize f/(2*spanCost m k))^2).le
  choose z hz using hh
  exact ⟨z,C,fun h => (Bool.false_ne_true h).elim,hz⟩

theorem rail_terminal [Fintype M] [Fintype K] [Fintype L] [Nonempty M]
    (hw : linearAxis W f) (b : I → Bool)
    (hk : 2≤Fintype.card K) (hl : 2*Fintype.card K≤Fintype.card L) :
    fogFits false (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K)) := by
  obtain ⟨A,B,hA,hB,P,hm,hk',hp⟩ :=
    board_built (show usable (Fintype.card M) (Fintype.card K) _ from
      ⟨Fintype.card_pos,hk,le_rfl⟩) true
  have hh := column_deploy hw (line_columns hw hp b)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hm
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hk'
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (B × Bool)≤Fintype.card L by
      rw [Fintype.card_prod,Fintype.card_bool];omega)
  have ha : Nonempty A := by obtain ⟨i,_⟩ := hp 0 atZero;exact ⟨i⟩
  have hb : Nonempty B := ⟨P.atSlot (Classical.choice ha) true⟩
  exact fog_extend i j k hh

end ColumnBoard

section RailFront

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable [Fintype M] [Fintype K] [Fintype L] [Nonempty M]

theorem rail_lower (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (h : fogFits online (W ∘ axisAt b) M K L E) :
    railTarget f (Fintype.card M) (Fintype.card K)≤E := by
  have he := floor_sample (sampled_necessary h 0)
  have ht : E=9*√(E/9)^2 := by rw [sq_sqrt (by positivity)];ring
  rw [ht] at h ⊢
  have hv := columns_pay hw hb hk hl (Real.sqrt_nonneg _) h
  have hp := joint_pos (Fintype.card_pos (α:=M)) hk
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (span_size hw).le hp.le)
    ((div_le_iff₀ hp).mpr hv) _) (by norm_num)

theorem rail_terminal_iff (hw : linearAxis W f) (hb : Function.Surjective b)
    (hk : 2≤Fintype.card K) (hl : 2*Fintype.card K≤Fintype.card L) :
    fogFits false (W ∘ axisAt b) M K L E ↔
      railTarget f (Fintype.card M) (Fintype.card K)≤E :=
  ⟨rail_lower hw hb hk (by omega),raise_risk (rail_terminal hw b hk hl)⟩

theorem rail_terminal_min [Nonempty K] [Nonempty L] (hw : linearAxis W f)
    (hb : Function.Surjective b)
    (hk : 2≤Fintype.card K) (hl : 2*Fintype.card K≤Fintype.card L) :
    optimalExtra false (W ∘ axisAt b) M K L=railTarget f (Fintype.card M) (Fintype.card K) :=
  le_antisymm (floor_value (rail_terminal hw b hk hl)) (rail_lower hw hb hk (by omega)
    ((ordered_best (M:=M) (K:=K) (L:=L) (online:=false)
      (line_segments hw) hb).mpr le_rfl))

theorem rate_terminal_min [Nonempty K] [Nonempty L] (t : Facing J)
    (hb : Function.Surjective b)
    (hk : 2≤Fintype.card K) (hl : 2*Fintype.card K≤Fintype.card L) :
    optimalExtra false (rateFog t ∘ axisAt b) M K L=
      9*((265/819)/jointCap (Fintype.card M) (Fintype.card K))^2 := by
  rw [rail_terminal_min (rate_linear t) hb hk hl,railTarget,span_rate]

end RailFront

end Feedback

#print axioms Feedback.collapse_includes
#print axioms Feedback.trains_exact
#print axioms Feedback.column_convex
#print axioms Feedback.rail_project
#print axioms Feedback.column_needed
#print axioms Feedback.column_deploy
#print axioms Feedback.column_supply
#print axioms Feedback.column_closed
#print axioms Feedback.rank_columns
#print axioms Feedback.columns_pay
#print axioms Feedback.ranks_supply
#print axioms Feedback.columns_online_iff
#print axioms Feedback.rail_reach
#print axioms Feedback.joint_span
#print axioms Feedback.column_rescale
#print axioms Feedback.line_columns
#print axioms Feedback.rail_terminal
#print axioms Feedback.rail_lower
#print axioms Feedback.rail_terminal_iff
#print axioms Feedback.rail_terminal_min
#print axioms Feedback.rate_terminal_min
