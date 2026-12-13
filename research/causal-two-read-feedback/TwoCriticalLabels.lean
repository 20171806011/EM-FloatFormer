import TwoSeamEquality

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section AxisTrim

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J M K L}

def clipLine (a c q : ℝ) := max a (min c q)

theorem clip_line_in (ha : a≤c) (q : ℝ) : clipLine a c q∈Set.Icc a c :=
  ⟨le_max_left _ _,max_le ha (min_le_left _ _)⟩

theorem clip_line_bill (hx : x∈Set.Icc a c) (q : ℝ) :
    (x-clipLine a c q)^2+(q-clipLine a c q)^2≤(x-q)^2 := by
  unfold clipLine
  rcases le_total q a with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h)]
  rcases le_total q c with hc|hc
  · rw [min_eq_right hc,max_eq_right h,sub_self]
    norm_num
  rw [min_eq_left hc,max_eq_right (hx.1.trans hx.2)]
  linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hc)]

def linePoint (v : Plane J) (t : Facing J) (s : Socket J) := ⟪t.v,s.x-v⟫_ℝ

def lineLoss (a c : ℝ) (v : Plane J) (t : Facing J) (s : Socket J) :=
  9*‖linePoint v t s • t.v-(s.x-v)‖^2+(s.a-4)^2+radialSpread s.p+
    9*(linePoint v t s-clipLine a c (linePoint v t s))^2

theorem line_loss_pos (a c : ℝ) (v : Plane J) (t : Facing J) (s : Socket J) :
    0≤lineLoss a c v t s := by unfold lineLoss radialSpread;positivity

theorem line_split (v : Plane J) (t : Facing J) (s : Socket J) (x : ℝ) :
    ‖v+x • t.v-s.x‖^2=‖linePoint v t s • t.v-(s.x-v)‖^2+(x-linePoint v t s)^2 := by
  rw [show v+x • t.v-s.x=x • t.v-(s.x-v) by abel]
  unfold linePoint
  simp only [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,t.norm,
    mul_one,sq_abs]
  ring

theorem line_loss_bill (v : Plane J) (t : Facing J) (s : Socket J)
    (hx : x∈Set.Icc a c) :
    9*(x-clipLine a c (linePoint v t s))^2+lineLoss a c v t s≤flatBill (v+x • t.v) s := by
  rw [flatBill,line_split,lineLoss]
  linarith only [clip_line_bill hx (linePoint v t s)]

theorem line_loss_exact (h : lineLoss a c v t s=0) :
    s.x=v+clipLine a c (linePoint v t s) • t.v ∧ s.a=4 ∧
      ∀ y,s.p y^2=16+9*‖s.x‖^2 := by
  unfold lineLoss radialSpread at h
  have h₁ := sq_nonneg ‖linePoint v t s • t.v-(s.x-v)‖
  have h₂ := sq_nonneg (s.a-4)
  have h₃ := sq_nonneg ((s.p true-s.p false)/2)
  have h₄ := sq_nonneg (linePoint v t s-clipLine a c (linePoint v t s))
  have hx : linePoint v t s • t.v=s.x-v := sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,h₂,h₃,h₄,h₁])))
  have ha : s.a=4 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,h₁,h₂,h₃,h₄]))
  have hp : s.p true=s.p false := by
    have hh : (s.p true-s.p false)/2=0 :=
      sq_eq_zero_iff.mp (by linarith only [h,h₁,h₂,h₃,h₄])
    linarith only [hh]
  have he : linePoint v t s=clipLine a c (linePoint v t s) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,h₁,h₂,h₃,h₄]))
  refine ⟨?_,ha,fun y => ?_⟩
  · rw [←he,hx]
    abel
  have hh := s.joins
  rw [ha,radialMean,fair,hp] at hh
  cases y <;> linarith only [hh,congrArg (fun z => z^2) hp]

end AxisTrim

section PriceColumns

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J M K L}

def priceColumns (f : ℝ → ℝ) (v : Plane J) (t : Facing J) (B : BallTables J M K L) :
    ColumnRows M K :=
  ⟨fun j => clipLine (f 0) (f 1) (linePoint v t (B.slot j)),fun j => (B.slot j).sign,B.pick⟩

def axisCharge (f : ℝ → ℝ) (v : Plane J) (t : Facing J)
    (B : BallTables J M K L) (m : M) (x : ℝ) :=
  9*columnCost (priceColumns f v t B) m x+lineLoss (f 0) (f 1) v t (laneSlot B m false)+
    lineLoss (f 0) (f 1) v t (laneSlot B m true)

theorem price_real (v : Plane J) (t : Facing J) (B : BallTables J M K L)
    (m : M) (hx : x∈Set.Icc (f 0) (f 1)) :
    axisCharge f v t B m x≤2*fair (fun r => flatBill (v+x • t.v) (laneSlot B m r)) := by
  have hh (r : Bool) := line_loss_bill v t (laneSlot B m r) hx
  simp only [axisCharge,columnCost,priceColumns,fair]
  unfold laneSlot at hh ⊢
  linarith only [hh true,hh false]

theorem price_simple (v : Plane J) (t : Facing J) (B : BallTables J M K L)
    (m : M) (x : ℝ) :
    9*columnCost (priceColumns f v t B) m x≤axisCharge f v t B m x :=
  le_trans (le_add_of_nonneg_right (line_loss_pos _ _ _ _ _))
    (le_add_of_nonneg_right (line_loss_pos _ _ _ _ _))

def lineAffordable (f : ℝ → ℝ) (v : Plane J) (t : Facing J)
    (B : BallTables J M K L) (m : M) (E : ℝ) :=
  {x | x∈Set.Icc (0:ℝ) 1 ∧ axisCharge f v t B m (f x)≤2*E ∧ ballWired B m}

theorem axis_price_interval (hw : linearAxis W f) (v : Plane J) (t : Facing J)
    (B : BallTables J M K L) (m : M) (E : ℝ) : isIntervalTest (lineAffordable f v t B m E) := by
  constructor
  · by_cases h : ballWired B m
    · simp only [lineAffordable,h,and_true]
      have ht : Continuous (axisCharge f v t B m) := by unfold axisCharge columnCost;fun_prop
      exact isClosed_Icc.isClosed_le (ht.comp_continuousOn hw.2.1) continuousOn_const
    simp [lineAffordable,h]
  rintro x y z ⟨hx,hx',hh⟩ ⟨hy,hy',_⟩ hu
  have ha : z∈Set.Icc (0:ℝ) 1 := ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩
  refine ⟨ha,?_,hh⟩
  let d := lineLoss (f 0) (f 1) v t (laneSlot B m false)+
    lineLoss (f 0) (f 1) v t (laneSlot B m true)
  unfold axisCharge at hx' hy' ⊢
  have he := column_convex (priceColumns f v t B) m (x:=f x) (y:=f y)
    (u:=f z) (E:=(2*E-d)/9)
    (by unfold d;linarith only [hx']) (by unfold d;linarith only [hy'])
    ⟨hw.1.monotoneOn hx ha hu.1,hw.1.monotoneOn ha hy hu.2⟩
  unfold d at he
  linarith only [he]

def lineEnds (f : ℝ → ℝ) (v : Plane J) (t : Facing J) {G : Finset ℝ}
    (hg : CutsIn G) (B : BallTables J (Cell G) K L) (R : ℝ) :=
  ∀ i,ballWired B i ∧ axisCharge f v t B i (f i.val)≤2*(9*R^2) ∧
    axisCharge f v t B i (f (boundary hg i))≤2*(9*R^2)

theorem price_rails [Fintype M] [Fintype K] [Fintype L] (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (hb : Function.Surjective b) (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (h : fogFits online (W ∘ axisAt b) M K L (9*R^2)) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      ∃ B : BallTables J (Cell G) K L,lineEnds f v t hg B R := by
  obtain ⟨z,B,hz,he⟩ := (public_all_balls _ _ _ hk hl _).mp h
  have hu (w : List I) : (axisAt b w).val∈lineAffordable f v t B (z w) (9*R^2) := by
    let x := axisAt b w
    have hx : f x.val∈Set.Icc (f 0) (f 1) :=
      ⟨hw.1.monotoneOn atZero x.property x.property.1,
        hw.1.monotoneOn x.property atOne x.property.2⟩
    have hh := (he w).2
    simp only [Function.comp_apply,hv] at hh
    exact ⟨x.property,(price_real _ _ _ _ hx).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num)),(he w).1⟩
  obtain ⟨G,hg,hd,hc⟩ := axis_partition hb (fun m => axis_price_interval hw v t B m _) hz hu
  choose p hp using hc
  exact ⟨G,hg,hd,⟨B.slot,B.pick ∘ p,B.last,B.book⟩,fun i =>
    ⟨(hp i).1.2.2,(hp i).1.2.1,(hp i).2.2.1⟩⟩

end PriceColumns

section SmallFloor

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J M K L}

theorem at_most_three [Fintype L] (hl : Fintype.card L≤3)
    (F : Fog J H) (D : VectorTables J M K L) (m : M) :
    9*‖fogMean F‖^2<fogCost F (vectorRow D m) := by
  have ht := base_range F
  unfold baseW at ht
  rcases lt_or_ge (fogCost F (vectorRow D m)) 32 with hd|hd
  · obtain ⟨r,hr⟩ := three_loop hl F hd
    have he := loop_bill F hr
    have hh (r : Bool) : 0≤sideBill F D m r := fog_lane_nonneg F (side_cap _ _ _) _ _
    rw [side_risk,fair]
    unfold baseW at he
    cases r <;> linarith only [ht.2,he,hh false,hh true]
  linarith only [ht.2,hd]

theorem last_wall (hg : CutsIn G) : ∃ j : Cell G,boundary hg j=1 := by
  have hh : Nonempty (Cell G) := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  obtain ⟨j,_,hv⟩ := Finset.exists_max_image (Finset.univ : Finset (Cell G)) Subtype.val
    Finset.univ_nonempty
  refine ⟨j,(Finset.mem_insert.mp (boundary_mem hg j).1).resolve_right ?_⟩
  intro h
  exact (boundary_mem hg j).2.not_ge
    (hv ⟨_,Finset.mem_insert_of_mem h⟩ (Finset.mem_univ _))

theorem tiny_above [Fintype M] [Fintype L] (hw : linearAxis W f) (hb : Function.Surjective b)
    (hl : Fintype.card L≤3) (h : fogFits online (W ∘ axisAt b) M K L E) :
    9*(spanSize f/2)^2<E := by
  obtain ⟨G,hg,_,D,hd⟩ := wall_necessary (line_segments hw) hb h
  obtain ⟨j,hj⟩ := last_wall hg
  let i : Cell G := ⟨0,Finset.mem_insert_self _ _⟩
  let u := rankWall hg i false
  let v := rankWall hg j true
  have hu : 9*‖fogMean (W u)‖^2<E :=
    (at_most_three hl (W u) D i).trans_le (hd (i,false))
  have hv : 9*‖fogMean (W v)‖^2<E :=
    (at_most_three hl (W v) D j).trans_le (hd (j,true))
  have he := norm_sub_le (fogMean (W v)) (fogMean (W u))
  rw [line_distance hw,show v.val=1 from hj,show u.val=0 from rfl,
    abs_of_pos (show 0<f 1-f 0 from span_size hw)] at he
  have hh := pow_le_pow_left₀ (span_size hw).le he 2
  linarith only [hh,hu,hv,sq_nonneg (‖fogMean (W v)‖-‖fogMean (W u)‖)]

theorem joint_four [Fintype M] [Fintype K] [Fintype L] [Nonempty M]
    (hw : linearAxis W f) (hb : Function.Surjective b) (hk : 2≤Fintype.card K)
    (h : fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K))) :
    4≤Fintype.card L := by
  by_contra! hl
  have ht := tiny_above hw hb (by omega) h
  have hp : 2≤jointCap (Fintype.card M) (Fintype.card K) := by
    have hv := joint_le (m:=1) (k:=2) (by decide) le_rfl (Fintype.card_pos (α:=M)) hk
    rw [joint_full (by decide) (by decide)] at hv
    norm_num at hv
    exact hv
  exact ht.not_ge (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (span_size hw).le (by linarith only [hp]))
      (div_le_div_of_nonneg_left (span_size hw).le (by norm_num) hp) 2) (by norm_num))

end SmallFloor

section SettledGrid

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}

theorem prices_serve (hs : StrictMonoOn f (Set.Icc 0 1)) (h : lineEnds f v t hg B R) :
    railServes (priceColumns f v t B) (railGrid hs hg) R := by
  intro i
  have hh (x : ℝ) (hx : axisCharge f v t B i x≤2*(9*R^2)) :
      columnCost (priceColumns f v t B) i x≤2*R^2 := by
    linarith only [hx,price_simple (f:=f) v t B i x]
  exact ⟨fun r => ((h i).1 r).1,fun x hx =>
    column_convex _ i (hh _ (h i).2.1) (hh _ (h i).2.2) hx⟩

def railRadius (f : ℝ → ℝ) (m k : ℕ) := spanSize f/jointCap m k

theorem rail_radius (hs : StrictMonoOn f (Set.Icc 0 1)) (hm : 0<m) (hk : 2≤k) :
    0<railRadius f m k :=
  div_pos (sub_pos.mpr (hs atZero atOne zero_lt_one)) (joint_pos hm hk)

theorem rail_total (hs : StrictMonoOn f (Set.Icc 0 1)) (hg : CutsIn G) (hm : 0<m) (hk : 2≤k) :
    trains (railGrid hs hg) Finset.univ=railRadius f m k*jointCap m k := by
  rw [trains_exact,railRadius,div_mul_cancel₀ _ (joint_pos hm hk).ne']

def settledGrid [Fintype K] (hs : StrictMonoOn f (Set.Icc 0 1)) (v : Plane J) (t : Facing J)
    {G : Finset ℝ} (hg : CutsIn G) (B : BallTables J (Cell G) K L) (m k : ℕ) :=
  JointBoundary m k (priceColumns f v t B) (railGrid hs hg) Finset.univ (railRadius f m k) ∧
    lineEnds f v t hg B (railRadius f m k)

theorem grid_at_floor [Fintype M] [Fintype K] [Fintype L] [Nonempty M] (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v) (hb : Function.Surjective b)
    (hk : Fintype.card M+1≤Fintype.card K) (hu : Fintype.card K≤2*Fintype.card M)
    (h : fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K))) :
    ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G (Fintype.card M) ∧
      ∃ B : BallTables J (Cell G) K L,settledGrid hw.1 v t hg B (Fintype.card M) (Fintype.card K) := by
  have hp : 0<Fintype.card M := Fintype.card_pos
  have hk' : 2≤Fintype.card K := by omega
  have hl := joint_four hw hb hk' h
  obtain ⟨G,hg,hd,B,hB⟩ := price_rails hw hv hb hk' hl h
  have hn : Nonempty (Cell G) := ⟨axisName b G []⟩
  refine ⟨G,hg,hd,B,⟨hk,hu,le_rfl,?_,Finset.univ_nonempty,rail_radius hw.1 hp hk',
    prices_serve hw.1 hB,(rail_total hw.1 hg hp hk').ge⟩,hB⟩
  rw [Finset.card_univ,cell_count hg]
  exact hd.1

theorem settled_exact [Fintype K] (h : settledGrid hs v t hg B m k) (j : K) :
    lineLoss (f 0) (f 1) v t (B.slot j)=0 := by
  obtain ⟨i,hi,r,hj⟩ := joint_uses h.1 j
  have hx := ((joint_boundary_rows h.1).1 i hi).2
  change columnCost (priceColumns f v t B) i (f (boundary hg i))=_ at hx
  have hu := (h.2 i).2.2
  rw [axisCharge,hx] at hu
  rw [←hj]
  change lineLoss (f 0) (f 1) v t (laneSlot B i r)=0
  have hh (z) := line_loss_pos (f 0) (f 1) v t (laneSlot B i z)
  cases r <;> linarith only [hu,hh false,hh true]

theorem settled_outputs [Fintype K] (h : settledGrid hs v t hg B m k) (j : K) (y : Bool) :
    B.book (B.last j y)=((B.slot j).sign,y,(B.slot j).p y) := by
  obtain ⟨i,_,r,hj⟩ := joint_uses h.1 j
  change B.pick i r=j at hj
  rw [←hj]
  have hh := (h.2 i).1 r
  change B.book _=((laneSlot B i r).sign,_,_)
  rw [hh.1]
  exact hh.2 y

end SettledGrid

section ColumnLabels

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}

def axisAmplitude (v : Plane J) (t : Facing J) (x : ℝ) :=
  √(16+9*‖v+x • t.v‖^2)

def labelAt (v : Plane J) (t : Facing J) (C : ColumnRows M K) (p : K × Bool) :=
  (C.tag p.1,p.2,axisAmplitude v t (C.point p.1))

def labelSet [Fintype K] (v : Plane J) (t : Facing J) (C : ColumnRows M K) :=
  Finset.univ.image (labelAt v t C)

theorem settled_label [Fintype K] (h : settledGrid hs v t hg B m k) (j : K) (y : Bool) :
    B.book (B.last j y)=labelAt v t (priceColumns f v t B) (j,y) := by
  rw [settled_outputs h]
  have he := line_loss_exact (settled_exact h j)
  have hh := he.2.2 y
  rw [he.1] at hh
  change ((B.slot j).sign,y,(B.slot j).p y)=((B.slot j).sign,y,
    √(16+9*‖v+clipLine (f 0) (f 1) (linePoint v t (B.slot j)) • t.v‖^2))
  rw [←hh,Real.sqrt_sq ((B.slot j).radial y)]

theorem labels_forced [Fintype K] [Fintype L] (h : settledGrid hs v t hg B m k) :
    (labelSet v t (priceColumns f v t B)).card≤Fintype.card L := by
  have hh : labelSet v t (priceColumns f v t B)⊆Finset.univ.image B.book := by
    intro q hq
    obtain ⟨⟨j,y⟩,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨B.last j y,Finset.mem_univ _,settled_label h j y⟩
  exact (Finset.card_le_card hh).trans (Finset.card_image_le.trans Finset.card_univ.le)

variable [Fintype K]

def columnEnds (v : Plane J) (t : Facing J) (C : ColumnRows M K) :
    BallTables J M K (↥(labelSet v t C)) where
  slot j := centerSocket (C.tag j) (v+C.point j • t.v)
  pick := C.pick
  last j y := ⟨labelAt v t C (j,y),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  book l := l.val

theorem column_ready (v : Plane J) (t : Facing J) {C : ColumnRows M K} {i : M}
    (h : columnValid C i) : ballWired (columnEnds v t C) i := by
  intro r
  refine ⟨h r,fun y => ?_⟩
  simp only [columnEnds,laneSlot,centerSocket,labelAt,axisAmplitude,h r]

theorem column_fee (v : Plane J) (t : Facing J) (C : ColumnRows M K) (i : M) (x : ℝ) :
    fair (fun r => flatBill (v+x • t.v) (laneSlot (columnEnds v t C) i r))=
      9*columnCost C i x/2 := by
  simp only [laneSlot,columnEnds,star_center_cost,fair,add_sub_add_left_eq_sub,←sub_smul,
    norm_smul,Real.norm_eq_abs,t.norm,mul_one,sq_abs,columnCost]
  ring

theorem column_finish [Fintype L] (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (C : ColumnRows M K) {z : List I → M}
    (hz : writes online z)
    (he : ∀ w,columnValid C (z w) ∧ columnCost C (z w) (lineRail f b w)≤2*R^2)
    (hl : (labelSet v t C).card≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (9*R^2) := by
  have hh : flatBalls online (fun w => fogMean ((W ∘ axisAt b) w)) M K (↥(labelSet v t C))
      (9*R^2) := by
    refine ⟨z,columnEnds v t C,hz,fun w => ⟨column_ready _ _ (he w).1,?_⟩⟩
    simp only [Function.comp_apply,hv,column_fee]
    have hu := (he w).2
    unfold lineRail at hu
    linarith only [hu]
  have hm : Nonempty M := ⟨z []⟩
  have hk : Nonempty K := ⟨C.pick (z []) false⟩
  have hs : Nonempty (↥(labelSet v t C)) := ⟨(columnEnds v t C).last (C.pick (z []) false) true⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥(labelSet v t C))≤Fintype.card L from (Fintype.card_coe _).trans_le hl)
  exact fog_extend (Function.Embedding.refl M) (Function.Embedding.refl K) i (fog_deploy hh)

end ColumnLabels

section RailLabels

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}

variable [Fintype M] [Fintype K] [Fintype L]

theorem finish_grid (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v) (b : I → Bool)
    (hd : routeDomain online G (Fintype.card M)) {C : ColumnRows (Cell G) K}
    (hc : railServes C (railGrid hw.1 hg) R)
    (hl : (labelSet v t C).card≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (9*R^2) := by
  have ht : ∀ w,columnValid C (axisName b G w) ∧
      columnCost C (axisName b G w) (lineRail f b w)≤2*R^2 := by
    intro w
    refine ⟨(hc _).1,(hc _).2 _ ?_⟩
    exact ⟨hw.1.monotoneOn (listed_unit hg (listed_left _)) (axisAt b w).property
      (cell_lower G (axisAt b w).property.1),
      hw.1.monotoneOn (axisAt b w).property (boundary_in hg _)
        (boundary_covers hg _ (axis_lt _ _)).le⟩
  have hm : Nonempty (Cell G) := ⟨axisName b G []⟩
  have hk : Nonempty K := ⟨C.pick (axisName b G []) false⟩
  have hn : Nonempty L := Fintype.card_pos_iff.mp
    ((Finset.card_pos.mpr (Finset.univ_nonempty.image _)).trans_le hl)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Cell G)≤Fintype.card M from (cell_count hg).trans_le hd.1)
  exact fog_extend i (Function.Embedding.refl K) (Function.Embedding.refl L)
    (column_finish hv C (axis_writes b hg hd.2) ht hl)

def railLayout (online : Bool) (hs : StrictMonoOn f (Set.Icc 0 1)) (v : Plane J)
    (t : Facing J) (m : ℕ) (K : Type) [Fintype K] (l : ℕ) (R : ℝ) :=
  ∃ (G : Finset ℝ) (hg : CutsIn G),routeDomain online G m ∧
    ∃ C : ColumnRows (Cell G) K,railServes C (railGrid hs hg) R ∧
      (labelSet v t C).card≤l

theorem rail_labels_exact [Nonempty M] (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v) (hb : Function.Surjective b)
    (hk : Fintype.card M+1≤Fintype.card K) (hu : Fintype.card K≤2*Fintype.card M) :
    fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K)) ↔
      railLayout online hw.1 v t (Fintype.card M) K (Fintype.card L)
        (railRadius f (Fintype.card M) (Fintype.card K)) := by
  constructor
  · intro h
    obtain ⟨G,hg,hd,B,hB⟩ := grid_at_floor hw hv hb hk hu h
    exact ⟨G,hg,hd,_,hB.1.chart,labels_forced hB⟩
  rintro ⟨G,hg,hd,C,hc,hl⟩
  exact finish_grid hw hv b hd hc hl

def separateRadius (f : ℝ → ℝ) (v : Plane J) (t : Facing J) :=
  Set.InjOn (axisAmplitude v t) (Set.Icc (f 0) (f 1))

omit [Fintype M] [Fintype L] in
theorem labels_distinct (h : settledGrid hs v t hg B m k)
    (hp : separateRadius f v t) :
    Function.Injective (labelAt v t (priceColumns f v t B)) := by
  rintro ⟨i,y⟩ ⟨j,z⟩ he
  simp only [labelAt,Prod.mk.injEq] at he
  obtain ⟨hi,hy,ha⟩ : (B.slot i).sign=(B.slot j).sign ∧ y=z ∧
      axisAmplitude v t ((priceColumns f v t B).point i)=
        axisAmplitude v t ((priceColumns f v t B).point j) := by
    simpa only [Prod.mk.injEq,priceColumns] using he
  have hh (i) : (priceColumns f v t B).point i∈Set.Icc (f 0) (f 1) :=
    clip_line_in (hs.monotoneOn atZero atOne zero_le_one) _
  exact Prod.ext (joint_columns_unique h.1 (Prod.ext hi (hp (hh i) (hh j) ha))) hy

theorem rail_labels_needed [Nonempty M] (hw : linearAxis W f)
    (hv : ∀ x,fogMean (W x)=v+f x.val • t.v) (hb : Function.Surjective b)
    (hp : separateRadius f v t)
    (hk : Fintype.card M+1≤Fintype.card K) (hu : Fintype.card K≤2*Fintype.card M)
    (h : fogFits online (W ∘ axisAt b) M K L (railTarget f (Fintype.card M) (Fintype.card K))) :
    2*Fintype.card K≤Fintype.card L := by
  obtain ⟨G,hg,_,B,hB⟩ := grid_at_floor hw hv hb hk hu h
  have hh := labels_forced hB
  rw [labelSet,Finset.card_image_of_injective _ (labels_distinct hB hp),Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool] at hh
  omega

end RailLabels

end Feedback

#print axioms Feedback.clip_line_in
#print axioms Feedback.clip_line_bill
#print axioms Feedback.line_loss_pos
#print axioms Feedback.line_split
#print axioms Feedback.line_loss_bill
#print axioms Feedback.line_loss_exact
#print axioms Feedback.price_real
#print axioms Feedback.price_simple
#print axioms Feedback.axis_price_interval
#print axioms Feedback.price_rails
#print axioms Feedback.at_most_three
#print axioms Feedback.last_wall
#print axioms Feedback.tiny_above
#print axioms Feedback.joint_four
#print axioms Feedback.prices_serve
#print axioms Feedback.rail_radius
#print axioms Feedback.rail_total
#print axioms Feedback.grid_at_floor
#print axioms Feedback.settled_exact
#print axioms Feedback.settled_outputs
#print axioms Feedback.settled_label
#print axioms Feedback.labels_forced
#print axioms Feedback.column_ready
#print axioms Feedback.column_fee
#print axioms Feedback.column_finish
#print axioms Feedback.finish_grid
#print axioms Feedback.rail_labels_exact
#print axioms Feedback.labels_distinct
#print axioms Feedback.rail_labels_needed
