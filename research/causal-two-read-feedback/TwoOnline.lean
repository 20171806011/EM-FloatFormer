import TwoBarriers

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Ranks

abbrev Cell (E : Finset ℝ) := ↥(insert 0 E : Finset ℝ)

def leftSet (E : Finset ℝ) (x : ℝ) := (insert 0 E : Finset ℝ).filter (fun t => t≤x)

def rightSet (E : Finset ℝ) (x : ℝ) := (insert 1 E : Finset ℝ).filter (fun t => x<t)

def gapFree (E : Finset ℝ) (l u : ℝ) := ∀ t∈E,l<t → t<u → False

variable {E : Finset ℝ} {x y u v : ℝ}

theorem left_live (E : Finset ℝ) (hx : 0≤x) : (leftSet E x).Nonempty :=
  ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hx⟩⟩

def leftCell (E : Finset ℝ) (hx : 0≤x) : Cell E :=
  ⟨(leftSet E x).max' (left_live E hx),
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩

theorem cell_count (h : CutsIn E) : Fintype.card (Cell E)=E.card+1 := by
  have he : 0∉E := fun ht => (lt_irrefl (0:ℝ)) (h _ ht).1
  unfold Cell
  rw [Fintype.card_coe,Finset.card_insert_of_notMem he]

theorem cell_bounded (h : CutsIn E) (j : Cell E) : 0≤j.val ∧ j.val<1 := by
  rcases Finset.mem_insert.mp j.property with he|he
  · rw [he]
    exact ⟨le_rfl,zero_lt_one⟩
  exact ⟨(h _ he).1.le,(h _ he).2⟩

theorem cell_lower (E : Finset ℝ) (hx : 0≤x) : (leftCell E hx).val≤x :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (left_live E hx))).2

theorem cell_greatest (hx : 0≤x) (hm : y∈(insert 0 E : Finset ℝ)) (hy : y≤x) :
    y≤(leftCell E hx).val :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hm,hy⟩)

theorem right_live (E : Finset ℝ) (hx : x<1) : (rightSet E x).Nonempty :=
  ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hx⟩⟩

def boundary (h : CutsIn E) (j : Cell E) : ℝ :=
  (rightSet E j.val).min' (right_live E (cell_bounded h j).2)

theorem boundary_mem (h : CutsIn E) (j : Cell E) :
    boundary h j∈(insert 1 E : Finset ℝ) ∧ j.val<boundary h j :=
  Finset.mem_filter.mp (Finset.min'_mem _ (right_live E (cell_bounded h j).2))

theorem boundary_in (h : CutsIn E) (j : Cell E) : unitPt (boundary h j) := by
  have hh := boundary_mem h j
  refine ⟨(cell_bounded h j).1.trans hh.2.le,?_⟩
  rcases Finset.mem_insert.mp hh.1 with he|he
  · exact he.le
  exact (h _ he).2.le

theorem boundary_gap (h : CutsIn E) (j : Cell E) :
    gapFree E j.val (boundary h j) := by
  intro t ht hl hu
  exact hu.not_ge (Finset.min'_le (rightSet E j.val) t
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht,hl⟩))

theorem boundary_covers (h : CutsIn E) (hx : 0≤x) (hu : x<1) :
    x<boundary h (leftCell E hx) := by
  have hh := boundary_mem h (leftCell E hx)
  rcases Finset.mem_insert.mp hh.1 with he|he
  · exact hu.trans_eq he.symm
  by_contra! hf
  exact hh.2.not_ge (cell_greatest hx (Finset.mem_insert_of_mem he) hf)

end Ranks

section RanksShift

variable {E : Finset ℝ} {x y : ℝ}

theorem coord_lt (w : Word) : coord w<1 := by
  induction w with
  | nil => norm_num [coord]
  | cons a w ih =>
    rw [coord,step]
    split <;> linarith only [ih]

theorem step_nonnegative {x : ℝ} (hx : 0≤x) (b : Bool) : 0≤step x b := by
  unfold step
  split <;> positivity

theorem cell_monotone (hx : 0≤x) (hy : 0≤y) (h : x≤y) :
    (leftCell E hx).val≤(leftCell E hy).val :=
  cell_greatest hy (leftCell E hx).property ((cell_lower E hx).trans h)

theorem rank_shift (h : CutsIn E) (hf : Forward E) (hx : 0≤x) (hu : x<1) (b : Bool) :
    leftCell E (step_nonnegative (cell_bounded h (leftCell E hx)).1 b)=
      leftCell E (step_nonnegative hx b) := by
  let j:=leftCell E hx
  let l:=leftCell E (step_nonnegative hx b)
  apply Subtype.ext
  apply le_antisymm (cell_monotone _ _ (step_mono (cell_lower E hx) _))
  by_contra! he
  have gt : step j.val b<l.val := by
    by_contra! hu'
    exact he.not_ge (cell_greatest _ l.property hu')
  have le : l.val≤step x b := cell_lower _ _
  have pos := (step_nonnegative (cell_bounded h j).1 b).trans_lt gt
  have mem : l.val∈E := (Finset.mem_insert.mp l.property).resolve_left pos.ne'
  let z : ℤ := if b then 1 else 0
  have hz : (z:ℝ)=(if b then 1 else 0) := by cases b <;> norm_num [z]
  rw [step,←hz] at gt le
  have ha : j.val<2*l.val-z := by linarith only [gt]
  have hb : 2*l.val-z≤x := by linarith only [le]
  have h₀ := (cell_bounded h j).1.trans ha.le
  have h₁ := hb.trans_lt hu
  have hd := twice_only pos.le (h _ mem).2 z h₀ h₁
  have hi : twice l.val∈(insert 0 E : Finset ℝ) := Finset.mem_insert.mpr (hf _ mem)
  rw [hd] at hi
  exact ha.not_ge (cell_greatest hx hi hb)

def rankRun (h : CutsIn E) : Process (Cell E) where
  beginAt := leftCell E (show (0:ℝ)≤0 from le_rfl)
  update j a := leftCell E (step_nonnegative (cell_bounded h j).1 a.1)

theorem rank_exact (h : CutsIn E) (hf : Forward E) (w : Word) :
    (rankRun h).run w=leftCell E (coord_in w).1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Process.run,ih]
    exact rank_shift h hf (coord_in w).1 (coord_lt w) a.1

end RanksShift

section RankTiles

variable {E : Finset ℝ} {x l u : ℝ} {n i : ℕ}

theorem tile_cover_gap (hn : 0<n) (hl : unitPt l) (hu : unitPt u)
    (h : l<u) (hg : gapFree (marks n) l u) :
    ∃ i<n,∀ x∈Set.Icc l u,
      ripple x∈Set.Icc (bottom true n i) (top true n i) := by
  let w:=center l u
  have hw : unitPt w := center_in hl hu
  obtain ⟨i,hi,h₀,h₁⟩ := tile_choice true hn (ripple_range hw)
  have hL : l<w := by unfold w center;linarith only [h]
  have hR : w<u := by unfold w center;linarith only [h]
  have hb : bottom true n i≤ripple l := by
    by_cases hz : i=0
    · rw [hz,start_bottom]
      exact (ripple_range hl).1
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hj,←tile_meet] at h₀ ⊢
    by_contra! ht
    apply hg (seam n j) (marked.mpr ⟨j,by omega,rfl⟩)
    · unfold seam
      unfold ripple at ht
      linarith only [ht]
    unfold seam
    unfold ripple at h₀
    linarith only [h₀,hR]
  have ht : ripple u≤top true n i := by
    by_cases hz : i+1=n
    · rw [end_top true hn hz]
      exact (ripple_range hu).2
    by_contra! ht
    apply hg (seam n i) (marked.mpr ⟨i,by omega,rfl⟩)
    · unfold seam
      unfold ripple at h₁
      linarith only [h₁,hL]
    unfold seam
    unfold ripple at ht
    linarith only [ht]
  refine ⟨i,hi,?_⟩
  intro x hx
  unfold ripple at hb ht ⊢
  constructor <;> linarith only [hx.1,hx.2,hb,ht]

theorem gap_less {F : Finset ℝ} (hh : E⊆F) (h : gapFree F l u) : gapFree E l u :=
  fun _ ht => h _ (hh ht)

theorem cells_cover (hn : 0<n) (h : CutsIn E) (hh : marks n⊆E) (j : Cell E) :
    ∃ i<n,∀ x∈Set.Icc j.val (boundary h j),
      residual true n i (ripple x)≤floorCost true n := by
  have hj := cell_bounded h j
  obtain ⟨i,hi,hw⟩ := tile_cover_gap hn ⟨hj.1,hj.2.le⟩ (boundary_in h j)
    (boundary_mem h j).2 (gap_less hh (boundary_gap h j))
  exact ⟨_,hi,fun _ hx => residual_pay true hi (hw _ hx)⟩

theorem rank_hit (h : CutsIn E) (w : Word) :
    coord w∈Set.Icc (leftCell E (coord_in w).1).val (boundary h (leftCell E (coord_in w).1)) :=
  ⟨cell_lower _ _,(boundary_covers h _ (coord_lt w)).le⟩

end RankTiles

section PassThrough

variable {M : Type} {s : Bool} {n : ℕ}

def addContext (s : Bool) (F : Process M) : Process (Context s × M) where
  beginAt := (⟨true,Or.inr rfl⟩,F.beginAt)
  update m a := (⟨method s a.2,method_valid _ _⟩,F.update m.2 a)

def tagged (s : Bool) (u : Word → M) (w : Word) : Context s × M :=
  (⟨signAt s w,word_valid _ _⟩,u w)

theorem context_updates (s : Bool) (F : Process M) :
    (addContext s F).run=tagged s F.run := by
  funext w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Process.run,ih]
    rfl

def linkIndex (j : Fin n) (r : Bool) : Fin (n+1) :=
  ⟨indexAt double n j.val r,Nat.lt_succ_of_le (slot_at double j.isLt r)⟩

theorem link_color (j : Fin n) (r : Bool) : color (linkIndex j r).val=r :=
  sign_at double j.isLt r

/-- The output memory need only communicate the within-context label
and the last receipt. It can reuse the same answers across contexts. -/
def interleaved (s : Bool) (f : M → Fin n) (t : Fin (n+1) → ℝ) :
    SDevice (Context s × M) (Context s × Fin (n+1)) (Fin (n+1) × Bool) where
  first _ := axis
  write m r := (m.1,linkIndex (f m.2) r)
  next j := aimAt j.1.val (color j.2.val) (t j.2)
  save j y := (j.2,y)
  answer p := readAt (color p.1.val) (t p.1) p.2

theorem interleaved_row (f : M → Fin n) (t : Fin (n+1) → ℝ)
    (e : Context s) (m : M) :
    testRow (interleaved s f t) (e,m)=
      polar e.val (fun r => t (linkIndex (f m) r)) := by
  unfold testRow reported
  simp only [interleaved,link_color,polar]

theorem interleaved_gap (f : M → Fin n) (t : Fin (n+1) → ℝ)
    (e : Context s) (m : M) (x : ℝ) :
    gap x e.val (testRow (interleaved s f t) (e,m))=
      lens (t (linkIndex (f m) false)) (t (linkIndex (f m) true)) (ripple x) := by
  rw [interleaved_row,polar_price]

def prescribed (n : ℕ) (j : Fin (n+1)) := lineFocus true n j.val

theorem prescribed_gap (f : M → Fin n) (e : Context s) (m : M) (x : ℝ) :
    gap x e.val (testRow (interleaved s f (prescribed n)) (e,m))=
      residual true n (f m).val (ripple x) := by
  rw [interleaved_gap]
  exact residual_at double (f m).isLt _

theorem copied_size (s : Bool) (M : Type) [Fintype M] :
    Fintype.card (Context s × M)=copies s (Fintype.card M) := by
  rw [Fintype.card_prod,context_count]
  cases s <;> simp [copies]

end PassThrough

section Deployment

/-- Only the three cardinalities are charged. The types are arbitrary and
the reports of one label are fixed before the question arrives. -/
def affordable (online s : Bool) (m k l : ℕ) (C : ℝ) :=
  ∃ (M K L : Type) (_ : Fintype M) (_ : Fintype K) (_ : Fintype L) (D : SDevice M K L),
    Fintype.card M≤m ∧ Fintype.card K≤k ∧ Fintype.card L≤l ∧ squareServes online s C D

variable {m n k l : ℕ} {C : ℝ} {online s : Bool}

theorem lift_cost (h : affordable online s m k l C) {m' k' l' : ℕ} {C' : ℝ}
    (hm : m≤m') (hk : k≤k') (hl : l≤l') (hc : C≤C') :
    affordable online s m' k' l' C' := by
  obtain ⟨M,K,L,hm',hk',hl',D,ha,hb,hd,u,hu,hF⟩ := h
  exact ⟨M,K,L,hm',hk',hl',D,ha.trans hm,hb.trans hk,hd.trans hl,
    u,fun w => (hu w).trans hc,hF⟩

theorem cut_controller (online s : Bool) (hn : 0<n) (E : Finset ℝ)
    (h : CutsIn E) (hs : marks n⊆E) (hf : online=true → Forward E) :
    ∃ f : Cell E → Fin n,
      squareServes online s (floorCost true n) (interleaved s f (prescribed n)) := by
  choose i hi hw using cells_cover hn h hs
  let f (j : Cell E) : Fin n := ⟨i j,hi j⟩
  let u (w : Word) := leftCell E (coord_in w).1
  refine ⟨f,tagged s u,?_,?_⟩
  · intro w
    unfold tagged
    exact (prescribed_gap f ⟨_,word_valid s w⟩ (u w) (coord w)).trans_le
      (hw (u w) _ (rank_hit h w))
  intro ho
  have he : (rankRun h).run=u := funext fun w => rank_exact h (hf ho) w
  exact ⟨addContext s (rankRun h),by rw [context_updates,he]⟩

theorem saturation_upper (online s : Bool) (hn : 0<n) :
    affordable online s (copies s (needed online n)) (copies s (n+1)) (2*(n+1))
      (floorCost true n) := by
  obtain ⟨ha,hb,hc⟩ := barriers_exist online n
  obtain ⟨f,hf⟩ := cut_controller online s hn _ hb ha hc
  refine ⟨Context s × Cell (barriers online n),Context s × Fin (n+1),Fin (n+1) × Bool,
    inferInstance,inferInstance,inferInstance,interleaved s f (prescribed n),?_,?_,?_,hf⟩
  · rw [copied_size,cell_count hb]
    exact le_rfl
  · rw [copied_size,Fintype.card_fin]
  · simp [Fintype.card_prod,mul_comm]

theorem plateau_iff (hn : 0<n) (hk : k≤copies s (n+1)) (hl : 2*(n+1)≤l) :
    affordable online s m k l (floorCost true n) ↔
      copies s (needed online n)≤m ∧ k=copies s (n+1) := by
  constructor
  · rintro ⟨M,K,L,_,_,_,D,hm,hk',_,h⟩
    obtain ⟨hu,hv⟩ := saturation_lower hn h (hk'.trans hk)
    exact ⟨hu.trans hm,le_antisymm hk (hv.symm.le.trans hk')⟩
  rintro ⟨hm,rfl⟩
  exact lift_cost (saturation_upper online s hn) hm le_rfl hl le_rfl

theorem subfloor_impossible (hn : 0<n) (h : affordable online s m k l C)
    (hk : k<copies s (n+2)) : floorCost true n≤C := by
  obtain ⟨M,K,L,_,_,_,D,_,hk',_,hd⟩ := h
  exact spectral_floor hn hd (hk'.trans_lt hk)

end Deployment

section WitnessIndex

abbrev Fan (m B : ℕ) := Fin m × Fin B

variable {m B n : ℕ}

def blade (p : Fan m B) := 4*p.1.val+1

def depthOf (p : Fan m B) := p.2.val+1

def spin (p : Fan m B) := (blade p+1)*2^depthOf p

def orbitPoint (n : ℕ) (p : Fan m B) :=
  stripDigit (seam n (blade p)) (depthOf p)

def residue (n x : ℕ) (k : ℤ) := (n:ℤ)*x-(denomNat n:ℤ)*k

def winding (n : ℕ) (p : Fan m B) := ⌊(2:ℝ)^depthOf p*seam n (blade p)⌋

theorem depth_positive (p : Fan m B) : 0<depthOf p := Nat.succ_pos _

theorem reach_levels (h : 2^B≤n) (p : Fan m B) : 2^depthOf p≤n :=
  (Nat.pow_le_pow_right (by omega : 0<2) (show depthOf p≤B from p.2.isLt)).trans h

theorem blade_inside (h : 4*m<n) (p : Fan m B) : blade p+1<n := by
  unfold blade
  have hp := p.1.isLt
  omega

theorem spin_pos (p : Fan m B) : 0<spin p := by unfold spin;positivity

theorem spin_bound (hm : 4*m<n) (hb : 2^B≤n) (p : Fan m B) : spin p<denomNat n := by
  have he := Nat.mul_lt_mul_of_pos_right (blade_inside hm p) (Nat.two_pow_pos (depthOf p))
  have hu := he.trans_le (Nat.mul_le_mul_left _ (reach_levels hb p))
  unfold spin denomNat
  rw [pow_two]
  exact hu.trans_le (Nat.le_add_right _ _)

theorem depth_order {u v i j : ℕ} (h : (2*u+1)*2^i=(2*v+1)*2^j) : j≤ i := by
  by_contra! he
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1≤j from he)
  rw [hk,add_assoc,pow_add] at h
  have hh : 2*u+1=(2*v+1)*2^(1+k) := by
    apply Nat.mul_left_cancel (Nat.two_pow_pos i)
    linarith only [h]
  rw [pow_add,pow_one] at hh
  have hw : 2*u+1=2*((2*v+1)*2^k) := by linarith only [hh]
  omega

theorem spin_injective (m B : ℕ) : Function.Injective (spin (m:=m) (B:=B)) := by
  intro p q h
  have he : (2*p.1.val+1)*2^depthOf p=(2*q.1.val+1)*2^depthOf q := by
    unfold spin blade at h
    linarith only [h]
  have hd := le_antisymm (depth_order he.symm) (depth_order he)
  rw [hd] at he
  have hv := Nat.mul_right_cancel (Nat.two_pow_pos _) he
  unfold depthOf at hd
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end WitnessIndex

section Residues

variable {m B n t t' : ℕ} {k k' : ℤ}

theorem int_separate {a b : ℤ} (h : a≠b) : (1:ℝ)≤|(a:ℝ)-b| := by
  have hh : (1:ℤ)≤|a-b| := Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr h))
  exact_mod_cast hh

theorem unique_residue (hn : n%2=1) (ht : t<denomNat n) (ht' : t'<denomNat n)
    (h : residue n t k=residue n t' k') : t=t' := by
  have he : (denomNat n:ℤ)=(n:ℤ)^2+1 := by simp [denomNat,hn]
  have hh : (n:ℤ)*((t:ℤ)-t')=(denomNat n:ℤ)*(k-k') := by
    unfold residue at h
    linarith only [h]
  have hd : (denomNat n:ℤ) ∣ (t:ℤ)-t' := by
    refine ⟨(t:ℤ)-t'-(n:ℤ)*(k-k'),?_⟩
    rw [he] at hh ⊢
    linarith only [congrArg (fun b : ℤ => (n:ℤ)*b) hh]
  have he' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem spin_scaled (hn : 0<n) (p : Fan m B) :
    (denomNat n:ℝ)*orbitPoint n p=residue n (spin p) (winding n p) := by
  have hi : (blade p+1)%2=0 := by unfold blade;omega
  have hv := seam_scaled hn (blade p)
  rw [markIndex,hi] at hv
  push_cast at hv
  unfold orbitPoint stripDigit residue spin winding
  push_cast
  linarith only [congrArg (fun b : ℝ => (2:ℝ)^depthOf p*b) hv]

theorem positive_residue (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    (p : Fan m B) : residue n (spin p) (winding n p)≠0 := by
  intro h
  have he : residue n (spin p) (winding n p)=residue n 0 0 := by simpa [residue] using h
  have hg := unique_residue hn (spin_bound hm hb p) (denom_nat_pos (by omega : 0<n)) he
  exact (spin_pos p).ne' hg

theorem orbit_clearance (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    (p : Fan m B) :
    1≤(denomNat n:ℝ)*orbitPoint n p ∧
      (denomNat n:ℝ)*orbitPoint n p+1≤denomNat n := by
  have hp : 0<n := by omega
  have hd : (0:ℝ)<denomNat n := by exact_mod_cast denom_nat_pos hp
  have hh : 0≤orbitPoint n p ∧ orbitPoint n p<1 := digit_bounds _ _
  have hl := mul_nonneg hd.le hh.1
  have hu := mul_lt_of_lt_one_right hd hh.2
  rw [spin_scaled hp] at hl hu ⊢
  have hg : residue n (spin p) (winding n p)≠0 := positive_residue hm hb hn p
  have hw : residue n (spin p) (winding n p)≥0 := by exact_mod_cast hl
  have hf : residue n (spin p) (winding n p)<(denomNat n:ℤ) := by exact_mod_cast hu
  constructor
  · exact_mod_cast (show (1:ℤ)≤residue n (spin p) (winding n p) by omega)
  exact_mod_cast (show residue n (spin p) (winding n p)+1≤(denomNat n:ℤ) by omega)

theorem orbit_spaced (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    {p q : Fan m B} (h : p≠q) :
    1≤(denomNat n:ℝ)*|orbitPoint n p-orbitPoint n q| := by
  have hp : 0<n := by omega
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (denomNat n)),←abs_mul,mul_sub,
    spin_scaled hp,spin_scaled hp]
  exact int_separate fun he => h (spin_injective _ _
    (unique_residue hn (spin_bound hm hb p) (spin_bound hm hb q) he))

end Residues

section Tolerance

def tolerance (n : ℕ) := 1/(12*n*(denomNat n:ℝ))

def robustCost (n : ℕ) := floorCost true n+tolerance n^2/(n*(denomNat n:ℝ))

variable {n m B : ℕ}

theorem tolerance_pos (hn : 0<n) : 0<tolerance n := by
  have hd := denom_nat_pos hn
  unfold tolerance
  positivity

theorem tolerance_cap (hn : 0<n) : tolerance n≤1 := by
  have he : (1:ℝ)≤n := by exact_mod_cast hn
  have hd : (1:ℝ)≤denomNat n := by exact_mod_cast denom_nat_pos hn
  rw [tolerance,div_le_one (by positivity)]
  nlinarith only [he,hd]

theorem positive_slack (hn : 0<n) : floorCost true n<robustCost n := by
  have ht := tolerance_pos hn
  have hd := denom_nat_pos hn
  exact lt_add_of_pos_right _ (by positivity)

theorem robust_near (hn : 0<n) : Near n (robustCost n) (tolerance n) := by
  have he : (1:ℝ)≤n := by exact_mod_cast hn
  have hd : (1:ℝ)≤denomNat n := by exact_mod_cast denom_nat_pos hn
  have ht := tolerance_cap hn
  have hv := tolerance_pos hn
  refine ⟨hn,hv.le,ht,?_,?_,?_⟩
  · have hp : tolerance n^2/(n*(denomNat n:ℝ))≤1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [he,hd,hv,ht]
    unfold robustCost
    linarith only [hp,cap_floor true hn]
  · rw [←quote_floor hn]
    unfold quoteSlot
    linarith only [mul_le_mul_of_nonneg_left (positive_slack hn).le (denom_pos true hn).le]
  rw [←quote_floor hn]
  unfold quoteSlot robustCost
  rw [←denom_nat]
  field_simp
  linarith

theorem reach_precision (hn : 0<n) (hb : 2^B≤n) (p : Fan m B) :
    (denomNat n:ℝ)*(2^depthOf p*(3*tolerance n))≤1/4 := by
  have hh := denom_nat_pos hn
  have he : (2:ℝ)^depthOf p≤n := by exact_mod_cast reach_levels hb p
  unfold tolerance
  field_simp
  linarith only [he]

end Tolerance

section FanBarrier

variable {n m B : ℕ} {M K : Type} [Fintype M] {I : Panel M} {A : Chart M K}
    {s e f : Bool}

theorem fan_pays (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    (h : spans I s) (hs : stable I s) (hp : priced I A (robustCost n))
    (he : enabled s e) (hk : ticketsUsed I A e≤n+1)
    (hf : enabled s f) (p : Fan m B) :
    ∃ y∈ends I f, y≠1 ∧ (denomNat n:ℝ)*|y-orbitPoint n p|≤1/4 := by
  have hn' : 0<n := by omega
  have hc := robust_near hn'
  have hi := blade_inside hm p
  have hu := forced_seam hc (Or.inl hn) h hp he hk hi
  have hv := blocked_orbit hs he hf hu (seam_open hi).1.le (seam_open hi).2 (depth_positive p)
  let δ:=(2:ℝ)^depthOf p*(3*tolerance n)
  let x:=orbitPoint n p
  let D:ℝ:=denomNat n
  have hd : 0<D := by unfold D;exact_mod_cast denom_nat_pos hn'
  have hs' : 1≤D*x ∧ D*x+1≤D := orbit_clearance hm hb hn p
  have ht : D*δ≤1/4 := reach_precision hn' hb p
  have hu' : 0<x-δ := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    linarith only [ht,hs'.1]
  have hx : x-δ≤1 := by
    have hδ : 0≤δ := by
      have hg := tolerance_pos hn'
      unfold δ
      positivity
    exact (sub_le_self _ hδ).trans (digit_bounds _ _).2.le
  obtain ⟨y,hy,hw⟩ := pays_cut h hf hv hu' hx
  have hz : D*|y-x|≤1/4 := (mul_le_mul_of_nonneg_left hw hd.le).trans ht
  refine ⟨y,hy,?_,hz⟩
  intro h'
  subst y
  linarith only [hz,hs'.2,mul_le_mul_of_nonneg_left (le_abs_self (1-x)) hd.le]

theorem distinct_fan (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    {p q : Fan m B} {y : ℝ}
    (hp : (denomNat n:ℝ)*|y-orbitPoint n p|≤1/4)
    (hq : (denomNat n:ℝ)*|y-orbitPoint n q|≤1/4) : p=q := by
  by_contra he
  have hd := orbit_spaced hm hb hn he
  have hu := abs_sub_le (orbitPoint n p) y (orbitPoint n q)
  rw [abs_sub_comm _ y] at hu
  linarith only [hd,hp,hq,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (denomNat n))]

theorem fan_card (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    (h : spans I s) (hs : stable I s) (hp : priced I A (robustCost n))
    (he : enabled s e) (hk : ticketsUsed I A e≤n+1) (hf : enabled s f) :
    m*B+1≤(rows I f).card := by
  choose y hy hu ht using fan_pays hm hb hn h hs hp he hk hf
  let g : Fan m B → ↥((ends I f).erase 1) := fun p =>
    ⟨y p,Finset.mem_erase.mpr ⟨hu p,hy p⟩⟩
  have hi : Function.Injective g := by
    intro p q h'
    have he' : y p=y q := congrArg Subtype.val h'
    have hh := ht p
    rw [he'] at hh
    exact distinct_fan hm hb hn hh (ht q)
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Finset.card_erase_of_mem (last_cut h hp hf)] at hh
  simp only [Fan,Fintype.card_prod,Fintype.card_fin] at hh
  have hc := ends_cap I f
  have h₀ := Finset.card_pos.mpr (show (ends I f).Nonempty from ⟨1,last_cut h hp hf⟩)
  omega

end FanBarrier

section RobustLower

variable {n m B a k l : ℕ} {s : Bool} {C : ℝ}

theorem robust_lt (hn : 0<n) : robustCost n<2 := by
  have he : (1:ℝ)≤n := by exact_mod_cast hn
  have hd : (1:ℝ)≤denomNat n := by exact_mod_cast denom_nat_pos hn
  have ht : tolerance n<1 := by
    rw [tolerance,div_lt_one (by positivity)]
    nlinarith only [he,hd]
  have hh : tolerance n^2/(n*(denomNat n:ℝ))<1 := by
    rw [div_lt_one (by positivity)]
    nlinarith only [ht,he,hd,tolerance_pos hn]
  unfold robustCost
  linarith only [hh,cap_floor true hn]

theorem polynomial_lower (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1)
    (h : affordable true s a k l C) (hk : k<copies s (n+2)) (hc : C≤robustCost n) :
    copies s (m*B+1)≤a := by
  have hp : 0<n := by omega
  obtain ⟨M,K,L,_,_,_,D,ha,hk',_,hD⟩ := lift_cost h le_rfl le_rfl le_rfl hc
  obtain ⟨I,hs,ho,hv⟩ := plan_envelope (chart_needed hD (robust_lt hp))
  obtain ⟨e,he,ht⟩ := bottleneck_side hv (hk'.trans_lt hk)
  have h₀ := fan_card hm hb hn hs (ho rfl) hv he ht (f:=true) (Or.inr rfl)
  cases s
  · exact h₀.trans ((Finset.card_le_univ _).trans ha)
  have h₁ := fan_card hm hb hn hs (ho rfl) hv he ht (f:=false) (Or.inl rfl)
  have hj := (rows_exclusive hv).trans ha
  simp only [copies,ite_true]
  omega

theorem polynomial_exact (hm : 4*m<n) (hb : 2^B≤n) (hn : n%2=1) :
    m*B+1≤needed true n := by
  have hp : 0<n := by omega
  exact polynomial_lower hm hb hn (saturation_upper true false hp)
    (by simp [copies]) (positive_slack hp).le

theorem relative_slack (hn : 0<n) :
    robustCost n=floorCost true n*(1+1/(288*n^3*(denomNat n:ℝ)^2)) := by
  have hh := denom_nat_pos hn
  unfold robustCost floorCost tolerance
  rw [←denom_nat]
  field_simp
  ring

end RobustLower

section LooseRank

def equalNodes (n : ℕ) (j : Fin (n+1)) := 2*(j.val:ℝ)/n-1

def evenFee (n : ℕ) := 2/(n:ℝ)^2

variable {n : ℕ}

theorem equal_pair (j : Fin n) (x : ℝ) :
    lens (equalNodes n (linkIndex j false)) (equalNodes n (linkIndex j true)) (ripple x)=
      4*((binAim j).val-x)^2+1/(n:ℝ)^2 := by
  cases he : color j.val <;>
    simp only [equalNodes,linkIndex,indexAt,double,he,ite_true,Bool.false_eq_true,
      Bool.true_eq_false,ite_false,ripple,binAim,lens,Nat.cast_succ] <;> ring

theorem equal_bound (hn : 0<n) (w : Word) :
    lens (equalNodes n (linkIndex ((binRun hn).run w) false))
      (equalNodes n (linkIndex ((binRun hn).run w) true)) (ripple (coord w))≤evenFee n := by
  rw [equal_pair,evenFee]
  have hh := bin_accuracy (bin_realized hn w)
  have hf : 4*quant n=1/(n:ℝ)^2 := by unfold quant;ring
  rw [show (2:ℝ)/(n:ℝ)^2=2*(1/(n:ℝ)^2) by ring]
  linarith only [hh,hf]

theorem equal_controller (hn : 0<n) (s online : Bool) :
    affordable online s (copies s n) (copies s (n+1)) (2*(n+1)) (evenFee n) := by
  refine ⟨Context s × Fin n,Context s × Fin (n+1),Fin (n+1) × Bool,
    inferInstance,inferInstance,inferInstance,interleaved s id (equalNodes n),?_,?_,?_,?_⟩
  · rw [copied_size,Fintype.card_fin]
  · rw [copied_size,Fintype.card_fin]
  · simp [Fintype.card_prod,mul_comm]
  refine ⟨tagged s (binRun hn).run,?_,fun _ => ⟨_,context_updates _ _⟩⟩
  intro w
  exact (interleaved_gap id _ ⟨_,word_valid s w⟩ ((binRun hn).run w) _).trans_le
    (equal_bound hn w)

theorem even_exact (he : n%2=0) : evenFee n=floorCost true n := by
  simp [evenFee,floorCost,denom,he]

theorem even_relax (hn : 0<n) (he : n%2=1) :
    evenFee n=floorCost true n*(1+1/(n:ℝ)^2) := by
  unfold evenFee floorCost denom
  simp only [he,ite_true,Nat.cast_one]
  field_simp

theorem off_to_on (hn : 0<n) : n≤needed true n := by
  have he := Finset.card_le_card (echoes_include n)
  rw [marks_size] at he
  change _≤(echoes n).card+1
  omega

theorem even_memory (hn : 0<n) (he : n%2=0) : needed true n=n := by
  have hv := equal_controller hn false true
  rw [even_exact he] at hv
  obtain ⟨hu,_⟩ := (plateau_iff hn le_rfl le_rfl).mp hv
  exact le_antisymm hu (off_to_on hn)

end LooseRank

end Feedback

#print axioms Feedback.left_live
#print axioms Feedback.cell_count
#print axioms Feedback.cell_bounded
#print axioms Feedback.cell_lower
#print axioms Feedback.cell_greatest
#print axioms Feedback.right_live
#print axioms Feedback.boundary_mem
#print axioms Feedback.boundary_in
#print axioms Feedback.boundary_gap
#print axioms Feedback.boundary_covers
#print axioms Feedback.coord_lt
#print axioms Feedback.step_nonnegative
#print axioms Feedback.cell_monotone
#print axioms Feedback.rank_shift
#print axioms Feedback.rank_exact
#print axioms Feedback.tile_cover_gap
#print axioms Feedback.gap_less
#print axioms Feedback.cells_cover
#print axioms Feedback.rank_hit
#print axioms Feedback.context_updates
#print axioms Feedback.link_color
#print axioms Feedback.interleaved_row
#print axioms Feedback.interleaved_gap
#print axioms Feedback.prescribed_gap
#print axioms Feedback.copied_size
#print axioms Feedback.lift_cost
#print axioms Feedback.cut_controller
#print axioms Feedback.saturation_upper
#print axioms Feedback.plateau_iff
#print axioms Feedback.subfloor_impossible
#print axioms Feedback.depth_positive
#print axioms Feedback.reach_levels
#print axioms Feedback.blade_inside
#print axioms Feedback.spin_pos
#print axioms Feedback.spin_bound
#print axioms Feedback.depth_order
#print axioms Feedback.spin_injective
#print axioms Feedback.int_separate
#print axioms Feedback.unique_residue
#print axioms Feedback.spin_scaled
#print axioms Feedback.positive_residue
#print axioms Feedback.orbit_clearance
#print axioms Feedback.orbit_spaced
#print axioms Feedback.tolerance_pos
#print axioms Feedback.tolerance_cap
#print axioms Feedback.positive_slack
#print axioms Feedback.robust_near
#print axioms Feedback.reach_precision
#print axioms Feedback.fan_pays
#print axioms Feedback.distinct_fan
#print axioms Feedback.fan_card
#print axioms Feedback.robust_lt
#print axioms Feedback.polynomial_lower
#print axioms Feedback.polynomial_exact
#print axioms Feedback.relative_slack
#print axioms Feedback.equal_pair
#print axioms Feedback.equal_bound
#print axioms Feedback.equal_controller
#print axioms Feedback.even_exact
#print axioms Feedback.even_relax
#print axioms Feedback.off_to_on
#print axioms Feedback.even_memory
