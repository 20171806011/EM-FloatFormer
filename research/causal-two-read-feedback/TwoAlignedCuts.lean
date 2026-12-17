import TwoMiddleContacts
import TwoCycles
import TwoWindows

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section MarkTouch

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

def marksHit (f : ℝ → ℝ) (n : ℕ) (G : Finset ℝ) (δ : ℝ) :=
  ∀ y∈marks n,∃ x,Listed G x ∧ |f x-y|≤δ

theorem hit_zero (hf : dial f) :
    marksHit f n G 0 ↔ ∀ j,j+1<n → ∃ x∈G,f x=seam n j := by
  constructor
  · intro h j hj
    obtain ⟨x,hx,he⟩ := h _ (marked.mpr ⟨j,hj,rfl⟩)
    have ht := sub_eq_zero.mp (abs_nonpos_iff.mp he)
    refine ⟨x,?_,ht⟩
    rcases hx with rfl|rfl|hx
    · exact (seam_open hj).1.ne (hf.2.2.1.symm.trans ht) |>.elim
    · exact (seam_open hj).2.ne (ht.symm.trans hf.2.2.2) |>.elim
    exact hx
  intro h y hy
  obtain ⟨j,hj,rfl⟩ := marked.mp hy
  obtain ⟨x,hx,he⟩ := h _ hj
  exact ⟨x,Or.inr (Or.inr hx),by rw [he,sub_self,abs_zero]⟩

theorem hit_gap (hf : dial f) (hg : CutsIn G) (ht : marksHit f n G δ) (j : Cell G) :
    gapFree (marks n) (f j.val+δ) (f (boundary hg j)-δ) := by
  intro y hy hl hu
  obtain ⟨x,hx,he⟩ := ht y hy
  have hx' := listed_unit hg hx
  have hj := listed_unit hg (listed_left j)
  have hL : j.val<x := by
    by_contra! hz
    linarith only [hf.1.monotoneOn hx' hj hz,hl,abs_le.mp he]
  have hU : x<boundary hg j := by
    by_contra! hz
    linarith only [hf.1.monotoneOn (boundary_in hg j) hx' hz,hu,abs_le.mp he]
  exact boundary_gap hg j _ ((hx.resolve_left (hj.1.trans_lt hL).ne').resolve_left
    (hU.trans_le (boundary_in hg j).2).ne) hL hU

theorem marks_interval (hd : 0≤δ) (hn : 0<n) (hl : unitPt l) (hu : unitPt u)
    (ht : gapFree (marks n) (l+δ) (u-δ)) :
    ∃ i : Fin n,∀ x∈Set.Icc l u,∃ y,|x-y|≤δ ∧
      ripple y∈Set.Icc (bottom true n i.val) (top true n i.val) := by
  rcases lt_or_ge (l+δ) (u-δ) with he|he
  · obtain ⟨i,hi,hw⟩ := tile_cover_gap hn
      (show unitPt (l+δ) from ⟨by linarith only [hl.1,hd],by linarith only [he,hu.2,hd]⟩)
      (show unitPt (u-δ) from ⟨by linarith only [hl.1,hd,he],by linarith only [hu.2,hd]⟩)
      he ht
    refine ⟨⟨i,hi⟩,fun x hx => ?_⟩
    rcases le_total x (l+δ) with h|h
    · exact ⟨_,abs_le.mpr ⟨by linarith only [hx.1],by linarith only [h,hd]⟩,hw _ ⟨le_rfl,he.le⟩⟩
    rcases le_total (u-δ) x with h'|h'
    · exact ⟨_,abs_le.mpr ⟨by linarith only [h',hd],by linarith only [hx.2]⟩,hw _ ⟨he.le,le_rfl⟩⟩
    exact ⟨x,by rw [sub_self,abs_zero];exact hd,hw _ ⟨h,h'⟩⟩
  obtain ⟨i,hi,hw⟩ := tile_choice true hn (ripple_range (center_in hl hu))
  refine ⟨⟨i,hi⟩,fun x hx => ⟨center l u,?_,hw⟩⟩
  unfold center
  exact abs_le.mpr ⟨by linarith only [hx.1,he],by linarith only [hx.2,he]⟩

end MarkTouch

section ResidualReach

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

theorem touch_residual (hn : 0<n) (hi : i<n) (hd : |x-y|≤δ)
    (ht : ripple y∈Set.Icc (bottom true n i) (top true n i)) :
    residual true n i (ripple x)≤(2/railCap n+2*δ)^2 := by
  let m := midpointAt true n i
  let s := halfShift true n i
  let u := 2/railCap n
  have hp := rail_pos hn
  have hu : 0≤u := by unfold u;positivity
  have hv : floorCost true n=u^2 := by
    unfold u
    rw [div_pow,eq_div_iff (pow_ne_zero _ hp.ne'),rail_reach,mul_pow]
    linarith only [floor_reach hn]
  have he : (ripple y-m)^2+s^2≤u^2 := (residual_pay _ hi ht).trans_eq hv
  have hb : |ripple y-m|≤u :=
    le_of_sq_le_sq (by rw [sq_abs];linarith only [he,sq_nonneg s]) hu
  have hh : |ripple x-m|≤ |ripple y-m|+2*δ := by
    unfold ripple
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hd,le_abs_self (2*y-1-m),neg_le_abs (2*y-1-m)]
  have hz := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hz
  change (ripple x-m)^2+s^2≤(u+2*δ)^2
  linarith only [hz,he,sq_abs (ripple y-m),mul_le_mul_of_nonneg_right hb
    ((abs_nonneg _).trans hd)]

def linkChart (z : M → Fin n) : Chart M (Fin (n+1)) :=
  ⟨fun m => linkIndex (z m),fun j => (true,color j.val),prescribed n,fun _ => pin_safe _⟩

theorem link_fee (z : M → Fin n) (j : M) (x : ℝ) :
    (linkChart z).fee j x=residual true n (z j).val (ripple x) :=
  residual_at double (z j).isLt _

theorem mark_layout (hf : dial f) (hg : CutsIn G) (ht : marksHit f n G δ)
    (hd : 0≤δ) (hn : 0<n) :
    ∃ z : Cell G → Fin n,∀ j,∀ x∈Set.Icc (f j.val) (f (boundary hg j)),
      (linkChart z).fee j x≤(2/railCap n+2*δ)^2 := by
  have hh (j : Cell G) := marks_interval hd hn
    (dial_unit hf (listed_unit hg (listed_left j))) (dial_unit hf (boundary_in hg j))
    (hit_gap hf hg ht j)
  choose z hz using hh
  refine ⟨z,fun j x hx => ?_⟩
  obtain ⟨y,hy,hu⟩ := hz j x hx
  rw [link_fee]
  exact touch_residual hn (z j).isLt hy hu

end ResidualReach

section DeployMarks

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

theorem mark_rails (hw : linearAxis W f) (hg : CutsIn G) (ht : marksHit (unitLine f) n G δ)
    (hd : 0≤δ) (hn : 0<n) :
    ∃ C : ColumnRows (Cell G) (Fin (n+1)),railServes C (railGrid hw.1 hg)
      (spanSize f/railCap n+spanSize f*δ) := by
  obtain ⟨z,hz⟩ := mark_layout (unitLine_dial hw) hg ht hd hn
  refine ⟨columnBoard (linkChart z) (f 0) (spanSize f),
    fun j => ⟨fun r => link_color (z j) r,fun x hx => ?_⟩⟩
  have hu := span_size hw
  have ht' : x=f 0+spanSize f*normValue f x := by
    rw [normValue,mul_div_cancel₀ _ hu.ne'];ring
  have hv : normValue f x∈Set.Icc (unitLine f j.val) (unitLine f (boundary hg j)) :=
    ⟨div_le_div_of_nonneg_right (sub_le_sub_right hx.1 _) hu.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) hu.le⟩
  rw [ht',column_rescale]
  refine (mul_le_mul_of_nonneg_left (hz j _ hv) (by positivity : 0≤spanSize f^2/2)).trans_eq ?_
  ring

variable [Fintype M] [Fintype K] [Fintype L]

theorem deploy_marks (hw : linearAxis W f) (b : I → Bool) (hg : CutsIn G)
    (ht : marksHit (unitLine f) n G δ) (hd : 0≤δ) (hn : 0<n)
    (hr : routeDomain online G (Fintype.card M))
    (hk : n+1≤Fintype.card K) (hl : 2*(n+1)≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (9*(spanSize f/railCap n+spanSize f*δ)^2) := by
  obtain ⟨C,hC⟩ := mark_rails hw hg ht hd hn
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hk)
  have hm : Nonempty M := Fintype.card_pos_iff.mp (by have := hr.1;omega)
  have hL : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  exact fog_extend (Function.Embedding.refl M) j (Function.Embedding.refl L)
    (ranks_supply hw b hr hC (by rw [Fintype.card_fin];exact hl))

def markDomain (f : ℝ → ℝ) (n m : ℕ) :=
  ∃ G∈(wallGrid m).powerset,CutsIn G ∧ routeDomain true G m ∧ marksHit (unitLine f) n G 0

theorem thin_online [Nonempty M] (hw : linearAxis W f) (hb : Function.Surjective b)
    (hn : 0<n) (hk : Fintype.card K=n+1) (hm : n≤Fintype.card M)
    (hl : 2*(n+1)≤Fintype.card L) :
    fogFits true (W ∘ axisAt b) M K L (9*(spanSize f/railCap n)^2) ↔
      markDomain f n (Fintype.card M) := by
  constructor
  · intro h
    obtain ⟨v,t,hv⟩ := hw.2.2
    have he : railTarget f (Fintype.card M) (Fintype.card K)=9*(spanSize f/railCap n)^2 := by
      rw [railTarget,joint_thin (by omega) (by omega),hk,Nat.add_sub_cancel]
    rw [←he] at h
    obtain ⟨G,hg,hd,B,hB⟩ := thin_rails hw hv hb hn hk hm h
    exact ⟨_,Finset.mem_powerset.mpr (wall_grid hg hd),hg,hd,
      (hit_zero (unitLine_dial hw)).mpr (thin_seams hw hn hk hB)⟩
  rintro ⟨G,_,hg,hd,ht⟩
  simpa only [mul_zero,add_zero] using deploy_marks hw b hg ht le_rfl hn hd hk.ge hl

end DeployMarks

section ShadowMarks

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

open Classical in
def pullMark (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if h : ∃ x,unitPt x ∧ f x=y then Classical.choose h else 0

def premarks (f : ℝ → ℝ) (n : ℕ) := (marks n).image (pullMark f)

theorem pullMark_in (hf : dial f) (hy : unitPt y) :
    unitPt (pullMark f y) ∧ f (pullMark f y)=y := by
  have h := dial_covers hf hy
  rw [pullMark,dite_eq_left h]
  exact Classical.choose_spec h

theorem premark_in (hf : dial f) (n : ℕ) : CutsIn (premarks f n) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hv := marks_inside _ _ hy
  obtain ⟨h,h'⟩ := pullMark_in hf ⟨hv.1.le,hv.2.le⟩
  refine ⟨h.1.lt_of_ne ?_,h.2.lt_of_ne ?_⟩
  · intro he
    rw [←he,hf.2.2.1] at h'
    exact hv.1.ne h'
  intro he
  rw [he,hf.2.2.2] at h'
  exact hv.2.ne h'.symm

theorem hit_premarks (hf : dial f) (hg : CutsIn G) :
    marksHit f n G 0 ↔ premarks f n⊆G := by
  rw [hit_zero hf]
  constructor
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := marked.mp hy
    obtain ⟨w,hw,he⟩ := h j hj
    obtain ⟨h',ht⟩ := pullMark_in hf ⟨(seam_open hj).1.le,(seam_open hj).2.le⟩
    rw [hf.1.injOn h' (show unitPt w from ⟨(hg _ hw).1.le,(hg _ hw).2.le⟩)
      (ht.trans he.symm)]
    exact hw
  intro h j hj
  exact ⟨_,h (Finset.mem_image.mpr ⟨_,marked.mpr ⟨j,hj,rfl⟩,rfl⟩),
    (pullMark_in hf ⟨(seam_open hj).1.le,(seam_open hj).2.le⟩).2⟩

theorem premark_size (hf : dial f) (n : ℕ) : (premarks f n).card=n-1 := by
  rw [premarks,Finset.card_image_of_injOn,marks_size]
  intro x hx y hy he
  have h := marks_inside _ _ hx
  have h' := marks_inside _ _ hy
  exact (pullMark_in hf ⟨h.1.le,h.2.le⟩).2.symm.trans
    ((congrArg f he).trans (pullMark_in hf ⟨h'.1.le,h'.2.le⟩).2)

end ShadowMarks

section ShadowClosure

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

def partialOrbit (G : Finset ℝ) (m : ℕ) :=
  (G.biUnion fun x => (Finset.range (m+1)).image (stripDigit x)).erase 0

theorem partial_in (m : ℕ) (G : Finset ℝ) : CutsIn (partialOrbit G m) := by
  intro x hx
  obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hx
  obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hh
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨(digit_bounds _ _).1.lt_of_ne hne.symm,(digit_bounds _ _).2⟩

theorem partial_step (hx : x∈G) (hi : i≤m) :
    stripDigit x i∈(insert 0 (partialOrbit G m) : Finset ℝ) := by
  rcases eq_or_ne (stripDigit x i) 0 with he|he
  · exact Finset.mem_insert.mpr (Or.inl he)
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,Finset.mem_biUnion.mpr
    ⟨x,hx,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩⟩⟩)

theorem partial_contains (hg : CutsIn G) (m : ℕ) : G⊆partialOrbit G m := by
  intro x hx
  have he := partial_step hx (Nat.zero_le m)
  rw [digit_zero (hg _ hx).1.le (hg _ hx).2] at he
  exact (Finset.mem_insert.mp he).resolve_left (hg _ hx).1.ne'

theorem partial_bound {F : Finset ℝ} (hf : CutsIn F) (hp : Forward F)
    (hg : G⊆F) : partialOrbit G m⊆F := by
  intro x hx
  obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hx
  obtain ⟨y,hy,he⟩ := Finset.mem_biUnion.mp hh
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (Finset.mem_insert.mp (wall_orbit hf hp (hg hy) i)).resolve_left hne

theorem partial_closed (h : (partialOrbit G m).card+1≤m) : Forward (partialOrbit G m) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hx).2
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  rw [strip_twice]
  apply Finset.mem_insert.mp
  have ht := Finset.mem_range.mp hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hl|heq
  · exact partial_step hy hl
  subst i
  let u (j : Fin (m+1)) : Cell (partialOrbit G m) :=
    ⟨_,partial_step hy (Nat.le_of_lt_succ j.isLt)⟩
  obtain ⟨j,k,hne,hh⟩ := Fintype.exists_ne_map_eq_of_card_lt u
    (by rw [cell_count (partial_in _ _),Fintype.card_fin];omega)
  have foldGap (a b : Fin (m+1)) (hs : a<b) (hf : u a=u b) :
      stripDigit y (m+1)∈(insert 0 (partialOrbit G m) : Finset ℝ) := by
    have hv : a.val<b.val := hs
    have hw : stripDigit y a.val=stripDigit y b.val := congrArg Subtype.val hf
    rw [show m+1=b.val+(m+1-b.val) by omega,←digit_combine,←hw,digit_combine]
    exact partial_step hy (by omega)
  rcases lt_or_gt_of_ne hne with hu|hu
  · exact foldGap j k hu hh
  exact foldGap k j hu hh.symm

end ShadowClosure

section MarkBill

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {f p : ℝ → ℝ} {E D : ℝ} {online : Bool}
  {b : I → Bool} {G : Finset ℝ} {m : ℕ}
variable {R V x y : ℝ}

variable {a c q : ℝ} {v : Plane J} {t : Facing J} {s : Socket J} {B : BallTables J (Cell G) K L}
variable {hg : CutsIn G} {hs : StrictMonoOn f (Set.Icc 0 1)} {k : ℕ}
variable {n : ℕ}
variable {δ l u : ℝ} {i : ℕ}

def orbitBill (f : ℝ → ℝ) (n m : ℕ) :=
  (partialOrbit (premarks (unitLine f) n) m).card+1

theorem shadow_exact (hw : linearAxis W f) : markDomain f n m ↔ orbitBill f n m≤m := by
  have hf := unitLine_dial hw
  constructor
  · rintro ⟨G,_,hg,hd,ht⟩
    exact le_trans (Nat.add_le_add_right (Finset.card_le_card
      (partial_bound hg (hd.2 rfl) ((hit_premarks hf hg).mp ht))) 1) hd.1
  intro h
  have hg := partial_in m (premarks (unitLine f) n)
  have hd : routeDomain true (partialOrbit (premarks (unitLine f) n) m) m :=
    ⟨h,fun _ => partial_closed h⟩
  exact ⟨_,Finset.mem_powerset.mpr (wall_grid hg hd),hg,hd,
    (hit_premarks hf hg).mpr (partial_contains (premark_in hf _) _)⟩

theorem shadow_rational (hw : linearAxis W f) (n : ℕ) :
    (∃ m,orbitBill f n m≤m) ↔ rationalGrid (premarks (unitLine f) n) := by
  have hf := unitLine_dial hw
  constructor
  · rintro ⟨m,hm⟩ x hx
    obtain ⟨G,_,hg,hd,ht⟩ := (shadow_exact hw).mpr hm
    exact finite_digits_rational (wall_orbit hg (hd.2 rfl) ((hit_premarks hf hg).mp ht hx))
  intro h
  obtain ⟨G,hg,hd,ht⟩ := rational_guards h (premark_in hf _)
  have hr : routeDomain true G (G.card+1) := ⟨le_rfl,fun _ => hd⟩
  exact ⟨_,(shadow_exact hw).mp ⟨_,Finset.mem_powerset.mpr (wall_grid hg hr),hg,hr,
    (hit_premarks hf hg).mpr ht⟩⟩

theorem shadow_count (hw : linearAxis W f) : n≤orbitBill f n m := by
  have he := Finset.card_le_card (partial_contains (premark_in (unitLine_dial hw) n) m)
  rw [premark_size (unitLine_dial hw)] at he
  unfold orbitBill
  omega

end MarkBill

section StageBalance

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

theorem thin_target (f : ℝ → ℝ) (hn : 0<n) (hk : k=n+1) (hm : n≤m) :
    railTarget f m k=9*(spanSize f/railCap n)^2 := by
  rw [railTarget,joint_thin (by omega) (by omega),hk,Nat.add_sub_cancel]

theorem thin_first (hw : linearAxis W f) (hb : Function.Surjective b)
    (hn : 0<n) (hk : Fintype.card K=n+1)
    (h : fogFits online (W ∘ axisAt b) M K L (9*(spanSize f/railCap n)^2)) :
    n≤Fintype.card M := by
  by_contra! hm
  have ht := all_rail_lower hw hb (by omega) h
  rw [←thin_target f hn hk (le_refl n),railTarget,railTarget] at ht
  have hp := Fintype.card_pos (α:=M)
  have hv : jointCap n (Fintype.card K)≤jointCap (Fintype.card M) (Fintype.card K) := by
    by_contra! hh
    have h₁ := joint_pos hp (show 2≤Fintype.card K by omega)
    have h₂ := h₁.trans hh
    have hu := pow_lt_pow_left₀ (div_lt_div_of_pos_left (span_size hw) h₁ hh)
      (div_nonneg (span_size hw).le h₂.le) (by decide : 2≠0)
    linarith only [hu,ht]
  exact hm.ne (joint_exact_counts hk.ge (by omega) hp (by omega) hm.le le_rfl hv).1

def firstBill (online : Bool) (f : ℝ → ℝ) (n m : ℕ) :=
  if online then orbitBill f n m else n

theorem stage_balance (hw : linearAxis W f) (hb : Function.Surjective b)
    (hn : 0<n) (hk : Fintype.card K=n+1) (hl : 2*Fintype.card K≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (9*(spanSize f/railCap n)^2) ↔
      firstBill online f n (Fintype.card M)≤Fintype.card M := by
  cases online
  · refine ⟨thin_first hw hb hn hk,fun hm => ?_⟩
    rw [←thin_target f hn hk (show n≤Fintype.card M from hm)]
    exact rail_terminal hw b (by omega) hl
  constructor
  · intro h
    have hm := thin_first hw hb hn hk h
    exact (shadow_exact hw).mp ((thin_online hw hb hn hk hm (by omega) |>.mp h))
  intro h
  have hm := (shadow_count (n:=n) (m:=Fintype.card M) hw).trans h
  exact (thin_online hw hb hn hk hm (by omega)).mpr ((shadow_exact hw).mpr h)

theorem balanced_labels (hw : linearAxis W f) (hv : ∀ x,fogMean (W x)=v+f x.val • t.v)
    (hb : Function.Surjective b) (hp : separateRadius f v t)
    (hn : 0<n) (hk : Fintype.card K=n+1) :
    fogFits online (W ∘ axisAt b) M K L (9*(spanSize f/railCap n)^2) ↔
      firstBill online f n (Fintype.card M)≤Fintype.card M ∧ 2*Fintype.card K≤Fintype.card L := by
  constructor
  · intro h
    have hm := thin_first hw hb hn hk h
    have h' := h
    rw [←thin_target f hn hk hm] at h'
    have hl := middle_labels hw hv hb hp (by omega) (by omega) h'
    exact ⟨(stage_balance hw hb hn hk hl).mp h,hl⟩
  rintro ⟨hu,hl⟩
  exact (stage_balance hw hb hn hk hl).mpr hu

end StageBalance

end Feedback

#print axioms Feedback.hit_zero
#print axioms Feedback.hit_gap
#print axioms Feedback.marks_interval
#print axioms Feedback.touch_residual
#print axioms Feedback.link_fee
#print axioms Feedback.mark_layout
#print axioms Feedback.mark_rails
#print axioms Feedback.deploy_marks
#print axioms Feedback.thin_online
#print axioms Feedback.pullMark_in
#print axioms Feedback.premark_in
#print axioms Feedback.hit_premarks
#print axioms Feedback.premark_size
#print axioms Feedback.partial_in
#print axioms Feedback.partial_step
#print axioms Feedback.partial_contains
#print axioms Feedback.partial_bound
#print axioms Feedback.partial_closed
#print axioms Feedback.shadow_exact
#print axioms Feedback.shadow_rational
#print axioms Feedback.shadow_count
#print axioms Feedback.thin_target
#print axioms Feedback.thin_first
#print axioms Feedback.stage_balance
#print axioms Feedback.balanced_labels
