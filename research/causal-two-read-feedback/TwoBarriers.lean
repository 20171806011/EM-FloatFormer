import TwoRigidity

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Barrier

variable {M K : Type} {I : Panel M} {A : Chart M K}
    {s e f : Bool} {x y C δ : ℝ} {m : M}

def blocked (I : Panel M) (e : Bool) (x δ : ℝ) :=
  ∀ m u v,holds I m e u → holds I m e v → u<x-δ → x+δ<v → False

def ends [Fintype M] (I : Panel M) (e : Bool) := (rows I e).image (fun m => I.hi m e)

theorem ends_cap [Fintype M] (I : Panel M) (e : Bool) :
    (ends I e).card≤(rows I e).card := Finset.card_image_le

theorem end_present [Fintype M] (hm : I.active m e) : I.hi m e∈ends I e :=
  Finset.mem_image.mpr ⟨m,in_row.mpr hm,rfl⟩

theorem last_cut [Fintype M] (h : spans I s) (hp : priced I A C) (he : enabled s e) :
    1∈ends I e := by
  obtain ⟨m,hm⟩ := h _ he 1 atOne
  exact (show I.hi m e=1 from le_antisymm (hp _ _ hm.1).2.1.2 hm.2.2) ▸ end_present hm.1

theorem left_room [Finite M] (h : spans I s) (he : enabled s e)
    (hx : 0<x) (hu : x≤1) :
    ∃ n,I.active n e ∧ I.lo n e<x ∧ x≤I.hi n e := by
  let S := ⋃ n : {m : M // I.lo m e<x}, {y | holds I n.val e y}
  have hc : IsClosed S :=
    isClosed_iUnion_of_finite fun n => closed_holds I n.val e
  have hx' : x∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    let t:=min x (r/2)
    have ht : 0<t := lt_min hx (by positivity)
    have ht' : t≤x := min_le_left _ _
    obtain ⟨m,hm⟩ := h e he (x-t) ⟨sub_nonneg.mpr ht',by linarith only [hu,ht]⟩
    have hm' : I.lo m e<x := hm.2.1.trans_lt (by linarith only [ht])
    refine ⟨x-t,Set.mem_iUnion.mpr ⟨⟨m,hm'⟩,hm⟩,?_⟩
    rw [Real.dist_eq,sub_sub_cancel,abs_of_pos ht]
    exact (min_le_right _ _).trans_lt (by linarith only [hr])
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hc.closure_subset hx')
  change holds I n.val e x at hn
  exact ⟨n.val,hn.1,n.property,hn.2.2⟩

theorem pays_cut [Fintype M] (h : spans I s) (he : enabled s e)
    (hb : blocked I e x δ) (hx : 0<x-δ) (hu : x-δ≤1) :
    ∃ y∈ends I e,|y-x|≤δ := by
  obtain ⟨m,hm,hl,hh⟩ := left_room h he hx hu
  have hw := hl.le.trans hh
  refine ⟨_,end_present hm,abs_le.mpr ⟨by linarith only [hh],?_⟩⟩
  by_contra! hf
  exact hb m (I.lo m e) (I.hi m e) ⟨hm,le_rfl,hw⟩ ⟨hm,hw,le_rfl⟩ hl (by linarith only [hf])

theorem pays_exact [Fintype M] (h : spans I s) (he : enabled s e)
    (hb : blocked I e x 0) (hx : 0<x) (hu : x≤1) : x∈ends I e := by
  obtain ⟨u,hh,he'⟩ := pays_cut h he hb (by simpa using hx) (by simpa using hu)
  have he'' := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he' (abs_nonneg _)))
  exact he'' ▸ hh

end Barrier

section BarrierSteps

variable {M : Type} {I : Panel M} {s e f : Bool} {x δ : ℝ}

theorem step_preimage (hx : 0≤x) (hu : x<1) :
    ∃ i,step (twice x) i=x ∧ 0≤twice x ∧ twice x<1 := by
  by_cases hh : x<1/2
  · refine ⟨false,?_⟩
    simp only [step,twice,hh,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨by ring,by linarith only [hx],by linarith only [hh]⟩
  refine ⟨true,?_⟩
  simp only [step,twice,hh,ite_false,ite_true]
  exact ⟨by ring,by linarith only [hh],by linarith only [hu]⟩

theorem blocked_step (hs : stable I s) (he : enabled s e)
    (hb : blocked I e x δ) (hx : 0≤x) (hu : x<1) (f : Bool) :
    blocked I f (twice x) (2*δ) := by
  obtain ⟨i,hi,_⟩ := step_preimage hx hu
  intro m u v h₀ h₁ hl hr
  obtain ⟨n,hn⟩ := hs m (i,e)
  have h₀' := forward_holds hn h₀
  have h₁' := forward_holds hn h₁
  simp only [valid_method he] at h₀' h₁'
  apply hb _ _ _ h₀' h₁' <;> unfold step at hi ⊢ <;> linarith only [hl,hr,hi]

theorem blocked_orbit (hs : stable I s) (he : enabled s e) (hf : enabled s f)
    (hb : blocked I e x δ) (hx : 0≤x) (hu : x<1) {j : ℕ} (hj : 0<j) :
    blocked I f (stripDigit x j) (2^j*δ) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j=0
    · subst j
      rw [←strip_twice,digit_zero hx hu,pow_one]
      exact blocked_step hs he hb hx hu f
    rw [←strip_twice,pow_succ,show (2:ℝ)^j*2*δ=2*(2^j*δ) by ring]
    exact blocked_step hs hf (ih (by omega)) (digit_bounds _ _).1 (digit_bounds _ _).2 _

theorem blocked_self (hs : stable I s) (he : enabled s e)
    (hb : blocked I e x δ) (hx : 0≤x) (hu : x<1) (j : ℕ) :
    blocked I e (stripDigit x j) (2^j*δ) := by
  by_cases hz : j=0
  · subst j
    simpa [digit_zero hx hu] using hb
  exact blocked_orbit hs he he hb hx hu (by omega)

end BarrierSteps

section Seam

variable {M K : Type} {I : Panel M} {A : Chart M K}
    {s e : Bool} {x u v a b C σ : ℝ} {n j : ℕ}

def seam (n j : ℕ) := (top true n j+1)/2

theorem seam_open (h : j+1<n) : seam n j∈Set.Ioo (0:ℝ) 1 := by
  have h₀ := (tile_inside true (show j<n by omega)).1.trans_lt
    (tile_positive true (show j<n by omega))
  have h₁ := (tile_positive true h).trans_le (tile_inside true h).2
  rw [←tile_meet] at h₁
  unfold seam
  constructor <;> linarith only [h₀,h₁]

theorem seam_strict {k : ℕ} (h : j<k) (hk : k<n) : seam n j<seam n k := by
  have he := bottom_strict true (Nat.succ_lt_succ h) (show k+1≤n from hk)
  unfold seam
  rw [tile_meet,tile_meet]
  linarith only [he]

theorem lens_slack (hu : u<x) (hv : x<v)
    (hl : lens a b (ripple u)≤C) (hr : lens a b (ripple v)≤C) :
    lens a b (ripple x)+4*(x-u)*(v-x)≤C := by
  have hh := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hv.le)
  have ht := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu.le)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr (hu.trans hv))).mp
  unfold lens ripple at *
  linarith only [hh,ht]

theorem map_contact (hp : priced I A C) (hs : 0≤σ)
    (h : |ripple x-top true n j|≤4*σ)
    (hv : ∀ m,I.active m e → C-2*σ^2≤A.fee m x) :
    blocked I e (seam n j) (3*σ) := by
  intro m u v h₀ h₁ hu hw
  unfold seam at hu hw
  unfold ripple at h
  have hL : σ<x-u := by linarith only [hu,abs_le.mp h]
  have hR : σ<v-x := by linarith only [hw,abs_le.mp h]
  have he : A.fee m x+4*(x-u)*(v-x)≤C := lens_slack
    (by linarith only [hL,hs]) (by linarith only [hR,hs])
    (interval_fee hp h₀) (interval_fee hp h₁)
  have hf : σ*σ<(x-u)*(v-x) := (mul_le_mul_of_nonneg_right hL.le hs).trans_lt
    (mul_lt_mul_of_pos_left hR (hs.trans_lt hL))
  linarith only [he,hv m h₀.1,hf,sq_nonneg σ]

theorem forced_seam [Fintype M] (hn : Near n C σ) (ho : n%2=1 ∨ σ=0)
    (h : spans I s) (hp : priced I A C) (he : enabled s e)
    (hk : ticketsUsed I A e≤n+1) (hj : j+1<n) :
    blocked I e (seam n j) (3*σ) := by
  have hs := Nat.le_of_succ_le_succ ((total_slots A h he).trans hk)
  obtain ⟨t,ht,hw⟩ := sweep_pressure hn ho (swept h hp he) hs hj
  obtain ⟨x,hx,rfl⟩ := ripple_onto ht
  exact map_contact hp hn.nonneg hw.1 fun m hm => hw.2 _ (in_rack A h he false hm)
    _ (in_rack A h he true hm)

end Seam

section Marks

def marks (n : ℕ) : Finset ℝ := (Finset.range (n-1)).image (seam n)

def denomNat (n : ℕ) := n^2+n%2

def markIndex (n i : ℕ) := (i+1)*n+(n%2)*((i+1)%2)

variable {i n : ℕ} {x : ℝ}

theorem marked : x∈marks n ↔ ∃ i,i+1<n ∧ seam n i=x := by
  simp only [marks,Finset.mem_image,Finset.mem_range]
  exact exists_congr fun i => and_congr_left fun _ => by omega

theorem marks_inside (n : ℕ) : CutsIn (marks n) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := marked.mp hx
  exact seam_open hi

theorem marks_size (n : ℕ) : (marks n).card=n-1 := by
  have hi : Set.InjOn (seam n) (Finset.range (n-1)) := by
    intro i h j h' he
    have h₁ := Finset.mem_range.mp h
    have h₂ := Finset.mem_range.mp h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact (seam_strict h (by omega : j<n)).ne he
    exact (seam_strict h (by omega : i<n)).ne he.symm
  rw [marks,Finset.card_image_of_injOn hi,Finset.card_range]

theorem denom_nat (n : ℕ) : (denomNat n:ℝ)=denom true n := by
  simp [denomNat,denom]

theorem seam_grid (hn : 0<n) (i : ℕ) : seam n i=(markIndex n i:ℝ)/denomNat n := by
  rw [denom_nat]
  have hp := denom_pos true hn
  unfold seam top midpointAt halfWidth markIndex
  push_cast
  field_simp
  have he : i%2=0 ∧ (i+1)%2=1 ∨ i%2=1 ∧ (i+1)%2=0 := by omega
  rcases he with ⟨hi,hj⟩|⟨hi,hj⟩ <;>
    simp [vertical,horizontal,stride,swing,hi,hj] <;> ring

theorem seam_scaled (hn : 0<n) (i : ℕ) :
    (denomNat n:ℝ)*seam n i=markIndex n i := by
  rw [seam_grid hn,mul_div_cancel₀]
  rw [denom_nat]
  exact (denom_pos _ hn).ne'

end Marks

section Lattice

def lattice (m : ℕ) :=
  ((Finset.range m).image (fun j : ℕ => (j:ℝ)/m)).erase 0

variable {m n i : ℕ} {x : ℝ}

theorem lattice_size (m : ℕ) : (lattice m).card≤m := by
  refine Finset.card_erase_le.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_range]

theorem lattice_in (m : ℕ) : CutsIn (lattice m) := by
  intro x hx
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  have hh := Finset.mem_range.mp hj
  have hp : (0:ℝ)<m := by exact_mod_cast (Nat.zero_le _).trans_lt hh
  exact ⟨lt_of_le_of_ne (by positivity) (Ne.symm hne),
    (div_lt_one hp).mpr (by exact_mod_cast hh)⟩

theorem scaled_member (hm : 0<m) (hx : x∈Set.Ioo (0:ℝ) 1)
    (h : ∃ k : ℤ, (m:ℝ)*x=k) : x∈lattice m := by
  obtain ⟨k,hk⟩ := h
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hl : (0:ℤ)≤k := by
    have he : 0≤(k:ℝ) := by rw [←hk];exact mul_nonneg hp.le hx.1.le
    exact_mod_cast he
  have hu : k<(m:ℤ) := by
    have he : (k:ℝ)<m := by rw [←hk];exact mul_lt_of_lt_one_right hp hx.2
    exact_mod_cast he
  refine Finset.mem_erase.mpr ⟨hx.1.ne',Finset.mem_image.mpr ⟨k.toNat,
    Finset.mem_range.mpr (by omega),?_⟩⟩
  rw [←Int.cast_natCast k.toNat,Int.toNat_of_nonneg hl,←hk,mul_div_cancel_left₀ _ hp.ne']

theorem lattice_scaled (hx : x∈lattice m) : ∃ k : ℤ,(m:ℝ)*x=k := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
  have hp : (0:ℝ)<m := by
    exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_range.mp hj)
  exact ⟨j,by rw [Int.cast_natCast,mul_div_cancel₀ _ hp.ne']⟩

theorem lattice_forward (m : ℕ) : Forward (lattice m) := by
  intro x hx
  obtain ⟨k,hk⟩ := lattice_scaled hx
  have hm : 0<m := by
    by_contra! he
    simp [lattice,Nat.eq_zero_of_le_zero he] at hx
  have hu := lattice_in _ _ hx
  obtain ⟨i,_,ht,hv⟩ := step_preimage hu.1.le hu.2
  rcases ht.eq_or_lt with he|he
  · exact Or.inl he.symm
  right
  apply scaled_member hm ⟨he,hv⟩
  unfold twice
  split
  · exact ⟨2*k,by push_cast;linarith only [hk]⟩
  exact ⟨2*k-m,by push_cast;linarith only [hk]⟩

end Lattice

section Echoes

def echo (n : ℕ) (t : ℝ) :=
  ∃ i,i+1<n ∧ ∃ j,stripDigit (seam n i) j=t

open Classical in
def echoes (n : ℕ) := (lattice (denomNat n)).filter (echo n)

def barriers (online : Bool) (n : ℕ) := if online then echoes n else marks n

variable {m n i : ℕ} {x : ℝ}

theorem denom_nat_pos (hn : 0<n) : 0<denomNat n := by
  unfold denomNat
  positivity

theorem strip_scaled (h : ∃ k : ℤ,(m:ℝ)*x=k) (j : ℕ) :
    ∃ k : ℤ,(m:ℝ)*stripDigit x j=k := by
  obtain ⟨k,hk⟩ := h
  refine ⟨2^j*k-m*⌊(2:ℝ)^j*x⌋,?_⟩
  unfold stripDigit
  push_cast
  linarith only [congrArg (fun c : ℝ => (2:ℝ)^j*c) hk]

theorem echo_in : x∈echoes n ↔ 0<x ∧ echo n x := by
  classical
  rw [echoes,Finset.mem_filter]
  constructor
  · exact fun ⟨hg,he⟩ => ⟨(lattice_in _ _ hg).1,he⟩
  rintro ⟨hx,he⟩
  refine ⟨?_,he⟩
  obtain ⟨i,hi,j,rfl⟩ := he
  have hn : 0<n := by omega
  exact scaled_member (denom_nat_pos hn) ⟨hx,(digit_bounds _ _).2⟩
    (strip_scaled ⟨markIndex n i,by rw [Int.cast_natCast,seam_scaled hn]⟩ j)

theorem echoes_include (n : ℕ) : marks n⊆echoes n := by
  intro t ht
  obtain ⟨i,hi,rfl⟩ := marked.mp ht
  have hh := seam_open hi
  exact echo_in.mpr ⟨hh.1,i,hi,0,digit_zero hh.1.le hh.2⟩

theorem echo_inside (n : ℕ) : CutsIn (echoes n) := by
  intro t ht
  classical
  exact lattice_in _ _ (Finset.mem_filter.mp ht).1

theorem echo_forward (n : ℕ) : Forward (echoes n) := by
  intro t ht
  obtain ⟨_,i,hi,j,rfl⟩ := echo_in.mp ht
  rw [strip_twice]
  rcases (digit_bounds (seam n i) (j+1)).1.eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr (echo_in.mpr ⟨he,i,hi,j+1,rfl⟩)

theorem barriers_exist (online : Bool) (n : ℕ) :
    marks n⊆barriers online n ∧ CutsIn (barriers online n) ∧
      (online=true → Forward (barriers online n)) := by
  cases online
  · exact ⟨Finset.Subset.refl _,marks_inside _,fun h => (Bool.false_ne_true h).elim⟩
  exact ⟨echoes_include _,echo_inside _,fun _ => echo_forward _⟩

end Echoes

section BarrierLower

variable {M K : Type} [Fintype M] {I : Panel M} {A : Chart M K}
    {s e online : Bool} {n i : ℕ}

def needed (online : Bool) (n : ℕ) := (barriers online n).card+1

theorem terminal_needed (hn : 0<n) : needed false n=n := by
  change (marks n).card+1=n
  rw [marks_size]
  omega

theorem barrier_lower (hn : 0<n)
    (h : spans I s) (hp : priced I A (floorCost true n)) (he : enabled s e)
    (hk : ticketsUsed I A e≤n+1) (hs : online=true → stable I s) :
    barriers online n⊆ends I e := by
  have hb (i : ℕ) (hi : i+1<n) : blocked I e (seam n i) 0 := by
    simpa only [mul_zero] using forced_seam (near_exact hn) (Or.inr rfl) h hp he hk hi
  intro x hx
  cases online
  · obtain ⟨i,hi,rfl⟩ := marked.mp hx
    exact pays_exact h he (hb _ hi) (seam_open hi).1 (seam_open hi).2.le
  obtain ⟨hx,i,hi,j,rfl⟩ := echo_in.mp hx
  have hu := blocked_self (hs rfl) he (hb _ hi) (seam_open hi).1.le (seam_open hi).2 j
  rw [mul_zero] at hu
  exact pays_exact h he hu hx (digit_bounds _ _).2.le

theorem cut_budget (hn : 0<n)
    (h : spans I s) (hp : priced I A (floorCost true n)) (he : enabled s e)
    (hk : ticketsUsed I A e≤n+1) (hs : online=true → stable I s) :
    needed online n≤(rows I e).card := by
  have hh := barrier_lower hn h hp he hk hs
  have hu : 1∉barriers online n :=
    fun hz => (lt_irrefl (1:ℝ)) ((barriers_exist online n).2.1 _ hz).2
  have hc := Finset.card_le_card (Finset.insert_subset (last_cut h hp he) hh)
  rw [Finset.card_insert_of_notMem hu] at hc
  exact hc.trans (ends_cap _ _)

theorem one_more (hn : 0<n) (h : spans I s) (hp : priced I A (floorCost true n))
    (he : enabled s e) : n+1≤ticketsUsed I A e := by
  have hh := total_slots A h he
  have hz := slots_nonempty true (lineRack A h he false) (lineRack A h he true)
  by_contra! h'
  have hg := swept h hp he
  have hi : 0<n-1 := by omega
  have hv := cover_floor hi hg (fun hf => (Bool.false_ne_true hf.symm).elim) (by omega)
  have hd := floor_descend true hi
  rw [Nat.sub_add_cancel hn] at hd
  exact hd.not_ge hv

theorem tickets_minimum {C : ℝ} (hn : 0<n) (h : spans I s) (hp : priced I A C)
    (he : enabled s e) (hk : ticketsUsed I A e≤n+1) : floorCost true n≤C :=
  cover_floor hn (swept h hp he) (fun hf => (Bool.false_ne_true hf.symm).elim)
    (Nat.le_of_succ_le_succ ((total_slots A h he).trans hk))

end BarrierLower

section SaturationLower

def copies (s : Bool) (m : ℕ) := if s then 2*m else m

variable {M K L : Type} [Fintype M] [Fintype K]
    {D : SDevice M K L} {I : Panel M} {A : Chart M K}
    {s online : Bool} {n : ℕ} {C : ℝ}

theorem bottleneck_side (hp : priced I A C) (hk : Fintype.card K<copies s (n+2)) :
    ∃ e,enabled s e ∧ ticketsUsed I A e≤n+1 := by
  cases s
  · have he : Fintype.card K<n+2 := hk
    exact ⟨true,Or.inr rfl,(entries_over hp true).trans (by omega)⟩
  have ht := entries_joint hp
  have he : Fintype.card K<2*(n+2) := hk
  by_cases h : ticketsUsed I A true≤n+1
  · exact ⟨true,Or.inr rfl,h⟩
  exact ⟨false,Or.inl rfl,by omega⟩

theorem spectral_floor (hn : 0<n) (h : squareServes online s C D)
    (hk : Fintype.card K<copies s (n+2)) : floorCost true n≤C := by
  by_contra! hf
  have hc : C<2 := by linarith only [hf,cap_floor true hn]
  obtain ⟨I,hs,_,hp⟩ := plan_envelope (chart_needed h hc)
  obtain ⟨e,he,hu⟩ := bottleneck_side hp hk
  exact hf.not_ge (tickets_minimum hn hs hp he hu)

theorem exact_entries (hn : 0<n) (h : spans I s) (hp : priced I A (floorCost true n))
    (hk : Fintype.card K≤copies s (n+1)) {e : Bool} (he : enabled s e) :
    ticketsUsed I A e=n+1 := by
  refine le_antisymm ?_ (one_more hn h hp he)
  cases s
  · exact (entries_over hp _).trans hk
  have hu := (entries_joint hp).trans hk
  have hl := one_more hn h hp (e:=false) (Or.inl rfl)
  have hr := one_more hn h hp (e:=true) (Or.inr rfl)
  change ticketsUsed I A false+ticketsUsed I A true≤2*(n+1) at hu
  cases e <;> omega

theorem saturation_lower (hn : 0<n)
    (h : squareServes online s (floorCost true n) D)
    (hk : Fintype.card K≤copies s (n+1)) :
    copies s (needed online n)≤Fintype.card M ∧ Fintype.card K=copies s (n+1) := by
  have hc : floorCost true n<2 := by linarith only [cap_floor true hn]
  obtain ⟨I,hs,ho,hp⟩ := plan_envelope (chart_needed h hc)
  have hh := exact_entries hn hs hp hk (e:=true) (Or.inr rfl)
  have ht := cut_budget hn hs hp (e:=true) (Or.inr rfl) hh.le ho
  cases s
  · exact ⟨ht.trans (Finset.card_le_univ _),le_antisymm hk (hh.symm.le.trans (entries_over hp _))⟩
  have hg := exact_entries hn hs hp hk (e:=false) (Or.inl rfl)
  have hh' := cut_budget hn hs hp (e:=false) (Or.inl rfl) hg.le ho
  have hu := entries_joint hp
  have hv := rows_exclusive hp
  simp only [copies,ite_true] at hk ⊢
  omega

end SaturationLower

end Feedback

#print axioms Feedback.ends_cap
#print axioms Feedback.end_present
#print axioms Feedback.last_cut
#print axioms Feedback.left_room
#print axioms Feedback.pays_cut
#print axioms Feedback.pays_exact
#print axioms Feedback.step_preimage
#print axioms Feedback.blocked_step
#print axioms Feedback.blocked_orbit
#print axioms Feedback.blocked_self
#print axioms Feedback.seam_open
#print axioms Feedback.seam_strict
#print axioms Feedback.lens_slack
#print axioms Feedback.map_contact
#print axioms Feedback.forced_seam
#print axioms Feedback.marked
#print axioms Feedback.marks_inside
#print axioms Feedback.marks_size
#print axioms Feedback.denom_nat
#print axioms Feedback.seam_grid
#print axioms Feedback.seam_scaled
#print axioms Feedback.lattice_size
#print axioms Feedback.lattice_in
#print axioms Feedback.scaled_member
#print axioms Feedback.lattice_scaled
#print axioms Feedback.lattice_forward
#print axioms Feedback.denom_nat_pos
#print axioms Feedback.strip_scaled
#print axioms Feedback.echo_in
#print axioms Feedback.echoes_include
#print axioms Feedback.echo_inside
#print axioms Feedback.echo_forward
#print axioms Feedback.barriers_exist
#print axioms Feedback.terminal_needed
#print axioms Feedback.barrier_lower
#print axioms Feedback.cut_budget
#print axioms Feedback.one_more
#print axioms Feedback.tickets_minimum
#print axioms Feedback.bottleneck_side
#print axioms Feedback.spectral_floor
#print axioms Feedback.exact_entries
#print axioms Feedback.saturation_lower
