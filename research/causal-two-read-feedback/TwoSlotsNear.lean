import TwoEvenPressure

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section StrideWitness

variable {n i r j : ℕ} {A B X Y : Rack} {C σ t l a b u v : ℝ}

def nearKnot (A B : Rack) (n j : ℕ) (σ : ℝ) :=
  ∃ a∈A.pts,∃ b∈B.pts,
    |center a b-midpointAt true n j|≤2*σ ∧ |spread a b-halfShift true n j|≤σ

theorem sweep_near_knot (hn : Near n C σ)
    (hi : i+r=n) (h : reaches A B C l) (ho : ordered A B l)
    (hs : slots true A B≤r) (ht : required n i r C σ A.lo B.lo)
    (hl : i≤j) (hj : j<n) : nearKnot A B n j σ := by
  induction r generalizing A B i l with
  | zero => omega
  | succ r ih =>
    rcases hl.eq_or_lt with h'|h'
    · subst j
      have hf := fee_required hn hi h ho hs ht
      exact ⟨_,lo_in A,_,lo_in B,
        near_center hn hi h.2.1 hf ht (tab_upper hn.hn h hs hi),
        (near_pair hn h.2.1 hf).2⟩
    obtain ⟨X,Y,t,hx,hf,hp,hk,_,_,ho',_,_,ha,hb⟩ := sweep_sides h ho hs (by omega)
    have hu := next_required hn.hn hi ht hf hx.2.1 hp
    obtain ⟨a,h₁,b,h₂,he⟩ := ih (by omega) hx ho' hk hu h'
    exact ⟨a,ha h₁,b,hb h₂,he⟩

theorem sweep_locate (hn : Near n C σ) (h : sweeps A B C) (hs : slots true A B≤n)
    (hj : j<n) :
    ∀ k,j≤k → k≤j+1 → ∃ u,(u∈A.pts ∨ u∈B.pts) ∧ |u-knot true n k|≤3*σ := by
  have hc := start_sweep h
  obtain ⟨a,ha,b,hb,hh,hu⟩ := sweep_near_knot hn (Nat.zero_add n) hc
    ⟨(break_range A).1,(break_range B).1⟩ hs (near_start hn hc.2.1) (Nat.zero_le j) hj
  intro k hl hk
  unfold center at hh
  unfold spread at hu
  rcases show k=j ∨ k=j+1 by omega with rfl|rfl
  · rw [knot]
    refine ⟨min a b,?_,?_⟩
    · rcases min_choice a b with h|h
      · rw [h];exact Or.inl ha
      rw [h];exact Or.inr hb
    rcases le_total a b with hz|hz
    · rw [min_eq_left hz]
      rw [abs_of_nonpos (sub_nonpos.mpr hz)] at hu
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp hh,abs_le.mp hu]
    rw [min_eq_right hz]
    rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hu
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp hu]
  rw [knot_next]
  refine ⟨max a b,?_,?_⟩
  · rcases max_choice a b with h|h
    · rw [h];exact Or.inl ha
    rw [h];exact Or.inr hb
  rcases le_total a b with hz|hz
  · rw [max_eq_right hz]
    rw [abs_of_nonpos (sub_nonpos.mpr hz)] at hu
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp hu]
  rw [max_eq_left hz]
  rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hu
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hu]

end StrideWitness

section KnotSpace

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}

def stepSize (n : ℕ) := (n:ℝ)/denom true n

def localRange (n : ℕ) (σ : ℝ) :=
  2≤n ∧ σ∈Set.Icc (0:ℝ) 1 ∧ σ≤stepSize n/100

def linedUp (q : ℕ → ℝ) (n : ℕ) (σ : ℝ) :=
  ∀ i,i≤n → |q i-knot true n i|≤3*σ

theorem step_pos (hn : 0<n) : 0<stepSize n := div_pos (by positivity) (denom_pos true hn)

theorem step_min (hn : 2≤n) (i : ℕ) :
    stepSize n≤knot true n (i+1)-knot true n i := by
  rw [knot_next,knot,show ∀ a b : ℝ,a+b-(a-b)=2*b by intros;ring]
  rw [halfShift,stepSize,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (denom_pos true (by omega)).le
  have hu : (2:ℝ)≤n := by exact_mod_cast hn
  have hh : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : n%2≤1)
  simp only [horizontal,swing,ite_true]
  split <;> linarith only [hu,hh,Nat.cast_nonneg (α:=ℝ) (n%2)]

theorem step_two (n i : ℕ) :
    knot true n (i+2)-knot true n i=4*stepSize n := by
  have hv (j) : knot true n (j+1)-knot true n j=2*halfShift true n j := by
    rw [knot_next,knot];ring
  have ht : halfShift true n i+halfShift true n (i+1)=2*stepSize n := by
    rw [halfShift,halfShift,←add_div,horizontal_step,stepSize]
    simp only [stride,ite_true]
    ring
  linarith only [hv i,hv (i+1),ht]

theorem step_limits (h : localRange n σ) :
    nearFloor n σ≤25/9*stepSize n^2 := by
  have hn := h.1
  have ha : (2:ℝ)≤n := by exact_mod_cast hn
  have hp := denom_pos true (show 0<n by omega)
  have hh : 9*denom true n≤10*(n:ℝ)^2 := by
    simp only [denom,ite_true]
    rcases eq_or_lt_of_le hn with rfl|he
    · norm_num
    have hl : (3:ℝ)≤n := by exact_mod_cast he
    have hv : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : n%2≤1)
    nlinarith only [hl,hv]
  have he : 0<(n:ℝ) := by linarith only [ha]
  unfold nearFloor floorCost stepSize
  apply le_trans (b:=5/(2*denom true n))
  · field_simp
    nlinarith only [ha,h.2.1.1,h.2.1.2]
  field_simp
  linarith only [hh]

theorem lined_left (hq : linedUp q n σ) (hi : i≤n) (hj : j≤n) :
    knot true n j-knot true n i-6*σ≤q j-q i := by
  linarith only [abs_le.mp (hq i hi),abs_le.mp (hq j hj)]

theorem lined_mono (h : localRange n σ) (hq : linedUp q n σ) (hi : i<j) (hj : j≤n) :
    q i<q j := by
  have hp := step_pos (show 0<n by omega)
  linarith only [lined_left hq (hi.le.trans hj) hj,knot_mono n (show i+1≤j from hi),
    step_min h.1 i,h.2.2,hp]

end KnotSpace

section SlotRanks

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}
variable {M K : Type} [Fintype M] [Fintype K] {I : Panel M} {A : Chart M K}
variable {s e : Bool}

theorem close_slot (h : localRange n σ) (hs : spans I s)
    (hp : priced I A (nearFloor n σ)) (he : enabled s e)
    (hk : Fintype.card K=n+1) (hi : i≤n) :
    ∃ j,|A.value j-knot true n i|≤3*σ := by
  have hu := Nat.le_of_succ_le_succ ((total_slots A hs he).trans ((entries_over hp e).trans_eq hk))
  have ht := h.1
  have hv := sweep_locate (canon_near ht h.2.1) (swept hs hp he) hu
    (show i-1<n by omega) i (by omega) (by omega)
  obtain ⟨a,ha,hh⟩ := hv
  rcases ha with ha|ha <;> obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha <;> exact ⟨j,hh⟩

theorem close_order (h : localRange n σ) (hs : spans I s)
    (hp : priced I A (nearFloor n σ)) (he : enabled s e)
    (hk : Fintype.card K=n+1) :
    ∃ u : ℕ → K,linedUp (A.value ∘ u) n σ ∧ ∀ j,∃ i≤n,u i=j := by
  have hh (i : ℕ) : ∃ j,i≤n → |A.value j-knot true n i|≤3*σ := by
    obtain ⟨j,hj⟩ := close_slot h hs hp he hk (min_le_right i n)
    exact ⟨j,fun hi => by rwa [min_eq_left hi] at hj⟩
  choose u hu using hh
  have hq : linedUp (A.value ∘ u) n σ := hu
  let v : Fin (n+1) → K := fun i => u i.val
  have hi : Function.Injective v := by
    intro i j hij
    change u i.val=u j.val at hij
    have hr : (A.value ∘ u) i.val=(A.value ∘ u) j.val := congrArg A.value hij
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact ((lined_mono h hq hl (Nat.le_of_lt_succ j.isLt)).ne hr).elim
    · exact Fin.ext hl
    exact ((lined_mono h hq hl (Nat.le_of_lt_succ i.isLt)).ne hr.symm).elim
  have hb := (Fintype.bijective_iff_injective_and_card v).mpr
    ⟨hi,by rw [Fintype.card_fin,hk]⟩
  refine ⟨u,hq,fun j => ?_⟩
  obtain ⟨i,hi⟩ := hb.2 j
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hi⟩

end SlotRanks

section KnotGaps

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}

theorem near_widths (h : localRange n σ) {a b : ℝ} (hp : lens a b x≤nearFloor n σ) :
    |x-a|≤12/5*stepSize n ∧ |x-b|≤12/5*stepSize n ∧ |b-a|≤10/3*stepSize n := by
  have hn := h.1
  have hs := step_pos (show 0<n by omega)
  have ht := hp.trans (step_limits h)
  unfold lens at ht
  refine ⟨?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [sq_abs] <;> linarith only [ht,sq_nonneg (x-a),sq_nonneg (x-b),sq_nonneg (2*x-a-b),
      sq_nonneg (stepSize n)]

theorem nearest_slots (h : localRange n σ) (hq : linedUp q n σ)
    (hi : i<j) (hj : j≤n) (hp : lens (q i) (q j) x≤nearFloor n σ) :
    j=i+1 := by
  by_contra hh
  have hv := knot_mono n (show i+2≤j by omega)
  have hl := lined_left hq (hi.le.trans hj) hj
  have hs := step_pos (show 0<n by omega)
  linarith only [hv,hl,hs,h.2.2,step_two n i,(abs_le.mp (near_widths h hp).2.2).2]

def linkPay (q : ℕ → ℝ) (i : ℕ) (x : ℝ) := lens (q i) (q (i+1)) x

theorem step_together (h : localRange n σ) (hq : linedUp q n σ)
    (hi : i<n) (hj : j<n) (hp : linkPay q i x≤nearFloor n σ)
    (hr : linkPay q j x≤nearFloor n σ) : j≤ i+1 := by
  by_contra! hz
  have hs := step_pos (show 0<n by omega)
  have ht := knot_mono n (show i+3≤j+1 by omega)
  have hv := lined_left hq hi.le (show j+1≤n from hj)
  have hh := step_min h.1 (i+2)
  have he := (abs_le.mp (near_widths h hp).1).2
  have hl := (abs_le.mp (near_widths h hr).2.1).1
  linarith only [hs,ht,hv,hh,he,hl,step_two n i,h.2.2]

theorem starts_first (h : localRange n σ) (hq : linedUp q n σ)
    (hi : i<n) (hp : linkPay q i (-1)≤nearFloor n σ) : i=0 := by
  by_contra hz
  have hs := step_pos (show 0<n by omega)
  have ht := knot_mono n (show 0+2≤ i+1 by omega)
  have hv := (knot_bound true (show 0<n by omega)).1
  have he := (abs_le.mp (near_widths h hp).2.1).1
  linarith only [hs,ht,hv,he,step_two n 0,h.2.2,abs_le.mp (hq (i+1) hi)]

theorem ends_last (h : localRange n σ) (hq : linedUp q n σ)
    (hi : i<n) (hp : linkPay q i 1≤nearFloor n σ) : i+1=n := by
  by_contra hz
  have hs := step_pos (show 0<n by omega)
  have ht := knot_mono n (show i+2≤n by omega)
  have hv := (knot_endpoint (show 0<n by omega)).2
  have he := (abs_le.mp (near_widths h hp).1).2
  linarith only [hs,ht,hv,he,step_two n i,h.2.2,abs_le.mp (hq i hi.le)]

end KnotGaps

section RowChain

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}
variable {G : Finset ℝ} {hg : CutsIn G} {f : ℝ → ℝ} {u : Cell G → ℕ}
variable {z : ℕ → ℝ}

theorem exact_pair (h : localRange n σ) (hq : linedUp q n σ)
    (hi : i≤n) (hj : j≤n) (hh : i≠j) (hp : lens (q i) (q j) x≤nearFloor n σ) :
    ∃ k<n,∀ y,linkPay q k y=lens (q i) (q j) y := by
  rcases lt_or_gt_of_ne hh with hv|hv
  · have he := nearest_slots h hq hv hj hp
    exact ⟨_,hv.trans_le hj,fun _ => by rw [he];rfl⟩
  have he := nearest_slots h hq hv hi ((lens_symm _ _ _).trans_le hp)
  exact ⟨_,hv.trans_le hi,fun _ => by rw [he];exact lens_symm _ _ _⟩

structure consecutive (f : ℝ → ℝ) {G : Finset ℝ} (hg : CutsIn G) (q : ℕ → ℝ)
    (u : Cell G → ℕ) (n : ℕ) (C : ℝ) : Prop where
  valid : ∀ i,u i<n
  left : ∀ i,linkPay q (u i) (ripple (f i.val))≤C
  right : ∀ i,linkPay q (u i) (ripple (f (boundary hg i)))≤C

theorem consecutive_rows {K : Type} [Fintype K] {A : Chart (Cell G) K}
    (h : localRange n σ) (hf : dial f) (hk : Fintype.card K=n+1)
    (hp : priced (dialPanel f hg) A (nearFloor n σ)) :
    ∃ q u,linedUp q n σ ∧ consecutive f hg q u n (nearFloor n σ) := by
  obtain ⟨v,hq,hv⟩ := close_order h (panel_span hf hg) hp (Or.inr rfl) hk
  let q := A.value ∘ v
  have ht (i : Cell G) : ∃ j<n,
      linkPay q j (ripple (f i.val))≤nearFloor n σ ∧
      linkPay q j (ripple (f (boundary hg i)))≤nearFloor n σ := by
    obtain ⟨a,ha,he⟩ := hv (A.atSlot i false)
    obtain ⟨b,hb,hu⟩ := hv (A.atSlot i true)
    obtain ⟨_,_,_,hs,hl,hr⟩ := hp i true rfl
    have hd : a≠b := by
      rintro rfl
      have h₁ := hs false
      have h₂ := hs true
      rw [←he] at h₁
      rw [←hu] at h₂
      exact Bool.false_ne_true (congrArg Prod.snd (h₁.symm.trans h₂))
    have hc (x : ℝ) : A.fee i x=lens (q a) (q b) (ripple x) := by
      simp only [Chart.fee,Chart.rate,q,Function.comp_apply,he,hu]
    rw [hc] at hl hr
    obtain ⟨j,hj,he'⟩ := exact_pair h hq ha hb hd hl
    exact ⟨_,hj,(he' _).trans_le hl,(he' _).trans_le hr⟩
  choose u hu ht using ht
  exact ⟨q,u,hq,hu,fun i => (ht i).1,fun i => (ht i).2⟩

end RowChain

section FirstPass

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}
variable {G : Finset ℝ} {hg : CutsIn G} {f : ℝ → ℝ} {u : Cell G → ℕ}
variable {z : ℕ → ℝ}

def originCell (G : Finset ℝ) : Cell G := ⟨0,Finset.mem_insert_self _ _⟩

theorem origin_used (h : localRange n σ) (hf : dial f) (hq : linedUp q n σ)
    (hc : consecutive f hg q u n (nearFloor n σ)) : u (originCell G)=0 := by
  have hl := hc.left (originCell G)
  rw [show (originCell G).val=0 from rfl,hf.2.2.1,show ripple 0= -1 by norm_num [ripple]] at hl
  exact starts_first h hq (hc.valid _) hl

theorem last_before (h : localRange n σ) (hf : dial f) (hq : linedUp q n σ)
    (hc : consecutive f hg q u n (nearFloor n σ)) (hk : k<n) :
    ∃ i : Cell G,u i=k ∧ (∀ j,u j≤k → j.val≤ i.val) ∧
      (k+1=n → boundary hg i=1) ∧
      (k+1<n → ∃ l : Cell G,u l=k+1 ∧ l.val=boundary hg i) := by
  let S := Finset.univ.filter (fun i : Cell G => u i≤k)
  have hs : S.Nonempty := ⟨originCell G,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(origin_used h hf hq hc).le.trans (Nat.zero_le _)⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S Subtype.val hs
  have ht (j : Cell G) (hj : u j≤k) : j.val≤ i.val :=
    hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have ha := (Finset.mem_filter.mp hi).2
  have hb := hc.right i
  rcases Finset.mem_insert.mp (boundary_mem hg i).1 with he|he
  · rw [he,hf.2.2.2,show ripple 1=1 by norm_num [ripple]] at hb
    have hh := ends_last h hq (hc.valid _) hb
    exact ⟨i,by omega,ht,fun _ => he,by intro;omega⟩
  let j : Cell G := ⟨boundary hg i,Finset.mem_insert_of_mem he⟩
  have hv : k<u j := lt_of_not_ge fun hz => (boundary_mem hg i).2.not_ge (ht j hz)
  have hx := step_together h hq (hc.valid i) (hc.valid j) hb (hc.left j)
  have hj := hc.valid j
  exact ⟨i,by omega,ht,by intro;omega,fun _ => ⟨j,by omega,rfl⟩⟩

end FirstPass

section TrackCuts

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}
variable {G : Finset ℝ} {hg : CutsIn G} {f : ℝ → ℝ} {u : Cell G → ℕ}
variable {z : ℕ → ℝ}

structure cutChain (f : ℝ → ℝ) (G : Finset ℝ) (q z : ℕ → ℝ) (n : ℕ) (C : ℝ) : Prop where
  origin : z 0=0
  limit : z n=1
  walls : ∀ k,k≤n → Listed G (z k)
  moves : ∀ k,k<n → z k<z (k+1)
  enters : ∀ k,k<n → linkPay q k (ripple (f (z k)))≤C
  exits : ∀ k,k<n → linkPay q k (ripple (f (z (k+1))))≤C

theorem chain_needed (h : localRange n σ) (hf : dial f) (hq : linedUp q n σ)
    (hc : consecutive f hg q u n (nearFloor n σ)) :
    ∃ z,cutChain f G q z n (nearFloor n σ) := by
  have hn := h.1
  have hh (k : ℕ) : ∃ i : Cell G,k<n →
      u i=k ∧ (∀ j,u j≤k → j.val≤ i.val) ∧ (k+1=n → boundary hg i=1) ∧
      (k+1<n → ∃ l : Cell G,u l=k+1 ∧ l.val=boundary hg i) := by
    by_cases hk : k<n
    · obtain ⟨i,he⟩ := last_before h hf hq hc hk
      exact ⟨i,fun _ => he⟩
    exact ⟨originCell G,fun hv => (hk hv).elim⟩
  choose a ha using hh
  let z : ℕ → ℝ := fun k => Nat.casesOn (motive:=fun _ => ℝ) k 0 (fun t => boundary hg (a t))
  have hx (k : ℕ) (hk : k<n) : ∃ i : Cell G,u i=k ∧ i.val=z k := by
    cases k with
    | zero => exact ⟨_,origin_used h hf hq hc,rfl⟩
    | succ k => exact (ha k (by omega)).2.2.2 hk
  refine ⟨z,rfl,?_,?_,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [hj]
    exact (ha j (by omega)).2.2.1 hj.symm
  · intro k _
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact listed_right hg (a k)
  · intro k hk
    obtain ⟨i,hi,hz⟩ := hx _ hk
    rw [←hz]
    exact ((ha k hk).2.1 i hi.le).trans_lt (boundary_mem hg (a k)).2
  · intro k hk
    obtain ⟨i,hi,hz⟩ := hx _ hk
    rw [←hz,←hi]
    exact hc.left i
  intro k hk
  have ht := hc.right (a k)
  rw [(ha k hk).1] at ht
  exact ht

end TrackCuts

section TrackLayout

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}
variable {G : Finset ℝ} {hg : CutsIn G} {f : ℝ → ℝ} {u : Cell G → ℕ}
variable {z : ℕ → ℝ}

theorem chain_cell (hh : cutChain f G q z n C) (hg : CutsIn G) (i : Cell G) :
    ∃ j : Fin n,z j.val≤ i.val ∧ boundary hg i≤z (j.val+1) := by
  have hs : ∃ j,j≤n ∧ i.val<z j := ⟨n,le_rfl,(cell_bounded hg i).2.trans_eq hh.limit.symm⟩
  have hv := Nat.find_spec hs
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hs≠0 by
    intro he
    rw [he,hh.origin] at hv
    exact hv.2.not_ge (cell_bounded hg i).1)
  rw [hk] at hv
  refine ⟨⟨k,hv.1⟩,?_,listed_next hg i (hh.walls _ hv.1) hv.2⟩
  exact le_of_not_gt fun he => Nat.find_min hs (show k<Nat.find hs by omega)
    ⟨by omega,he⟩

theorem chain_cover (hf : dial f) (hg : CutsIn G) (hh : cutChain f G q z n C) :
    ∃ a : Cell G → Fin n,∀ i,∀ x∈Set.Icc (f i.val) (f (boundary hg i)),
      linkPay q (a i).val (ripple x)≤C := by
  choose a ha hb using chain_cell hh hg
  refine ⟨a,fun i x hx => lens_interval (hh.enters _ (a i).isLt) (hh.exits _ (a i).isLt) ?_⟩
  have hl := (hf.1.monotoneOn (listed_unit hg (hh.walls _ (a i).isLt.le))
    (listed_unit hg (listed_left i)) (ha i)).trans hx.1
  have hu := hx.2.trans (hf.1.monotoneOn (boundary_in hg i)
    (listed_unit hg (hh.walls ((a i).val+1) (a i).isLt)) (hb i))
  unfold ripple
  constructor <;> linarith only [hl,hu]

def chainBoard {A : Type} (a : A → Fin n) (q : ℕ → ℝ) (p d : ℝ) :
    ColumnRows A (Fin (n+1)) :=
  ⟨fun j => p+d*(q j.val+1)/2,fun j => color j.val,fun i => linkIndex (a i)⟩

theorem chain_fee {A : Type} (a : A → Fin n) (q : ℕ → ℝ) (i : A) (p d x : ℝ) :
    columnCost (chainBoard a q p d) i (p+d*x)=d^2/2*linkPay q (a i).val (ripple x) := by
  cases he : color (a i).val <;>
    simp only [columnCost,chainBoard,linkIndex,indexAt,double,he,ite_true,Bool.true_eq_false,
      Bool.false_eq_true,ite_false,linkPay,ripple,lens] <;> ring

end TrackLayout

section ChainDeploy

variable {n i j k m : ℕ} {x y C σ : ℝ} {q : ℕ → ℝ}
variable {G : Finset ℝ} {hg : CutsIn G} {f : ℝ → ℝ} {u : Cell G → ℕ}
variable {z : ℕ → ℝ}
variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {b : I → Bool} {online : Bool}

theorem cuts_columns (hw : linearAxis W f) (hg : CutsIn G)
    (hh : cutChain (unitLine f) G q z n C) (hc : 0≤C) :
    ∃ T : ColumnRows (Cell G) (Fin (n+1)),railServes T (railGrid hw.1 hg)
      (spanSize f/2*√C) := by
  obtain ⟨a,ha⟩ := chain_cover (unitLine_dial hw) hg hh
  refine ⟨chainBoard a q (f 0) (spanSize f),fun j =>
    ⟨fun r => link_color (a j) r,fun x hx => ?_⟩⟩
  have hu := span_size hw
  have ht : x=f 0+spanSize f*normValue f x := by
    rw [normValue,mul_div_cancel₀ _ hu.ne'];ring
  have hv : normValue f x∈Set.Icc (unitLine f j.val) (unitLine f (boundary hg j)) :=
    ⟨div_le_div_of_nonneg_right (sub_le_sub_right hx.1 _) hu.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) hu.le⟩
  rw [ht,chain_fee,mul_pow,sq_sqrt hc]
  refine (mul_le_mul_of_nonneg_left (ha j _ hv) (by positivity : 0≤spanSize f^2/2)).trans_eq ?_
  ring

variable [Fintype M] [Fintype K] [Fintype L]

theorem chain_deploy (hw : linearAxis W f) (b : I → Bool) (hg : CutsIn G)
    (hh : cutChain (unitLine f) G q z n C) (hc : 0≤C)
    (hr : routeDomain online G (Fintype.card M))
    (hk : n+1≤Fintype.card K) (hl : 2*(n+1)≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (dialPrice f C) := by
  obtain ⟨T,hT⟩ := cuts_columns hw hg hh hc
  have he : dialPrice f C=9*(spanSize f/2*√C)^2 := by
    rw [dialPrice,mul_pow,sq_sqrt hc,mul_assoc]
  rw [he]
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hk)
  have hm : Nonempty M := Fintype.card_pos_iff.mp (by have := hr.1;omega)
  have hL : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  exact fog_extend (Function.Embedding.refl M) j (Function.Embedding.refl L)
    (ranks_supply hw b hr hT (by rw [Fintype.card_fin];exact hl))

theorem chain_required (hw : linearAxis W f) (hb : Function.Surjective b)
    (h : localRange n σ) (hk : Fintype.card K=n+1)
    (ht : fogFits online (W ∘ axisAt b) M K L (dialPrice f (nearFloor n σ))) :
    ∃ G,CutsIn G ∧ routeDomain online G (Fintype.card M) ∧
      ∃ q z,linedUp q n σ ∧ cutChain (unitLine f) G q z n (nearFloor n σ) := by
  have hn := h.1
  obtain ⟨G,hg,hd,A,hp⟩ := dial_needed hw hb (by omega) (near_mild hn h.2.1) ht
  obtain ⟨q,u,hq,hc⟩ := consecutive_rows h (unitLine_dial hw) hk hp
  obtain ⟨z,hz⟩ := chain_needed h (unitLine_dial hw) hq hc
  exact ⟨G,hg,hd,q,z,hq,hz⟩

theorem chain_exact (hw : linearAxis W f) (hb : Function.Surjective b)
    (h : localRange n σ) (hk : Fintype.card K=n+1) (hl : 2*(n+1)≤Fintype.card L) :
    fogFits online (W ∘ axisAt b) M K L (dialPrice f (nearFloor n σ)) ↔
      ∃ G,CutsIn G ∧ routeDomain online G (Fintype.card M) ∧
        ∃ q z,cutChain (unitLine f) G q z n (nearFloor n σ) := by
  constructor
  · intro ht
    obtain ⟨G,hg,hd,q,z,_,hz⟩ := chain_required hw hb h hk ht
    exact ⟨G,hg,hd,q,z,hz⟩
  rintro ⟨G,hg,hd,q,z,hz⟩
  have hp := h.1
  have hc := floor_pos true (by omega : 0<n)
  have hu := denom_pos true (by omega : 0<n)
  exact chain_deploy hw b hg hz (by unfold nearFloor;positivity) hd hk.ge hl

end ChainDeploy

end Feedback

#print axioms Feedback.sweep_near_knot
#print axioms Feedback.sweep_locate
#print axioms Feedback.step_pos
#print axioms Feedback.step_min
#print axioms Feedback.step_two
#print axioms Feedback.step_limits
#print axioms Feedback.lined_left
#print axioms Feedback.lined_mono
#print axioms Feedback.close_slot
#print axioms Feedback.close_order
#print axioms Feedback.near_widths
#print axioms Feedback.nearest_slots
#print axioms Feedback.step_together
#print axioms Feedback.starts_first
#print axioms Feedback.ends_last
#print axioms Feedback.exact_pair
#print axioms Feedback.consecutive_rows
#print axioms Feedback.origin_used
#print axioms Feedback.last_before
#print axioms Feedback.chain_needed
#print axioms Feedback.chain_cell
#print axioms Feedback.chain_cover
#print axioms Feedback.chain_fee
#print axioms Feedback.cuts_columns
#print axioms Feedback.chain_deploy
#print axioms Feedback.chain_required
#print axioms Feedback.chain_exact
