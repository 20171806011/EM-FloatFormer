import TwoLineReduction

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SweepOrder

def ordered (A B : Rack) (l : ℝ) := l≤A.breakAt ∧ l≤B.breakAt

def discounts (X Y A B : Rack) (t : ℝ) :=
  ∀ u,t≤u → ∀ a∈A.pts, ∀ b∈B.pts, ∃ c∈X.pts, ∃ d∈Y.pts,lens c d u≤lens a b u

variable {A B X Y : Rack} {C t l : ℝ} {r : ℕ}

theorem low_break (A : Rack) : A.lo≤A.breakAt := by
  unfold Rack.breakAt
  split
  · rename_i h
    have hu := lo_le (A:=A) (Finset.mem_of_mem_erase (Finset.min'_mem _ h))
    unfold center
    linarith only [hu]
  exact (A.safe _ (lo_in A)).2

theorem tail_break (ha : 1<A.size) : A.breakAt≤(tailRack A ha).breakAt := by
  refine le_trans ?_ (low_break _)
  rw [Rack.breakAt,dite_eq_left (remain_iff.mpr ha)]
  change center A.lo (tailRack A ha).lo≤_
  unfold center
  linarith only [lo_le (A:=A) (Finset.mem_of_mem_erase (lo_in (tailRack A ha)))]

theorem ordered_min (h : ordered A B t) (a : ℝ) (ha : a∈A.pts) (b : ℝ) (hb : b∈B.pts) :
    lens A.lo B.lo t≤lens a b t :=
  lens_mono (low_best ha h.1) (low_best hb h.2) le_rfl

def discountsSide (X A : Rack) (t : ℝ) :=
  ∀ u,t≤u → ∀ a∈A.pts, ∃ c∈X.pts,(u-c)^2≤(u-a)^2

theorem discounts_same (A : Rack) (t : ℝ) : discountsSide A A t :=
  fun _ _ a ha => ⟨a,ha,le_rfl⟩

theorem cheaper_side (ha : 1<A.size) : discountsSide (tailRack A ha) A A.breakAt :=
  fun _ hu _ hh => tail_replaces ha hu hh

theorem sweep_sides (h : reaches A B C l) (ho : ordered A B l)
    (hs : slots true A B≤r+1) (hr : 0<r) :
    ∃ (X Y : Rack) (t : ℝ),reaches X Y C t ∧ lens A.lo B.lo t≤C ∧
      (A.lo=X.lo ∨ B.lo=Y.lo) ∧ slots true X Y≤r ∧ l≤t ∧ ordered A B t ∧ ordered X Y t ∧
      discountsSide X A t ∧ discountsSide Y B t ∧ X.pts⊆A.pts ∧ Y.pts⊆B.pts := by
  by_cases hp : slots true A B≤r
  · refine ⟨A,B,l,h,h.2.1,Or.inl rfl,hp,le_rfl,ho,ho,?_⟩
    exact ⟨discounts_same _ _,discounts_same _ _,Finset.Subset.refl _,Finset.Subset.refl _⟩
  rcases pick_break (A:=A) (B:=B) (by omega) with ⟨ha,hd⟩|⟨hb,hd⟩
  · have hw := first_sweep h hd ha
    have hv := pivot_fit h hd
    rw [max_eq_right ho.1] at hw hv
    refine ⟨_,_,_,hw,hv,Or.inr rfl,?_,ho.1,⟨le_rfl,hd⟩,⟨tail_break ha,hd⟩,cheaper_side ha,
      discounts_same _ _,Finset.erase_subset _ _,Finset.Subset.refl _⟩
    have ht := tail_size ha
    have hz := size_pos B
    simp only [slots,ite_true] at hs ⊢
    omega
  have hw := sweep_flip (first_sweep (sweep_flip h) hd hb)
  have hv := (lens_symm A.lo B.lo _).trans_le (pivot_fit (sweep_flip h) hd)
  rw [max_eq_right ho.2] at hw hv
  refine ⟨_,_,_,hw,hv,Or.inl rfl,?_,ho.2,⟨hd,le_rfl⟩,⟨hd,tail_break hb⟩,
    discounts_same _ _,cheaper_side hb,Finset.Subset.refl _,Finset.erase_subset _ _⟩
  have ht := tail_size hb
  have hz := size_pos A
  simp only [slots,ite_true] at hs ⊢
  omega


theorem sweep_consecutive (h : reaches A B C l) (ho : ordered A B l)
    (hs : slots true A B≤r+1) (hr : 0<r) :
    ∃ (X Y : Rack) (t : ℝ),reaches X Y C t ∧ lens A.lo B.lo t≤C ∧
      (A.lo=X.lo ∨ B.lo=Y.lo) ∧ slots true X Y≤r ∧ l≤t ∧ ordered A B t ∧ ordered X Y t ∧
      discounts X Y A B t := by
  obtain ⟨X,Y,t,hx,hf,hp,hk,hw,hu,ho',ha,hb,_,_⟩ := sweep_sides h ho hs hr
  refine ⟨X,Y,t,hx,hf,hp,hk,hw,hu,ho',?_⟩
  intro u hh a h b h'
  obtain ⟨c,hc,he⟩ := ha _ hh _ h
  obtain ⟨d,hd,hg⟩ := hb _ hh _ h'
  exact ⟨_,hc,_,hd,lens_mono he hg le_rfl⟩

end SweepOrder

section IdealTab

variable {n i r : ℕ} {a b C v d t : ℝ}

def residualPot (n i : ℕ) :=
  allot true n i (halfWidth true n i) (halfShift true n i)

theorem joins_equal (n i : ℕ) :
    2*n*(midpointAt true n (i+1)-midpointAt true n i)=
      allot true n (i+1) (halfWidth true n i) (halfShift true n i)+residualPot n (i+1) := by
  have hh := shift_meet n i
  have hv := tile_meet true n i
  unfold top bottom at hv
  unfold residualPot allot
  linarith only [congrArg (fun c : ℝ => ((n:ℝ)-tension true n (i+1))*c) hv,
    congrArg (fun c : ℝ => tension true n (i+1)*c) hh]

theorem allot_exact (hn : 0<n) (i : ℕ) :
    residualPot n i+allot true n (i+1) (halfWidth true n i) (halfShift true n i)=4 := by
  rw [residualPot,allotted_pair]
  have hp := denom_pos true hn
  unfold halfWidth halfShift
  field_simp
  linarith only [weight_squares true n i]

theorem mass_exact (hn : 0<n) (i : ℕ) :
    2*n*(1-midpointAt true n i)+residualPot n i=4*((n:ℝ)-i) := by
  induction i with
  | zero =>
    have hh := start_bottom true n
    unfold bottom at hh
    rw [residualPot,allot,tension_start,Nat.cast_zero]
    linarith only [congrArg (fun c : ℝ => (n:ℝ)*c) hh]
  | succ i ih =>
    rw [Nat.cast_succ]
    linarith only [ih,allot_exact hn i,joins_equal n i]

theorem exact_gap (hn : 0<n) (i : ℕ) (hv : v^2+d^2=C) :
    allot true n i v d+allot true n (i+1) v d+
      denom true n*((v-halfWidth true n i)^2+(d-halfShift true n i)^2)=quoteSlot true n C := by
  rw [allotted_pair,←hv]
  have hp := denom_pos true hn
  unfold halfWidth halfShift quoteSlot
  field_simp
  linarith only [weight_squares true n i]

theorem terminal_rebate (hn : 0<n) (h : lens a b 1≤C) : 0≤rebate true n C a b := by
  rw [lens_split] at h
  have hp := denom_pos true hn
  exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

theorem tab_upper {A B : Rack} (hn : 0<n) (h : reaches A B C t)
    (hs : slots true A B≤r) (hi : i+r=n) :
    tab true n i C A.lo B.lo≤(r:ℝ)*quoteSlot true n C := by
  exact (le_add_of_nonneg_right (terminal_rebate hn (top_fits h))).trans
    (chain_pays hn r h (fun hh => (Bool.false_ne_true hh.symm).elim) hs hi)

end IdealTab

section FeeSplit

def overlapFee (n j : ℕ) (C a b c d : ℝ) :=
  allot true n j (radius C a b) (spread a b)+allot true n j (radius C c d) (spread c d)
    -2*n*(center c d-center a b)

def slotFee (n i : ℕ) (C a b : ℝ) :=
  quoteSlot true n C-allot true n i (radius C a b) (spread a b)-
    allot true n (i+1) (radius C a b) (spread a b)

def required (n i r : ℕ) (C σ a b : ℝ) :=
  r*quoteSlot true n C-σ^2≤tab true n i C a b

structure Near (n : ℕ) (C σ : ℝ) : Prop where
  hn : 0<n
  nonneg : 0≤σ
  small : σ≤1
  fits : C≤2
  ge : 4≤quoteSlot true n C
  cost : (n:ℝ)*(quoteSlot true n C-4)≤σ^2

variable {n i r : ℕ} {a b c d C l t σ : ℝ}

theorem quote_floor (hn : 0<n) :
    quoteSlot true n (floorCost true n)=4 := by
  rw [quoteSlot,floorCost,mul_div_cancel₀ _ (denom_pos true hn).ne']
  norm_num

theorem near_exact (hn : 0<n) : Near n (floorCost true n) 0 := by
  exact ⟨hn,le_rfl,zero_le_one,(cap_floor true hn).trans (by norm_num),
    (quote_floor hn).symm.le,by rw [quote_floor hn];simp⟩

theorem near_start (h : Near n C σ) (he : lens a b (-1)≤C) :
    required n 0 n C σ a b := by
  unfold required
  linarith only [h.cost,tab_start true n he]

theorem next_required (hn : 0<n) (hi : i+(r+1)=n) (ht : required n i (r+1) C σ a b)
    (h : lens a b t≤C) (h' : lens c d t≤C) (hp : a=c ∨ b=d) :
    required n (i+1) r C σ c d := by
  unfold required at *
  rw [Nat.cast_succ] at ht
  linarith only [ht,tab_swap hn (show i+1≤n by omega) h h' (dual:=true) (fun _ => hp)]

theorem fee_nonneg (hn : 0<n) (i : ℕ) (h : lens a b t≤C) :
    0≤slotFee n i C a b := by
  unfold slotFee
  linarith only [slot_bound true hn i (radius_feasible h).1.le]

theorem overhead (hi : i+1≤n) (h : lens a b t≤C) (h' : lens c d t≤C)
    (hp : a=c ∨ b=d) :
    0≤overlapFee n (i+1) C a b c d :=
  sub_nonneg.mpr (transition_pay true hi (lens_overlap h h') (fun _ => lens_pivot hp))

theorem fee_sum (ht : required n i (r+1) C σ a b)
    (hh : tab true n (i+1) C c d≤r*quoteSlot true n C) :
    slotFee n i C a b+overlapFee n (i+1) C a b c d≤σ^2 := by
  unfold slotFee overlapFee
  unfold required at ht
  rw [Nat.cast_succ] at ht
  unfold tab at ht hh
  linarith only [ht,hh]

end FeeSplit

section PairNear

variable {n i r : ℕ} {a b C σ t : ℝ}

theorem denominator_large (hn : 0<n) : 1≤denom true n := by
  have h : (1:ℝ)≤n := by exact_mod_cast hn
  simp only [denom,ite_true]
  nlinarith only [h,show (0:ℝ)≤(n%2:ℕ) by positivity]

theorem near_pair (hn : Near n C σ) (h : lens a b t≤C) (hf : slotFee n i C a b≤σ^2) :
    |radius C a b-halfWidth true n i|≤σ ∧ |spread a b-halfShift true n i|≤σ := by
  have hh := exact_gap hn.hn i (radius_feasible h).1
  have hu := le_mul_of_one_le_left (add_nonneg
    (sq_nonneg (radius C a b-halfWidth true n i)) (sq_nonneg (spread a b-halfShift true n i)))
    (denominator_large hn.hn)
  unfold slotFee at hf
  have he : (radius C a b-halfWidth true n i)^2+(spread a b-halfShift true n i)^2≤σ^2 := by
    linarith only [hh,hu,hf]
  have ha := sq_le_sq.mp ((le_add_of_nonneg_right (sq_nonneg _)).trans he)
  have hb := sq_le_sq.mp ((le_add_of_nonneg_left (sq_nonneg _)).trans he)
  rw [abs_of_nonneg hn.nonneg] at ha hb
  exact ⟨ha,hb⟩

theorem near_pot (hn : Near n C σ) (hi : i≤n) (h : lens a b t≤C)
    (hf : slotFee n i C a b≤σ^2) :
    |allot true n i (radius C a b) (spread a b)-residualPot n i|≤2*n*σ := by
  obtain ⟨ha,hb⟩ := near_pair hn h hf
  have ht := tension_band true hi
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  unfold residualPot allot
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha₁ (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hb₁ ht.1]
  linarith only [mul_le_mul_of_nonneg_left ha₂ (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb₂ ht.1]

theorem near_center (hn : Near n C σ) (hi : i+r=n) (h : lens a b t≤C)
    (hf : slotFee n i C a b≤σ^2) (ht : required n i r C σ a b)
    (hu : tab true n i C a b≤r*quoteSlot true n C) :
    |center a b-midpointAt true n i|≤2*σ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (near_pot hn (show i≤n by omega) h hf)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn.hn
  have he' : (i:ℝ)+r=n := by exact_mod_cast hi
  have he : (r:ℝ)≤n := by linarith only [he',Nat.cast_nonneg (α:=ℝ) i]
  have hh := sub_nonneg.mpr hn.ge
  have hs : σ^2≤(n:ℝ)*σ := by nlinarith only [hn.nonneg,hn.small,hn']
  have hp := mass_exact hn.hn i
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hh
  have hu' := (mul_le_mul_of_nonneg_right he hh).trans hn.cost
  unfold required at ht
  unfold tab at ht hu
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ (show (0:ℝ)<2*n by linarith only [hn'])).mp
  · linarith only [hu,h₁,hs,hp,he',hu',sq_nonneg σ]
  linarith only [ht,h₂,hs,hp,he',hl,sq_nonneg σ]

end PairNear

section Pressure

variable {n i r : ℕ} {A B X Y : Rack} {a b c d C σ t l : ℝ}

theorem fee_required (hn : Near n C σ) (hi : i+r=n) (h : reaches A B C l)
    (ho : ordered A B l) (hs : slots true A B≤r)
    (ht : required n i r C σ A.lo B.lo) :
    slotFee n i C A.lo B.lo≤σ^2 := by
  have hp := slots_nonempty true A B
  cases r with
  | zero => omega
  | succ r =>
    by_cases hz : r=0
    · subst r
      obtain ⟨ha,hb⟩ := stop_one (fun he => (Bool.false_ne_true he.symm).elim)
        (le_antisymm hs hp)
      have hf : lens A.lo B.lo 1≤C := by rw [ha,hb];exact top_fits h
      have hv := (le_abs_self _).trans (radius_feasible hf).2
      unfold required at ht
      unfold tab at ht
      rw [Nat.cast_one] at ht
      unfold slotFee
      rw [show i+1=n from hi]
      unfold allot at ht ⊢
      rw [tension_end]
      linarith only [ht,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)]
    obtain ⟨X,Y,t,hr,hf,hg,hk,_,_,_,_⟩ := sweep_consecutive h ho hs (by omega)
    have hw := fee_sum ht (tab_upper hn.hn hr hk (show i+1+r=n by omega))
    exact (le_add_of_nonneg_right (overhead (show i+1≤n by omega) hf hr.2.1 hg)).trans hw

theorem tension_margin (h : n%2=1) (h₁ : 0< i) (h₂ : i<n) :
    1≤(n:ℝ)-tension true n i := by
  simp only [tension,h,ite_true,show ¬(1:ℕ)=0 by omega,ite_false]
  split
  · have he : (i:ℝ)+1≤n := by exact_mod_cast h₂
    linarith only [he]
  linarith only [show (1:ℝ)≤ i by exact_mod_cast h₁]

theorem near_overlap (he : n%2=1) (hi : i+1<n)
    (h : lens a b t≤C) (h' : lens c d t≤C) (hp : a=c ∨ b=d)
    (hw : overlapFee n (i+1) C a b c d≤σ^2) :
    center a b+radius C a b-t≤σ^2/2 := by
  have hu := lens_overlap h h'
  have hq := lens_pivot hp
  have ht := tension_margin he (Nat.succ_pos i) hi
  have hf := (tension_band true hi.le).1
  have hx : 0≤radius C a b+radius C c d-(center c d-center a b) := sub_nonneg.mpr hu
  unfold overlapFee allot at hw
  linarith only [hw,le_mul_of_one_le_left hx ht,
    mul_le_mul_of_nonneg_left hq hf,(abs_le.mp (radius_feasible h').2).1]

theorem press_point (hn : Near n C σ) (h : lens a b t≤C)
    (ht : center a b+radius C a b-t≤σ^2/2) :
    C-2*σ^2≤lens a b t := by
  have hv := radius_feasible h
  have h₁ := (abs_le.mp hv.2).2
  have h₂ : radius C a b≤2 := by nlinarith only [hv.1,hn.fits,sq_nonneg (spread a b)]
  rw [lens_split]
  have ha : 0≤center a b+radius C a b-t := by linarith only [h₁]
  have hb : radius C a b+(t-center a b)≤4 := by linarith only [h₁,h₂]
  nlinarith only [hv.1,ht,mul_le_mul_of_nonneg_left hb ha]

end Pressure

section TightEdges

variable {n i r : ℕ} {A B X Y : Rack} {a b c d C σ t l : ℝ}

theorem tight_ends (hn : Near n C σ) (hi : i+r=n) (h : reaches A B C l)
    (ho : ordered A B l) (hs : slots true A B≤r)
    (ht : required n i r C σ A.lo B.lo) :
    |center A.lo B.lo+radius C A.lo B.lo-top true n i|≤3*σ ∧
    |center A.lo B.lo-radius C A.lo B.lo-bottom true n i|≤3*σ := by
  have hf := fee_required hn hi h ho hs ht
  have hm := near_center hn hi h.2.1 hf ht (tab_upper hn.hn h hs hi)
  have hv := (near_pair hn h.2.1 hf).1
  unfold top bottom
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp hm,abs_le.mp hv]

theorem tight_cross (hn : Near n C σ) (he : n%2=1 ∨ σ=0)
    (hi : i+(r+1)=n) (hr : 0<r) (h : reaches A B C l)
    (ho : ordered A B l) (hs : slots true A B≤r+1)
    (ht : required n i (r+1) C σ A.lo B.lo)
    (hx : reaches X Y C t) (ho' : ordered X Y t) (hs' : slots true X Y≤r)
    (hf : lens A.lo B.lo t≤C) (hp : A.lo=X.lo ∨ B.lo=Y.lo) :
    |t-top true n i|≤4*σ ∧ C-2*σ^2≤lens A.lo B.lo t := by
  have h₁ := (tight_ends hn hi h ho hs ht).1
  have h₂ := (abs_le.mp (radius_feasible hf).2).2
  have hg : center A.lo B.lo+radius C A.lo B.lo-t≤σ^2/2 := by
    rcases he with he|he
    · have hh := tab_upper hn.hn hx hs' (show i+1+r=n by omega)
      have hw := (le_add_of_nonneg_left (fee_nonneg hn.hn i hf)).trans (fee_sum ht hh)
      exact near_overlap he (by omega) hf hx.2.1 hp hw
    have h' := next_required hn.hn hi ht hf hx.2.1 hp
    have hm := (tight_ends hn (show i+1+r=n by omega) hx ho' hs' h').2
    rw [←tile_meet] at hm
    subst σ
    linarith only [abs_le.mp h₁,abs_le.mp hm,(abs_le.mp (radius_feasible hx.2.1).2).1]
  refine ⟨?_,press_point hn hf hg⟩
  have hv : σ^2≤σ := by nlinarith only [hn.nonneg,hn.small]
  rw [abs_le]
  constructor <;> linarith only [hg,h₂,abs_le.mp h₁,hv,hn.nonneg]

end TightEdges

section SweepPressure

variable {n i r j : ℕ} {A B X Y : Rack} {C σ t l : ℝ}

def contactPoint (A B : Rack) (n j : ℕ) (C σ t : ℝ) :=
  |t-top true n j|≤4*σ ∧ ∀ a∈A.pts, ∀ b∈B.pts,C-2*σ^2≤lens a b t

theorem discount_contact (h : discounts X Y A B l) (he : l≤t)
    (hc : contactPoint X Y n j C σ t) : contactPoint A B n j C σ t := by
  refine ⟨hc.1,?_⟩
  intro a ha b hb
  obtain ⟨c,hc',d,hd,hf⟩ := h t he a ha b hb
  exact (hc.2 _ hc' _ hd).trans hf

theorem pressure_chain (hn : Near n C σ) (he : n%2=1 ∨ σ=0)
    (hi : i+r=n) (h : reaches A B C l) (ho : ordered A B l)
    (hs : slots true A B≤r) (ht : required n i r C σ A.lo B.lo)
    (hl : i≤j) (hj : j+1<n) :
    ∃ t∈Set.Icc l 1,contactPoint A B n j C σ t := by
  induction r generalizing A B i l with
  | zero => omega
  | succ r ih =>
    have hr : 0<r := by omega
    obtain ⟨X,Y,t,hx,hf,hp,hk,hw,hu,ho',hd⟩ := sweep_consecutive h ho hs hr
    rcases hl.eq_or_lt with h'|h'
    · subst j
      obtain ⟨h₀,h₁⟩ := tight_cross hn he hi hr h ho hs ht hx ho' hk hf hp
      exact ⟨t,⟨hw,hx.1⟩,h₀,fun a ha b hb => h₁.trans (ordered_min hu _ ha _ hb)⟩
    have h'':=next_required hn.hn hi ht hf hx.2.1 hp
    obtain ⟨u,hh,hg⟩ := ih (by omega) hx ho' hk h'' h'
    exact ⟨u,⟨hw.trans hh.1,hh.2⟩,discount_contact hd hh.1 hg⟩

theorem sweep_pressure (hn : Near n C σ) (he : n%2=1 ∨ σ=0)
    (h : sweeps A B C) (hs : slots true A B≤n) (hj : j+1<n) :
    ∃ t,bounded t ∧ contactPoint A B n j C σ t := by
  have hc := start_sweep h
  exact pressure_chain hn he (Nat.zero_add n) hc
    ⟨(break_range A).1,(break_range B).1⟩ hs (near_start hn hc.2.1) (Nat.zero_le j) hj

end SweepPressure

end Feedback

#print axioms Feedback.low_break
#print axioms Feedback.tail_break
#print axioms Feedback.ordered_min
#print axioms Feedback.discounts_same
#print axioms Feedback.cheaper_side
#print axioms Feedback.sweep_sides
#print axioms Feedback.sweep_consecutive
#print axioms Feedback.joins_equal
#print axioms Feedback.allot_exact
#print axioms Feedback.mass_exact
#print axioms Feedback.exact_gap
#print axioms Feedback.terminal_rebate
#print axioms Feedback.tab_upper
#print axioms Feedback.quote_floor
#print axioms Feedback.near_exact
#print axioms Feedback.near_start
#print axioms Feedback.next_required
#print axioms Feedback.fee_nonneg
#print axioms Feedback.overhead
#print axioms Feedback.fee_sum
#print axioms Feedback.denominator_large
#print axioms Feedback.near_pair
#print axioms Feedback.near_pot
#print axioms Feedback.near_center
#print axioms Feedback.fee_required
#print axioms Feedback.tension_margin
#print axioms Feedback.near_overlap
#print axioms Feedback.press_point
#print axioms Feedback.tight_ends
#print axioms Feedback.tight_cross
#print axioms Feedback.discount_contact
#print axioms Feedback.pressure_chain
#print axioms Feedback.sweep_pressure
