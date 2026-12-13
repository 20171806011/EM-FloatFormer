import TwoIntervals

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Weights

/-- n counts pairs in a nearest path. Dual uses at most n+1 labels,
mono at most n distinct active labels. -/
def denom (dual : Bool) (n : ℕ) : ℝ :=
  if dual then (n:ℝ)^2+(n%2:ℕ) else 2*(n:ℝ)^2

def swing (n i : ℕ) : ℝ := if i%2=0 then (n%2:ℕ) else -((n%2:ℕ):ℝ)

def horizontal (dual : Bool) (n i : ℕ) : ℝ :=
  if dual then (n:ℝ)-swing n i else 0

def vertical (dual : Bool) (n i : ℕ) : ℝ := 2*n-horizontal dual n i

def tension (dual : Bool) (n i : ℕ) : ℝ :=
  if dual then
    if n%2=0 then (if i%2=0 then 0 else (n:ℝ))
    else (if i%2=0 then (i:ℝ) else (n:ℝ)-i)
  else 0

def floorCost (dual : Bool) (n : ℕ) := 2/denom dual n

def contact (dual : Bool) (n : ℕ) := vertical dual n 0/denom dual n

variable {n i : ℕ} {dual : Bool}

theorem denom_pos (dual : Bool) (hn : 0<n) : 0<denom dual n := by
  unfold denom
  split <;> positivity

theorem floor_pos (dual : Bool) (hn : 0<n) : 0<floorCost dual n :=
  div_pos (by norm_num) (denom_pos dual hn)

theorem weight_squares (dual : Bool) (n i : ℕ) :
    horizontal dual n i^2+vertical dual n i^2=2*denom dual n := by
  have h : n%2=0 ∨ n%2=1 := by omega
  cases dual
  · simp only [horizontal,vertical,denom,Bool.false_eq_true,ite_false];ring
  rcases h with h|h <;>
    simp only [horizontal,vertical,denom,swing,h,ite_true] <;> split <;> push_cast <;> ring

theorem tension_start (dual : Bool) (n : ℕ) : tension dual n 0=0 := by
  simp [tension]

theorem tension_end (dual : Bool) (n : ℕ) : tension dual n n=0 := by
  unfold tension
  split_ifs <;> simp_all

theorem tension_band (dual : Bool) (hi : i≤n) :
    0≤tension dual n i ∧ tension dual n i≤(n:ℝ) := by
  have he : (i:ℝ)≤n := by exact_mod_cast hi
  unfold tension
  split_ifs <;> constructor <;> linarith only [he,Nat.cast_nonneg (α:=ℝ) i]

theorem tension_pair (dual : Bool) (n i : ℕ) :
    tension dual n i+tension dual n (i+1)=horizontal dual n i := by
  cases dual
  · simp [tension,horizontal]
  have he : n%2=0 ∨ n%2=1 := by omega
  have hi : i%2=0 ∧ (i+1)%2=1 ∨ i%2=1 ∧ (i+1)%2=0 := by omega
  rcases he with he|he <;> rcases hi with ⟨hi,hj⟩|⟨hi,hj⟩ <;>
    norm_num [tension,horizontal,swing,hi,hj,he] <;> ring

theorem swing_last (hn : i+1=n) : swing n i=swing n 0 := by
  rcases show n%2=0 ∨ n%2=1 by omega with h|h
  · simp [swing,h]
  simp [swing,show i%2=0 by omega]

theorem vertical_last (dual : Bool) (hn : i+1=n) :
    vertical dual n i=vertical dual n 0 := by
  simp only [vertical,horizontal,swing_last hn]

end Weights

section Payments

def allot (dual : Bool) (n i : ℕ) (v d : ℝ) :=
  2*(((n:ℝ)-tension dual n i)*v+tension dual n i*d)

def quoteSlot (dual : Bool) (n : ℕ) (C : ℝ) := 2+denom dual n*C

def shortfall (dual : Bool) (n : ℕ) (C q d : ℝ) :=
  C-(q^2+d^2)+(q-contact dual n)^2

variable {n i : ℕ} {dual : Bool} {v d q C : ℝ}

theorem allotted_pair (dual : Bool) (n i : ℕ) (v d : ℝ) :
    allot dual n i v d+allot dual n (i+1) v d=
      2*(horizontal dual n i*d+vertical dual n i*v) := by
  unfold allot vertical
  rw [←tension_pair]
  ring

theorem slot_squared (dual : Bool) (hn : 0<n) (i : ℕ) (v d C : ℝ) :
    2*(horizontal dual n i*d+vertical dual n i*v)+
      denom dual n*(C-(v^2+d^2)+(v-vertical dual n i/denom dual n)^2)≤
      quoteSlot dual n C := by
  have hp := denom_pos dual hn
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold quoteSlot
  field_simp
  linarith only [weight_squares dual n i,sq_nonneg (denom dual n*d-horizontal dual n i)]

theorem slot_bound (dual : Bool) (hn : 0<n) (i : ℕ) (h : v^2+d^2≤C) :
    allot dual n i v d+allot dual n (i+1) v d≤quoteSlot dual n C := by
  rw [allotted_pair]
  exact (le_add_of_nonneg_right
    (mul_nonneg (denom_pos dual hn).le (add_nonneg (sub_nonneg.mpr h) (sq_nonneg _)))).trans
    (slot_squared dual hn i v d C)

theorem slot_last (dual : Bool) (hn : 0<n) (hi : i+1=n)
    (h : v^2+d^2≤C) (hq : q≤v) :
    2*n*q+allot dual n i v d+denom dual n/2*shortfall dual n C q d≤
      quoteSlot dual n C := by
  have hv := slot_bound dual hn i h
  have hu := slot_squared dual hn i q d C
  rw [←allotted_pair] at hu
  rw [vertical_last dual hi] at hu
  rw [hi] at hv hu
  unfold allot at hv hu ⊢
  rw [tension_end] at hv hu
  unfold shortfall contact
  linarith only [hv,hu,mul_le_mul_of_nonneg_left hq (tension_band dual (show i≤n by omega)).1]

theorem transition_pay (dual : Bool) (hi : i≤n) {m m' v' d' : ℝ}
    (hv : m'-m≤v+v') (hd : dual=true → m'-m≤d+d') :
    2*n*(m'-m)≤allot dual n i v d+allot dual n i v' d' := by
  have h := tension_band dual hi
  have ht : tension dual n i*(m'-m)≤tension dual n i*(d+d') := by
    cases dual
    · simp [tension]
    exact mul_le_mul_of_nonneg_left (hd rfl) h.1
  unfold allot
  linarith only [ht,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h.2)]

end Payments

section Lens

def lens (a b t : ℝ) := ((t-a)^2+(t-b)^2)/2

def spread (a b : ℝ) := |a-b|/2

def radius (C a b : ℝ) := √(C-spread a b^2)

variable {a b c d t w C : ℝ}

theorem lens_symm (a b t : ℝ) : lens a b t=lens b a t := by unfold lens;rw [add_comm]

theorem lens_split (a b t : ℝ) :
    lens a b t=(t-center a b)^2+spread a b^2 := by
  unfold lens center spread
  rw [div_pow,sq_abs]
  ring

theorem radius_feasible (h : lens a b t≤C) :
    radius C a b^2+spread a b^2=C ∧ |t-center a b|≤radius C a b := by
  rw [lens_split] at h
  have hh : (t-center a b)^2≤C-spread a b^2 := by linarith only [h]
  have hs := Real.sq_sqrt ((sq_nonneg _).trans hh)
  refine ⟨by unfold radius;linarith only [hs],?_⟩
  exact (sq_le_sq.mp (hh.trans_eq hs.symm)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))

theorem lens_overlap (h : lens a b t≤C) (h' : lens c d t≤C) :
    center c d-center a b≤radius C a b+radius C c d := by
  linarith only [(abs_le.mp (radius_feasible h).2).2,(abs_le.mp (radius_feasible h').2).1]

theorem lens_pivot (h : a=c ∨ b=d) :
    center c d-center a b≤spread a b+spread c d := by
  unfold center spread
  rcases h with rfl|rfl
  · linarith only [le_abs_self (a-b),neg_le_abs (a-d)]
  linarith only [neg_le_abs (a-b),le_abs_self (c-b)]

theorem set_left {l u : ℝ} (h : l≤u) (hh : t≤center l u) :
    (t-l)^2≤(t-u)^2 := by
  unfold center at hh
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤l+u-2*t by linarith only [hh])]

theorem set_right {l u : ℝ} (h : l≤u) (hh : center l u≤t) :
    (t-u)^2≤(t-l)^2 := by
  unfold center at hh
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤2*t-l-u by linarith only [hh])]

theorem support_sq (ha : a≤b) (hb : b≤1) (t : ℝ) :
    (1-b)^2-2*(1-b)*(1-t)≤(t-a)^2 := by
  nlinarith only [sq_nonneg (t-a-(1-b)),mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem support_lens (ha : a≤c) (hc : c≤1) (hb : b≤d) (hd : d≤1) (t : ℝ) :
    lens c d 1-2*(1-center c d)*(1-t)≤lens a b t := by
  unfold lens center
  linarith only [support_sq ha hc t,support_sq hb hd t]

end Lens

section FocusSet

structure Rack where
  pts : Finset ℝ
  live : pts.Nonempty
  safe : ∀ a∈pts,bounded a

def Rack.lo (A : Rack) := A.pts.min' A.live

def Rack.hi (A : Rack) := A.pts.max' A.live

def Rack.size (A : Rack) := A.pts.card

def Rack.breakAt (A : Rack) :=
  if h : (A.pts.erase A.lo).Nonempty then
    center A.lo ((A.pts.erase A.lo).min' h)
  else 1

variable {A B : Rack} {a t : ℝ}

theorem lo_in (A : Rack) : A.lo∈A.pts := Finset.min'_mem _ _

theorem hi_in (A : Rack) : A.hi∈A.pts := Finset.max'_mem _ _

theorem lo_le (h : a∈A.pts) : A.lo≤a := Finset.min'_le _ _ h

theorem le_hi (h : a∈A.pts) : a≤A.hi := Finset.le_max' _ _ h

theorem size_pos (A : Rack) : 0<A.size := Finset.card_pos.mpr A.live

theorem rack_single (h : A.size=1) : A.lo=A.hi :=
  Finset.card_le_one.mp h.le _ (lo_in A) _ (hi_in A)

theorem remain_iff : (A.pts.erase A.lo).Nonempty ↔ 1<A.size := by
  rw [←Finset.card_pos,Finset.card_erase_of_mem (lo_in A),Rack.size]
  omega

theorem break_range (A : Rack) : bounded A.breakAt := by
  unfold Rack.breakAt
  split
  · refine center_bounded (A.safe _ (lo_in A)) (A.safe _ ?_)
    exact Finset.mem_of_mem_erase (Finset.min'_mem _ _)
  norm_num [bounded]

theorem break_end (h : A.size=1) : A.breakAt=1 := by
  simp [Rack.breakAt,remain_iff,h]

theorem low_best (h : a∈A.pts) (ht : t≤A.breakAt) :
    (t-A.lo)^2≤(t-a)^2 := by
  by_cases ha : a=A.lo
  · rw [ha]
  have he := Finset.mem_erase.mpr ⟨ha,h⟩
  have hn : (A.pts.erase A.lo).Nonempty := ⟨a,he⟩
  rw [Rack.breakAt,dite_eq_left hn] at ht
  apply set_left (lo_le h)
  refine ht.trans ?_
  unfold center
  linarith only [Finset.min'_le _ _ he]

def tailRack (A : Rack) (h : 1<A.size) : Rack where
  pts := A.pts.erase A.lo
  live := remain_iff.mpr h
  safe x hx := A.safe x (Finset.mem_of_mem_erase hx)

theorem tail_size (h : 1<A.size) : (tailRack A h).size+1=A.size := by
  unfold Rack.size tailRack
  simp only [Finset.card_erase_of_mem (lo_in A)]
  have hp := size_pos A
  unfold Rack.size at hp
  omega

theorem tail_hi (h : 1<A.size) : (tailRack A h).hi=A.hi := by
  have hh : A.hi≠A.lo := by
    intro h'
    have ht : A.size≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      linarith only [lo_le ha,lo_le hb,le_hi ha,le_hi hb,h']
    omega
  exact le_antisymm (le_hi (Finset.mem_of_mem_erase (hi_in (tailRack A h))))
    (le_hi (A:=tailRack A h) (Finset.mem_erase.mpr ⟨hh,hi_in A⟩))

theorem tail_best (h : 1<A.size) (ht : A.breakAt≤t) :
    (t-(tailRack A h).lo)^2≤(t-A.lo)^2 := by
  apply set_right (lo_le (A:=A) (Finset.mem_of_mem_erase (lo_in (tailRack A h))))
  rw [Rack.breakAt,dite_eq_left (remain_iff.mpr h)] at ht
  exact ht

theorem tail_replaces (h : 1<A.size) (ht : A.breakAt≤t) (ha : a∈A.pts) :
    ∃ b∈(tailRack A h).pts,(t-b)^2≤(t-a)^2 := by
  by_cases he : a=A.lo
  · subst a
    exact ⟨_,lo_in _,tail_best h ht⟩
  exact ⟨a,Finset.mem_erase.mpr ⟨he,ha⟩,le_rfl⟩

end FocusSet

section Sweep

def reaches (A B : Rack) (C l : ℝ) :=
  l≤1 ∧ lens A.lo B.lo l≤C ∧
  ∀ t∈Set.Icc l 1,∃ a∈A.pts,∃ b∈B.pts,lens a b t≤C

def sweeps (A B : Rack) (C : ℝ) :=
  ∀ t,bounded t → ∃ a∈A.pts,∃ b∈B.pts,lens a b t≤C

def slots (dual : Bool) (A B : Rack) : ℕ :=
  if dual then A.size+B.size-1 else A.size

variable {A B : Rack} {a b t C l : ℝ} {dual : Bool}

theorem lens_mono {p q : ℝ} (hp : (t-p)^2≤(t-a)^2) (hq : (t-q)^2≤(t-b)^2)
    (h : lens a b t≤C) : lens p q t≤C := by
  unfold lens at *
  linarith only [hp,hq,h]

theorem start_sweep (h : sweeps A B C) : reaches A B C (-1) := by
  obtain ⟨a,ha,b,hb,hh⟩ := h (-1) (by norm_num [bounded])
  exact ⟨by norm_num,lens_mono (low_best ha (break_range A).1)
    (low_best hb (break_range B).1) hh,h⟩

theorem top_fits (h : reaches A B C l) : lens A.hi B.hi 1≤C := by
  obtain ⟨a,ha,b,hb,hh⟩ := h.2.2 1 ⟨h.1,le_rfl⟩
  exact lens_mono (set_right (le_hi ha) (center_bounded (A.safe _ ha) (A.safe _ (hi_in A))).2)
    (set_right (le_hi hb) (center_bounded (B.safe _ hb) (B.safe _ (hi_in B))).2) hh

theorem sweep_flip (h : reaches A B C l) : reaches B A C l := by
  refine ⟨h.1,(lens_symm _ _ _).trans_le h.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,b,hb,hh⟩ := h.2.2 t ht
  exact ⟨b,hb,a,ha,(lens_symm _ _ _).trans_le hh⟩

theorem pivot_fit (h : reaches A B C l) (hd : A.breakAt≤B.breakAt) :
    lens A.lo B.lo (max l A.breakAt)≤C := by
  rcases le_total A.breakAt l with he|he
  · rw [max_eq_left he]
    exact h.2.1
  rw [max_eq_right he]
  obtain ⟨a,ha,b,hb,hh⟩ := h.2.2 A.breakAt ⟨he,(break_range A).2⟩
  exact lens_mono (low_best ha le_rfl) (low_best hb hd) hh

theorem first_sweep (h : reaches A B C l) (hd : A.breakAt≤B.breakAt) (ha : 1<A.size) :
    reaches (tailRack A ha) B C (max l A.breakAt) := by
  refine ⟨max_le h.1 (break_range A).2,lens_mono (tail_best ha (le_max_right _ _))
    le_rfl (pivot_fit h hd),?_⟩
  intro t ht
  obtain ⟨a,ha',b,hb,hh⟩ := h.2.2 t ⟨(le_max_left _ _).trans ht.1,ht.2⟩
  obtain ⟨p,hp,he⟩ := tail_replaces ha ((le_max_right _ _).trans ht.1) ha'
  exact ⟨p,hp,b,hb,lens_mono he le_rfl hh⟩

theorem mono_sweep (h : reaches A A C l) (ha : 1<A.size) :
    reaches (tailRack A ha) (tailRack A ha) C (max l A.breakAt) := by
  refine ⟨max_le h.1 (break_range A).2,lens_mono (tail_best ha (le_max_right _ _))
    (tail_best ha (le_max_right _ _)) (pivot_fit h le_rfl),?_⟩
  intro t ht
  obtain ⟨a,ha',b,hb,hh⟩ := h.2.2 t ⟨(le_max_left _ _).trans ht.1,ht.2⟩
  obtain ⟨p,hp,he⟩ := tail_replaces ha ((le_max_right _ _).trans ht.1) ha'
  obtain ⟨q,hq,hf⟩ := tail_replaces ha ((le_max_right _ _).trans ht.1) hb
  exact ⟨p,hp,q,hq,lens_mono he hf hh⟩

end Sweep

section Advance

variable {A B : Rack} {C l : ℝ} {dual : Bool}

theorem slots_nonempty (dual : Bool) (A B : Rack) : 1≤slots dual A B := by
  have hA := size_pos A
  have hB := size_pos B
  unfold slots
  split <;> omega

theorem stop_one (hAB : dual=false → A=B) (hs : slots dual A B=1) :
    A.lo=A.hi ∧ B.lo=B.hi := by
  have hA := size_pos A
  have hB := size_pos B
  cases dual
  · have h := hAB rfl
    rw [←h]
    exact ⟨rack_single hs,rack_single hs⟩
  simp only [slots,ite_true] at hs
  exact ⟨rack_single (by omega),rack_single (by omega)⟩

theorem pick_break (h : 1<slots true A B) :
    (1<A.size ∧ A.breakAt≤B.breakAt) ∨ (1<B.size ∧ B.breakAt≤A.breakAt) := by
  simp only [slots,ite_true] at h
  have hA := size_pos A
  have hB := size_pos B
  by_cases he : A.size=1
  · exact Or.inr ⟨by omega,(break_end he).symm ▸ (break_range B).2⟩
  by_cases hf : B.size=1
  · exact Or.inl ⟨by omega,(break_end hf).symm ▸ (break_range A).2⟩
  exact (le_total A.breakAt B.breakAt).imp (fun ha => ⟨by omega,ha⟩)
    (fun hb => ⟨by omega,hb⟩)

theorem advance (h : reaches A B C l) (hAB : dual=false → A=B) (hs : 1<slots dual A B) :
    ∃ (X Y : Rack) (t : ℝ),reaches X Y C t ∧ lens A.lo B.lo t≤C ∧
      (dual=false → X=Y) ∧ (dual=true → A.lo=X.lo ∨ B.lo=Y.lo) ∧
      X.hi=A.hi ∧ Y.hi=B.hi ∧ slots dual X Y+1=slots dual A B := by
  cases dual
  · have hE := hAB rfl
    subst B
    have hA : 1<A.size := hs
    exact ⟨_,_,_,mono_sweep h hA,pivot_fit h le_rfl,fun _ => rfl,
      fun ht => (Bool.false_ne_true ht).elim,tail_hi hA,tail_hi hA,tail_size hA⟩
  rcases pick_break hs with ⟨ha,hd⟩|⟨hb,hd⟩
  · refine ⟨_,_,_,first_sweep h hd ha,pivot_fit h hd,fun hf => (Bool.false_ne_true hf.symm).elim,
      fun _ => Or.inr rfl,tail_hi ha,rfl,?_⟩
    have ht := tail_size ha
    have hz := size_pos B
    simp only [slots,ite_true]
    omega
  refine ⟨_,_,_,sweep_flip (first_sweep (sweep_flip h) hd hb),
    (lens_symm _ _ _).trans_le (pivot_fit (sweep_flip h) hd),
    fun hf => (Bool.false_ne_true hf.symm).elim,fun _ => Or.inl rfl,rfl,tail_hi hb,?_⟩
  have ht := tail_size hb
  have hz := size_pos A
  simp only [slots,ite_true]
  omega

end Advance

section SweepPayment

def rebate (dual : Bool) (n : ℕ) (C a b : ℝ) :=
  denom dual n/2*shortfall dual n C (1-center a b) (spread a b)

def tab (dual : Bool) (n i : ℕ) (C a b : ℝ) :=
  2*n*(1-center a b)+allot dual n i (radius C a b) (spread a b)

variable {A B : Rack} {C l a b c d t : ℝ} {dual : Bool} {i n : ℕ}

theorem tab_swap (hn : 0<n) (hi : i+1≤n) (h : lens a b t≤C)
    (h' : lens c d t≤C) (hf : dual=true → a=c ∨ b=d) :
    tab dual n i C a b≤quoteSlot dual n C+tab dual n (i+1) C c d := by
  have hv := slot_bound dual hn i (radius_feasible h).1.le
  have hu := transition_pay dual hi (lens_overlap h h') (fun h => lens_pivot (hf h))
  unfold tab
  linarith only [hv,hu]

theorem tab_stop (dual : Bool) (hn : 0<n) (hi : i+1=n) (h : lens a b 1≤C) :
    tab dual n i C a b+rebate dual n C a b≤quoteSlot dual n C :=
  slot_last dual hn hi (radius_feasible h).1.le ((le_abs_self _).trans (radius_feasible h).2)

theorem tab_start (dual : Bool) (n : ℕ) (h : lens a b (-1)≤C) :
    4*n≤tab dual n 0 C a b := by
  have hl := (abs_le.mp (radius_feasible h).2).1
  rw [tab,allot,tension_start]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

theorem chain_pays (hn : 0<n) (r : ℕ) (h : reaches A B C l) (hAB : dual=false → A=B)
    (hs : slots dual A B≤r) (hi : i+r=n) :
    tab dual n i C A.lo B.lo+rebate dual n C A.hi B.hi≤(r:ℝ)*quoteSlot dual n C := by
  induction r generalizing A B i l with
  | zero =>
    have he := slots_nonempty dual A B
    omega
  | succ r ih =>
    have hi' : i+1≤n := by omega
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases hz : r=0
    · subst r
      rw [Nat.cast_zero,zero_mul,zero_add]
      obtain ⟨hA,hB⟩ := stop_one hAB (le_antisymm hs (slots_nonempty dual A B))
      rw [hA,hB]
      exact tab_stop dual hn hi (top_fits h)
    by_cases ht : slots dual A B≤r
    · have hh := ih h hAB ht (show i+1+r=n by omega)
      have hw := tab_swap hn hi' h.2.1 h.2.1 (dual:=dual) (fun _ => Or.inl rfl)
      linarith only [hh,hw]
    obtain ⟨X,Y,t,hg,hf,hd,hp,ha,hb,he⟩ := advance h hAB (by omega)
    have hh := ih hg hd (by omega) (show i+1+r=n by omega)
    rw [ha,hb] at hh
    linarith only [hh,tab_swap hn hi' hf hg.2.1 hp]

end SweepPayment

section CoverLower

variable {A B : Rack} {C t : ℝ} {dual : Bool} {n : ℕ}

theorem cover_shortfall (hn : 0<n) (h : sweeps A B C) (hAB : dual=false → A=B)
    (hs : slots dual A B≤n) :
    C-lens A.hi B.hi 1+((1-center A.hi B.hi)-contact dual n)^2≤
      2*n*(C-floorCost dual n) := by
  have hr := start_sweep h
  have hc := chain_pays hn n hr hAB hs (Nat.zero_add n)
  have ht := tab_start dual n hr.2.1
  have hd := denom_pos dual hn
  rw [rebate,shortfall,quoteSlot] at hc
  rw [lens_split]
  apply (mul_le_mul_iff_right₀ hd).mp
  have hf : denom dual n*floorCost dual n=2 := by
    rw [floorCost,mul_div_cancel₀ _ hd.ne']
  linarith only [hc,ht,congrArg (fun b : ℝ => (n:ℝ)*b) hf]

theorem cover_floor (hn : 0<n) (h : sweeps A B C) (hAB : dual=false → A=B)
    (hs : slots dual A B≤n) : floorCost dual n≤C := by
  by_contra! he
  have h₁ := mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<2*n) (sub_neg.mpr he)
  exact h₁.not_ge ((add_nonneg (sub_nonneg.mpr (top_fits (start_sweep h))) (sq_nonneg _)).trans
    (cover_shortfall hn h hAB hs))

theorem cover_contact (hn : 0<n) (h : sweeps A B C) (hAB : dual=false → A=B)
    (hs : slots dual A B≤n) :
    floorCost dual n-2*n*(C-floorCost dual n)≤lens A.hi B.hi 1 ∧
    ((1-center A.hi B.hi)-contact dual n)^2≤2*n*(C-floorCost dual n) := by
  have hh := cover_shortfall hn h hAB hs
  exact ⟨by linarith only [hh,cover_floor hn h hAB hs,
    sq_nonneg ((1-center A.hi B.hi)-contact dual n)],
    by linarith only [hh,top_fits (start_sweep h)]⟩

theorem cover_support (hn : 0<n) (h : sweeps A B C) (hAB : dual=false → A=B)
    (hs : slots dual A B≤n) {a b : ℝ} (ha : a∈A.pts) (hb : b∈B.pts) (ht : t≤1)
    {v : ℝ} (hv : 1-center A.hi B.hi≤v) :
    floorCost dual n-2*n*(C-floorCost dual n)-2*v*(1-t)≤lens a b t := by
  have hh := support_lens (le_hi ha) (A.safe _ (hi_in A)).2
    (le_hi hb) (B.safe _ (hi_in B)).2 t
  linarith only [hh,(cover_contact hn h hAB hs).1,
    mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr ht)]

end CoverLower

end Feedback

#print axioms Feedback.denom_pos
#print axioms Feedback.floor_pos
#print axioms Feedback.weight_squares
#print axioms Feedback.tension_start
#print axioms Feedback.tension_end
#print axioms Feedback.tension_band
#print axioms Feedback.tension_pair
#print axioms Feedback.swing_last
#print axioms Feedback.vertical_last
#print axioms Feedback.allotted_pair
#print axioms Feedback.slot_squared
#print axioms Feedback.slot_bound
#print axioms Feedback.slot_last
#print axioms Feedback.transition_pay
#print axioms Feedback.lens_symm
#print axioms Feedback.lens_split
#print axioms Feedback.radius_feasible
#print axioms Feedback.lens_overlap
#print axioms Feedback.lens_pivot
#print axioms Feedback.set_left
#print axioms Feedback.set_right
#print axioms Feedback.support_sq
#print axioms Feedback.support_lens
#print axioms Feedback.lo_in
#print axioms Feedback.hi_in
#print axioms Feedback.lo_le
#print axioms Feedback.le_hi
#print axioms Feedback.size_pos
#print axioms Feedback.rack_single
#print axioms Feedback.remain_iff
#print axioms Feedback.break_range
#print axioms Feedback.break_end
#print axioms Feedback.low_best
#print axioms Feedback.tail_size
#print axioms Feedback.tail_hi
#print axioms Feedback.tail_best
#print axioms Feedback.tail_replaces
#print axioms Feedback.lens_mono
#print axioms Feedback.start_sweep
#print axioms Feedback.top_fits
#print axioms Feedback.sweep_flip
#print axioms Feedback.pivot_fit
#print axioms Feedback.first_sweep
#print axioms Feedback.mono_sweep
#print axioms Feedback.slots_nonempty
#print axioms Feedback.stop_one
#print axioms Feedback.pick_break
#print axioms Feedback.advance
#print axioms Feedback.tab_swap
#print axioms Feedback.tab_stop
#print axioms Feedback.tab_start
#print axioms Feedback.chain_pays
#print axioms Feedback.cover_shortfall
#print axioms Feedback.cover_floor
#print axioms Feedback.cover_contact
#print axioms Feedback.cover_support
