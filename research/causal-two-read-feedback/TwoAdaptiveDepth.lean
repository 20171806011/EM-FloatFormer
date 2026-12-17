import TwoAnchorPrice

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section PrefixIndex

variable {k n m : ℕ} {x y : Action}

def prefixIndex (x : Action) (n : ℕ) := ⌊(2:ℝ)^n*x.val⌋

theorem prefix_in (hx : x.val<1) (n : ℕ) :
    0≤prefixIndex x n ∧ prefixIndex x n<(2:ℤ)^n := by
  rw [prefixIndex,Int.floor_nonneg,Int.floor_lt]
  push_cast
  exact ⟨mul_nonneg (by positivity) x.property.1,mul_lt_of_lt_one_right (by positivity) hx⟩

theorem mod_unique (hx : x.val<1) (hy : y.val<1)
    (h : prefixIndex x n≡prefixIndex y n [ZMOD (2:ℤ)^n]) :
    prefixIndex x n=prefixIndex y n := by
  have hh : prefixIndex x n%2^n=prefixIndex y n%2^n := h
  rwa [Int.emod_eq_of_lt (prefix_in hx n).1 (prefix_in hx n).2,
    Int.emod_eq_of_lt (prefix_in hy n).1 (prefix_in hy n).2] at hh

theorem prefix_parent (x : Action) (n : ℕ) :
    2*prefixIndex x n≤prefixIndex x (n+1) ∧ prefixIndex x (n+1)<2*prefixIndex x n+2 := by
  rw [prefixIndex,prefixIndex,Int.le_floor,Int.floor_lt,pow_succ]
  push_cast
  exact ⟨by linarith only [Int.floor_le ((2:ℝ)^n*x.val)],
    by linarith only [Int.lt_floor_add_one ((2:ℝ)^n*x.val)]⟩

theorem prefix_shorten (h : prefixIndex x n=prefixIndex y n) (hm : m≤n) :
    prefixIndex x m=prefixIndex y m := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hm] using h
  | succ n ih =>
    by_cases hl : m=n+1
    · rwa [hl]
    have ha := prefix_parent x n
    have hb := prefix_parent y n
    exact ih (by omega) (by omega)

theorem prefix_close (h : prefixIndex x n=prefixIndex y n) :
    |x.val-y.val|<pix n := by
  have hh := Int.floor_eq_iff.mp h
  unfold prefixIndex at hh
  have he := Int.floor_le ((2:ℝ)^n*y.val)
  have hu := Int.lt_floor_add_one ((2:ℝ)^n*y.val)
  rw [pix,lt_div_iff₀ (by positivity),←abs_of_pos (by positivity : (0:ℝ)<2^n),←abs_mul,abs_lt]
  constructor <;> linarith only [hh,he,hu]

theorem prefix_neighbor (h : |x.val-y.val|≤pix n) :
    -1≤prefixIndex x n-prefixIndex y n ∧ prefixIndex x n-prefixIndex y n≤1 := by
  rw [pix,le_div_iff₀ (by positivity),←abs_of_pos (by positivity : (0:ℝ)<2^n),←abs_mul,abs_le] at h
  have hl : -2<(prefixIndex x n:ℝ)-(prefixIndex y n:ℝ) ∧
      (prefixIndex x n:ℝ)-(prefixIndex y n:ℝ)<2 := by
    unfold prefixIndex
    constructor <;> linarith only [h,Int.floor_le ((2:ℝ)^n*y.val),
      Int.floor_le ((2:ℝ)^n*x.val),Int.lt_floor_add_one ((2:ℝ)^n*x.val),
      Int.lt_floor_add_one ((2:ℝ)^n*y.val)]
  have he : -2<prefixIndex x n-prefixIndex y n ∧ prefixIndex x n-prefixIndex y n<2 := by
    exact_mod_cast hl
  omega

theorem advance_index (x : Action) (n : ℕ) (a : Bool) :
    prefixIndex (pushDigit x a) (n+1)=prefixIndex x n+2^n*(if a then 1 else 0) := by
  unfold prefixIndex pushDigit step
  rw [pow_succ]
  have hh : (2:ℝ)^n*2*((x.val+if a then 1 else 0)/2)=
      2^n*x.val+((2^n*(if a then 1 else 0):ℤ) : ℝ) := by
    cases a <;> norm_num <;> ring
  rw [hh,Int.floor_add_intCast]

end PrefixIndex

section Cue

variable {k n m : ℕ} {x y : Action}

/-- A comparison with a suffix of a dyadic address of a contact point
or one of its two neighbors. A digit update can increase depth by at most one. -/
abbrev Cue (k : ℕ) :=
  (n : Fin (2*k+1)) × Fin (2*k-n.val+1) × Option Bool × Option Bool

def cueDepth (c : Cue k) := c.1.val

def cueShift : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

def cueCode (c : Cue k) :=
  prefixIndex (contactPin c.2.2.1) (cueDepth c+c.2.1.val)+cueShift c.2.2.2

def fires (x : Action) (c : Cue k) :=
  prefixIndex x (cueDepth c) ≡ cueCode c [ZMOD (2:ℤ)^(cueDepth c)]

def cues (k : ℕ) (x : Action) := Finset.univ.filter (fun c : Cue k =>
  decide (prefixIndex x (cueDepth c) ≡ cueCode c [ZMOD (2:ℤ)^(cueDepth c)]))

theorem cue_mem {c : Cue k} : c∈cues k x ↔ fires x c := by
  simp [cues,fires]

theorem cue_limit (c : Cue k) : cueDepth c≤2*k := Nat.le_of_lt_succ c.1.isLt

theorem cue_zero (k : ℕ) (x : Action) : (cues k x).Nonempty := by
  let c : Cue k := ⟨⟨0,by omega⟩,⟨0,by omega⟩,none,none⟩
  have he : cueDepth c=0 := rfl
  refine ⟨c,cue_mem.mpr ?_⟩
  rw [fires,he,Int.modEq_iff_dvd,pow_zero]
  exact one_dvd _

def largestCue (s : Finset (Cue k)) (hs : s.Nonempty) :=
  Classical.choose (Finset.exists_max_image s cueDepth hs)

def selected (k : ℕ) (x : Action) := largestCue (cues k x) (cue_zero k x)

theorem cue_choice (k : ℕ) (x : Action) :
    selected k x∈cues k x ∧ ∀ c∈cues k x,cueDepth c≤cueDepth (selected k x) :=
  Classical.choose_spec (Finset.exists_max_image (cues k x) cueDepth (cue_zero k x))

theorem cue_same (h : cues k x=cues k y) : selected k x=selected k y := by
  unfold selected
  exact congrArg (fun s : {s : Finset (Cue k) // s.Nonempty} => largestCue s.val s.property)
    (Subtype.ext h : (⟨_,cue_zero k x⟩ : {s : Finset (Cue k) // s.Nonempty})=⟨_,cue_zero k y⟩)

theorem cue_hit (hk : n≤2*k) (i : Option Bool) (h : |x.val-(contactPin i).val|≤pix n) :
    n≤cueDepth (selected k x) := by
  let z := prefixIndex x n-prefixIndex (contactPin i) n
  obtain ⟨j,hj⟩ : ∃ j,cueShift j=z := by
    obtain ⟨ha,hb⟩ := prefix_neighbor h
    unfold z
    have he : prefixIndex x n-prefixIndex (contactPin i) n= -1 ∨
        prefixIndex x n-prefixIndex (contactPin i) n=0 ∨
        prefixIndex x n-prefixIndex (contactPin i) n=1 := by omega
    rcases he with he|he|he
    · exact ⟨some false,he.symm⟩
    · exact ⟨none,he.symm⟩
    exact ⟨some true,he.symm⟩
  let c : Cue k := ⟨⟨n,by omega⟩,⟨0,by omega⟩,i,j⟩
  apply (cue_choice k x).2 c
  apply cue_mem.mpr
  change prefixIndex x n≡prefixIndex (contactPin i) (n+0)+cueShift j [ZMOD (2:ℤ)^n]
  rw [hj,Nat.add_zero,show prefixIndex (contactPin i) n+z=prefixIndex x n by unfold z;ring]

end Cue

section AdvanceCue

variable {k n m : ℕ} {x y : Action}

theorem cue_first (hx : x.val<1) (hy : y.val<1) (h : selected k x=selected k y) :
    prefixIndex x (cueDepth (selected k x))=prefixIndex y (cueDepth (selected k x)) := by
  have hh := cue_mem.mp (cue_choice k y).1
  rw [←h] at hh
  exact mod_unique hx hy ((cue_mem.mp (cue_choice k x).1).trans hh.symm)

theorem fires_previous {c : Cue k} (hn : cueDepth c=n+1) {a : Bool}
    (h : fires (pushDigit x a) c) : n≤cueDepth (selected k x) := by
  have hk := cue_limit c
  have hb : c.2.1.val<2*k-cueDepth c+1 := c.2.1.isLt
  let p : Cue k :=
    ⟨⟨n,by omega⟩,⟨c.2.1.val+1,show c.2.1.val+1<2*k-n+1 by omega⟩,c.2.2⟩
  have hh : cueCode p=cueCode c := by
    change prefixIndex (contactPin c.2.2.1) (n+(c.2.1.val+1))+_=
      prefixIndex (contactPin c.2.2.1) (cueDepth c+c.2.1.val)+_
    rw [show n+(c.2.1.val+1)=cueDepth c+c.2.1.val by omega]
  apply (cue_choice k x).2 p
  apply cue_mem.mpr
  rw [fires,show cueDepth p=n from rfl,hh]
  rw [fires,hn,advance_index] at h
  exact Int.modEq_add_fac_self.symm.trans
    (h.of_dvd (pow_dvd_pow (2:ℤ) (Nat.le_succ n)))

theorem cue_grows (k : ℕ) (x : Action) (a : Bool) :
    cueDepth (selected k (pushDigit x a))≤cueDepth (selected k x)+1 := by
  cases hn : cueDepth (selected k (pushDigit x a)) with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.succ_le_succ (fires_previous hn (cue_mem.mp (cue_choice k _).1))

theorem next_hit (hx : x.val<1) (hy : y.val<1) (h : selected k x=selected k y)
    {c : Cue k} {a : Bool} (hf : fires (pushDigit x a) c) :
    fires (pushDigit y a) c := by
  cases hn : cueDepth c with
  | zero =>
    rw [fires,hn,Int.modEq_iff_dvd,pow_zero]
    exact one_dvd _
  | succ n =>
    have he := prefix_shorten (cue_first hx hy h) (fires_previous hn hf)
    rw [fires,hn,advance_index,he] at hf
    rwa [fires,hn,advance_index]

theorem selected_stable (hx : x.val<1) (hy : y.val<1) (h : selected k x=selected k y)
    (a : Bool) : selected k (pushDigit x a)=selected k (pushDigit y a) := by
  apply cue_same
  ext c
  rw [cue_mem,cue_mem]
  exact ⟨next_hit hx hy h,next_hit hy hx h.symm⟩

end AdvanceCue

section CueFee

variable {k n m : ℕ} {x y : Action}

def cueLevel (c : Cue k) := cueDepth c/2+8

theorem pix_squared (k : ℕ) : pix (2*k)=pix k^2 := by
  unfold pix
  rw [Nat.mul_comm,pow_mul,div_pow,one_pow]

theorem depth_cover {c : Cue k} (h : selected k x=c)
    (hc : cueDepth c<2*k) : pix (cueDepth c+1)≤contactGap x := by
  rw [distances]
  intro i
  by_contra! hh
  have ha := cue_hit (Nat.succ_le_of_lt hc) i hh.le
  rw [h] at ha
  omega

theorem depth_sign (hx : x.val<1) (hy : y.val<1) (h : selected k x=selected k y) :
    sideCorrect k x (sideOf y) := by
  have he := prefix_close (cue_first hx hy h)
  by_cases hs : sideOf y=sideOf x
  · exact Or.inl hs
  have hu : |x.val-y.val|=|x.val-crossReal|+|y.val-crossReal| := by
    unfold sideOf at hs
    by_cases h₁ : crossReal≤x.val
    · have h₂ : y.val<crossReal := lt_of_not_ge (fun h' =>
        hs ((decide_eq_true h').trans (decide_eq_true h₁).symm))
      rw [abs_of_nonneg (sub_nonneg.mpr (h₂.le.trans h₁)),
        abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂.le)]
      ring
    have h₂ : crossReal≤y.val := le_of_not_gt (fun h' =>
      hs ((decide_eq_false (not_le.mpr h')).trans (decide_eq_false h₁).symm))
    have h₃ := le_of_not_ge h₁
    rw [abs_of_nonpos (sub_nonpos.mpr (h₃.trans h₂)),abs_of_nonpos (sub_nonpos.mpr h₃),
      abs_of_nonneg (sub_nonneg.mpr h₂)]
    ring
  rcases (cue_limit (selected k x)).eq_or_lt with hh|hh
  · rw [hh] at he
    exact Or.inr (by linarith only [hu,he,abs_nonneg (y.val-crossReal)])
  have ha := (distances _ _).mp (depth_cover rfl hh) none
  have hb := (distances _ _).mp (depth_cover h.symm hh) none
  have hz := pix_shift 1 (cueDepth (selected k x))
  rw [add_comm 1,pow_one] at hz
  change _≤ |x.val-crossReal| at ha
  change _≤ |y.val-crossReal| at hb
  exfalso
  linarith only [ha,hb,hz,hu,he]

theorem cue_slack {c : Cue k} (h : selected k x=c) :
    12*pix (cueLevel c)^2≤contactGap x/80+pix (2*k) := by
  rw [←pix_squared]
  let j := cueDepth c/2
  have hh : pix (2*(j+1))=16384*pix (2*cueLevel c) := by
    have he := pix_shift 14 (2*(j+1))
    rw [show 14+2*(j+1)=2*cueLevel c by unfold cueLevel j;omega] at he
    norm_num at he
    exact he.symm
  rcases (cue_limit c).eq_or_lt with ha|ha
  · have hb := pix_shift 16 (2*k)
    rw [show 16+2*k=2*cueLevel c by unfold cueLevel;omega] at hb
    norm_num at hb
    linarith only [hb,pix_pos (2*cueLevel c),contactGap_pos x]
  have hb := pix_le (show cueDepth c+1≤2*(j+1) by unfold j;omega)
  linarith only [hh,hb,depth_cover h ha,pix_pos (2*cueLevel c),pix_pos (2*k)]

end CueFee

section CueTable

open Classical

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {c u : Cue k}

def cuePoint (c : Cue k) : Action :=
  if h : ∃ x : Action,x.val<1 ∧ selected k x=c then Classical.choose h else zeroCoordinate

def cueUpdate (c : Cue k) (a : Bool) :=
  let b := selected k (pushDigit (cuePoint c) a)
  if cueLevel b≤cueLevel c+1 then b else c

theorem level_limit (c : Cue k) : cueLevel c≤k+8 := by
  unfold cueLevel
  have hh := cue_limit c
  omega

theorem cue_point {x : Action} (hx : x.val<1) (h : selected k x=c) :
    (cuePoint c).val<1 ∧ selected k (cuePoint c)=c := by
  have hs : ∃ y : Action,y.val<1 ∧ selected k y=c := ⟨x,hx,h⟩
  rw [cuePoint,dite_eq_left hs]
  exact Classical.choose_spec hs

theorem update_level (c : Cue k) (a : Bool) : cueLevel (cueUpdate c a)≤cueLevel c+1 := by
  unfold cueUpdate
  dsimp only
  split
  · assumption
  omega

theorem update_match {x : Action} (hx : x.val<1) (h : selected k x=c) (a : Bool) :
    selected k (pushDigit x a)=cueUpdate c a := by
  obtain ⟨hr,hh⟩ := cue_point hx h
  have he : cueLevel (selected k (pushDigit (cuePoint c) a))≤cueLevel c+1 := by
    have hu := cue_grows k (cuePoint c) a
    rw [hh] at hu
    unfold cueLevel
    omega
  unfold cueUpdate
  rw [ite_eq_left he]
  exact selected_stable hx hr (h.trans hh.symm) a

theorem cue_side {x : Action} (hx : x.val<1) (h : selected k x=c) :
    sideCorrect k x (sideOf (cuePoint c)) :=
  depth_sign hx (cue_point hx h).1 (h.trans (cue_point hx h).2.symm)

theorem gain_mono (g : Action) {n m : ℕ} (h : n≤m) : signalDepth g n≤signalDepth g m :=
  Nat.find_min' (enough_exists g n) ((depth_close g m).trans (pix_le h))

theorem gain_add (g : Action) (m : ℕ) : signalDepth g (m+1)≤signalDepth g m+1 := by
  apply Nat.find_min' (enough_exists g (m+1))
  have hh (a : ℕ) : pix (a+1)=pix a/2 := by unfold pix;rw [pow_succ];ring
  unfold enough
  rw [hh,hh]
  linarith only [depth_close g m]

def adaptive (q : Action) (c : Cue k) (online : Bool) (i : ℕ) :=
  min (keep online (signalDepth q (k+8)) i) (signalDepth q (cueLevel c))

theorem adaptive_head (q : Action) (c : Cue k) (online : Bool) :
    adaptive q c online 0=signalDepth q (cueLevel c) := by
  rw [adaptive,keep_now,min_eq_right (gain_mono _ (level_limit _))]

theorem adaptive_step (q : Action) (c : Cue k) (a : Bool) (i : Fin (r+1)) :
    adaptive q (cueUpdate c a) true i.val≤adaptive q c true (i+1).val+1 := by
  have hh := (gain_mono q (update_level c a)).trans (gain_add q (cueLevel c))
  have he := index_shift (k:=signalDepth q (k+8)) i
  unfold adaptive
  omega

end CueTable

section TaggedBank

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {c u : Cue k}

abbrev CueSlots (g : Fin d → Action) (r : ℕ) (online : Bool) (c : Cue k) :=
  (j : Fin d) → (i : Fin (r+1)) → Bin (adaptive (g j) c online i.val)

abbrev CueBefore (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :=
  (c : Cue k) × RateGrid × CueSlots g r online c

abbrev CueKeys (g : Fin d → Action) (k : ℕ) :=
  (c : Cue k) × RateGrid × Bool × NowNames g (cueLevel c)

abbrev CueEnds := Option Bool × Bool

def cueWriter (g : Fin d → Action) (r k : ℕ) :
    Writer (BankBits d r) (CueBefore g r true k) where
  start := ⟨selected k zeroCoordinate,noBits _,fun _ _ => noBits _⟩
  move m a := ⟨cueUpdate m.1 a.2,slotStep m.2.1 a.2,fun j i =>
    truncateAt (adaptive_step (g j) m.1 a.2 i) (prepend (a.1 j i) (m.2.2 j (i+1)))⟩

def cueStores (x : Bank d r) (m : CueBefore g r online k) :=
  selected k x.rate=m.1 ∧ inBin x.rate.val m.2.1 ∧
    ∀ j i,inBin (x.slots j i).val (m.2.2 j i)

theorem cue_stored (g : Fin d → Action) (k : ℕ) (w : List (BankBits d r)) :
    cueStores (bankAt w) ((cueWriter g r k).atWord w) := by
  induction w with
  | nil =>
    have hz (n : ℕ) : inBin 0 (noBits n) := by norm_num [inBin,noBits]
    exact ⟨rfl,hz _,fun _ _ => hz _⟩
  | cons a w ih =>
    exact ⟨update_match (bank_in w).1 ih.1 a.2,slot_step ih.2.1 _,
      fun j i => truncate_exact (adaptive_step _ _ _ _) (prepend_exact (ih.2.2 j (i+1)) _)⟩

def cueEnd (g : Fin d → Action) (k : ℕ) (w : List (BankBits d r)) :
    CueBefore g r false k :=
  ⟨selected k (bankAt w).rate,roundBin _ (bankAt w).rate.val
    ⟨(bankAt w).rate.property.1,(bank_in w).1⟩,
   fun j i => roundBin _ ((bankAt w).slots j i).val
    ⟨((bankAt w).slots j i).property.1,(bank_in w).2 j i⟩⟩

theorem cue_names (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    ∃ f : List (BankBits d r) → CueBefore g r online k,writes online f ∧
      ∀ w,cueStores (bankAt w) (f w) := by
  cases online
  · refine ⟨cueEnd g k,fun he => (Bool.false_ne_true he).elim,fun w => ⟨rfl,?_,fun j i => ?_⟩⟩
    · exact rounded _ ⟨(bankAt w).rate.property.1,(bank_in w).1⟩
    exact rounded _ ⟨((bankAt w).slots j i).property.1,(bank_in w).2 j i⟩
  exact ⟨(cueWriter g r k).atWord,fun _ => ⟨_,rfl⟩,cue_stored g k⟩

theorem can_stop (q : Action) (c : Cue k) (online : Bool) (i : ℕ) :
    keep false (signalDepth q (cueLevel c)) i≤adaptive q c online i := by
  by_cases hi : i=0
  · rw [hi,adaptive_head,keep_now]
  simp [keep,hi]

def justNow (m : CueSlots g r online c) : BankNames g r false (cueLevel c) :=
  fun j i => truncateAt (can_stop (g j) c online i.val) (m j i)

theorem cue_accuracy {x : Bank d r} {m : CueBefore g r online k} (h : cueStores x m) :
    ‖(bankRay g (bankVisible x)).v-(bankIdeal (headCode (justNow m.2.2))).v‖^2≤
      pix (cueLevel m.1)^2 := by
  apply bank_precision
  exact fun j i => truncate_exact (can_stop (g j) m.1 online i.val) (h.2.2 j i)

end TaggedBank

section CuePlan

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {c u : Cue k}

def widthTag (a s : Bool) : Option Bool := if a then some s else none

def widthBook (l : CueEnds) : Bool × Bool × ℝ :=
  (l.1.isSome,l.2,payWidth (l.1.getD false) l.1.isSome)

def cuePlan (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    BallTables (Option (Fin d)) (CueBefore g r online k) (CueKeys g k) CueEnds where
  pick m a := ⟨m.1,m.2.1,a,headCode (justNow m.2.2)⟩
  slot j := rateSlot (bankIdeal j.2.2.2) (rateAnchor j.2.1)
    (sideOf (cuePoint j.1)) j.2.2.1
  last j y := (widthTag j.2.2.1 (sideOf (cuePoint j.1)),y)
  book := widthBook

theorem book_pays (a s y : Bool) : widthBook (widthTag a s,y)=(a,y,payWidth s a) := by
  cases a <;> rfl

theorem cue_wired (m : CueBefore g r online k) : ballWired (cuePlan g r online k) m := by
  intro a
  exact ⟨rfl,fun y => book_pays a _ y⟩

theorem cue_paid {x : Bank d r} {m : CueBefore g r online k} (hx : x.rate.val<1)
    (hm : cueStores x m) :
    poleRow (cuePlan g r online k) m (bankRay g (bankVisible x)) x.rate≤
      levelBill+2*pix k^2 := by
  have h := offer_anchor (bankRay g (bankVisible x)) (bankIdeal (headCode (justNow m.2.2)))
    hm.2.1 (cue_side hx hm.1)
  apply h.trans
  rw [←pix_squared]
  linarith only [cue_accuracy hm,cue_slack hm.1]

theorem contact_sufficient (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    fogFits online (starWorld g r) (CueBefore g r online k) (CueKeys g k) CueEnds
      (levelBill+2*pix k^2) := by
  apply fog_deploy
  obtain ⟨f,hf,hs⟩ := cue_names g r online k
  refine ⟨f,cuePlan g r online k,hf,fun w => ⟨cue_wired _,?_⟩⟩
  simp only [starWorld,rate_mean]
  exact cue_paid (bank_in w).1 (hs w)

theorem contact_coded (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    codedAt online (starWorld g r) (CueBefore g r online k) (CueKeys g k) CueEnds
      (2*k) (levelBill+122*pix k^2) := by
  have he := global_round (2*k) (contact_sufficient g r online k)
  rwa [pix_squared,show levelBill+2*pix k^2+120*pix k^2=levelBill+122*pix k^2 by ring] at he

end CuePlan

end Feedback

#print axioms Feedback.prefix_in
#print axioms Feedback.mod_unique
#print axioms Feedback.prefix_parent
#print axioms Feedback.prefix_shorten
#print axioms Feedback.prefix_close
#print axioms Feedback.prefix_neighbor
#print axioms Feedback.advance_index
#print axioms Feedback.cue_mem
#print axioms Feedback.cue_limit
#print axioms Feedback.cue_zero
#print axioms Feedback.cue_choice
#print axioms Feedback.cue_same
#print axioms Feedback.cue_hit
#print axioms Feedback.cue_first
#print axioms Feedback.fires_previous
#print axioms Feedback.cue_grows
#print axioms Feedback.next_hit
#print axioms Feedback.selected_stable
#print axioms Feedback.pix_squared
#print axioms Feedback.depth_cover
#print axioms Feedback.depth_sign
#print axioms Feedback.cue_slack
#print axioms Feedback.level_limit
#print axioms Feedback.cue_point
#print axioms Feedback.update_level
#print axioms Feedback.update_match
#print axioms Feedback.cue_side
#print axioms Feedback.gain_mono
#print axioms Feedback.gain_add
#print axioms Feedback.adaptive_head
#print axioms Feedback.adaptive_step
#print axioms Feedback.cue_stored
#print axioms Feedback.cue_names
#print axioms Feedback.can_stop
#print axioms Feedback.cue_accuracy
#print axioms Feedback.book_pays
#print axioms Feedback.cue_wired
#print axioms Feedback.cue_paid
#print axioms Feedback.contact_sufficient
#print axioms Feedback.contact_coded
