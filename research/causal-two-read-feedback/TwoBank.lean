import TwoPole
import TwoWheel
import TwoVisibility

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section BankBits

/-- All digits are observable method choices. The rate digit will
affect a hidden direction law in the mixed family only. -/
abbrev BankBits (d r : ℕ) := (Fin d → Fin (r+1) → Bool) × Bool

structure Bank (d r : ℕ) where
  slots : Fin d → Fin (r+1) → Action
  rate : Action

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

def bankZero (d r : ℕ) : Bank d r := ⟨fun _ _ => zeroCoordinate,zeroCoordinate⟩

def bankUpdate (x : Bank d r) (a : BankBits d r) : Bank d r :=
  ⟨fun j i => pushDigit (x.slots j (i+1)) (a.1 j i),pushDigit x.rate a.2⟩

def bankAt : List (BankBits d r) → Bank d r
  | [] => bankZero d r
  | a::w => bankUpdate (bankAt w) a

def bankClose (x y : Bank d r) (ε : ℝ) :=
  |x.rate.val-y.rate.val|≤ε ∧ ∀ j i,|(x.slots j i).val-(y.slots j i).val|≤ε

theorem bank_next (x : Bank d r) :
    ∃ (y : Bank d r) (a : BankBits d r),bankUpdate y a=x := by
  obtain ⟨u,h,hu⟩ := next_action x.rate
  choose bit old hp using fun j i => next_action (x.slots j i)
  let slots (j : Fin d) (i : Fin (r+1)) := old j ((finRotate (r+1)).symm i)
  refine ⟨⟨slots,h⟩,(bit,u),?_⟩
  have hh : (fun j i => pushDigit (slots j (i+1)) (bit j i))=x.slots := by
    funext j i
    unfold slots
    rw [←finRotate_apply,(finRotate _).symm_apply_apply,hp]
  change Bank.mk _ (pushDigit h u)=_
  rw [hu]
  exact congrArg (fun f => Bank.mk f x.rate) hh

theorem bank_near (x : Bank d r) (n : ℕ) :
    ∃ w : List (BankBits d r),w.length=n ∧ bankClose x (bankAt w) (pix n) := by
  induction n generalizing x with
  | zero =>
    have hz (t : Action) : |t.val-zeroCoordinate.val|≤pix 0 := by
      change |t.val-0|≤_
      rw [sub_zero,abs_of_nonneg t.property.1,show pix 0=1 by norm_num [pix]]
      exact t.property.2
    exact ⟨[],rfl,hz x.rate,fun j i => hz (x.slots j i)⟩
  | succ n ih =>
    obtain ⟨y,a,rfl⟩ := bank_next x
    obtain ⟨w,hw,hu,hp⟩ := ih y
    rw [show pix (n+1)=pix n/2 by unfold pix;rw [pow_succ];ring]
    refine ⟨a::w,by rw [List.length_cons,hw],?_,fun j i => ?_⟩
    · exact (step_shrink _ _ _).trans_le (div_le_div_of_nonneg_right hu (by norm_num))
    exact (step_shrink _ _ _).trans_le (div_le_div_of_nonneg_right (hp j (i+1)) (by norm_num))

theorem push_strict {x : Action} (h : x.val<1) (a : Bool) : (pushDigit x a).val<1 := by
  cases a <;> simp only [pushDigit,step,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [h]

theorem bank_in (w : List (BankBits d r)) :
    (bankAt w).rate.val<1 ∧ ∀ j i,((bankAt w).slots j i).val<1 := by
  induction w with
  | nil => exact ⟨zero_lt_one,fun _ _ => zero_lt_one⟩
  | cons a w ih =>
    exact ⟨push_strict ih.1 _,fun j i => push_strict (ih.2 j (i+1)) _⟩

end BankBits

section BankCode

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

abbrev BankNames (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :=
  (j : Fin d) → Tape r online (signalDepth (g j) k)

abbrev NowNames (g : Fin d → Action) (k : ℕ) :=
  (j : Fin d) → Bin (signalDepth (g j) k)

def bankBits (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :=
  ∑ j,depthSum r online (signalDepth (g j) k)

def presentBits (g : Fin d → Action) (k : ℕ) := ∑ j,signalDepth (g j) k

theorem bank_card (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    Fintype.card (BankNames g r online k)=2^bankBits g r online k := by
  rw [Fintype.card_pi,bankBits,←Finset.prod_pow_eq_pow_sum]
  simp only [tape_size]

theorem present_card (g : Fin d → Action) (k : ℕ) :
    Fintype.card (NowNames g k)=2^presentBits g k := by
  rw [Fintype.card_pi,presentBits,←Finset.prod_pow_eq_pow_sum]
  simp only [Bin,Fintype.card_fin]

def bankWriter (g : Fin d → Action) (r k : ℕ) :
    Writer (BankBits d r) (BankNames g r true k) where
  start _ _ := noBits _
  move m a j i := truncateAt (index_shift i) (prepend (a.1 j i) (m j (i+1)))

def bankKept (x : Bank d r) (m : BankNames g r online k) :=
  ∀ j i,inBin (x.slots j i).val (m j i)

theorem bank_store (g : Fin d → Action) (k : ℕ) (w : List (BankBits d r)) :
    bankKept (bankAt w) ((bankWriter g r k).atWord w) := by
  induction w with
  | nil =>
    have hz (n : ℕ) : inBin 0 (noBits n) := by norm_num [inBin,noBits]
    exact fun _ _ => hz _
  | cons a w ih =>
    exact fun j i => truncate_exact (index_shift i) (prepend_exact (ih j (i+1)) _)

def bankEnd (g : Fin d → Action) (k : ℕ) (w : List (BankBits d r)) :
    BankNames g r false k :=
  fun j i => roundBin _ ((bankAt w).slots j i).val
    ⟨((bankAt w).slots j i).property.1,(bank_in w).2 j i⟩

theorem bank_names (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    ∃ f : List (BankBits d r) → BankNames g r online k,
      writes online f ∧ ∀ w,bankKept (bankAt w) (f w) := by
  cases online
  · exact ⟨bankEnd g k,fun he => (Bool.false_ne_true he).elim,fun w j i =>
      rounded _ ⟨((bankAt w).slots j i).property.1,(bank_in w).2 j i⟩⟩
  exact ⟨(bankWriter g r k).atWord,fun _ => ⟨_,rfl⟩,bank_store g k⟩

def headCode (m : BankNames g r online k) : NowNames g k :=
  fun j => truncateAt (show signalDepth (g j) k≤keep online (signalDepth (g j) k) 0 by rw [keep_now]) (m j 0)

theorem head_bins {x : Bank d r} {m : BankNames g r online k} (h : bankKept x m)
    (j : Fin d) : inBin (x.slots j 0).val (headCode m j) :=
  truncate_exact _ (h j 0)

end BankCode

section BankMap

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

def bankMap (g x : Fin d → Action) : Plane (Fin d) :=
  WithLp.toLp 2 fun j => (g j).val*(x j).val/(d+1:ℝ)

def bankRay (g x : Fin d → Action) := sphereChart (bankMap g x)
def bankVisible (x : Bank d r) (j : Fin d) := x.slots j 0

def bankWorld (g : Fin d → Action) (r : ℕ) (w : List (BankBits d r)) :=
  bankRay g (bankVisible (bankAt w))

def bankIdeal (m : NowNames g k) : Facing (Option (Fin d)) :=
  bankRay g (fun j => binAim (m j))

theorem bank_sq_sum {u : Plane (Fin d)} {C : ℝ}
    (h : ∀ j,|u j|≤C/(d+1:ℝ)) : ‖u‖^2≤C^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d,(C/(d+1:ℝ))^2 := Finset.sum_le_sum fun j _ =>
      sq_le_sq.mpr ((h j).trans (le_abs_self _))
    _ ≤ C^2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
        ←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (d:ℝ)]
      have ht : (d:ℝ)≤(d+1:ℝ)^2 := by
        linarith only [Nat.cast_nonneg (α:=ℝ) d,sq_nonneg (d:ℝ)]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

theorem bank_map_sq (g x : Fin d → Action) :
    ‖bankMap g x‖^2≤1 := by
  have he : ∀ j,|bankMap g x j|≤1/(d+1:ℝ) := by
    intro j
    change |(g j).val*(x j).val/(d+1:ℝ)|≤_
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<d+1),
      abs_of_nonneg (mul_nonneg (g j).property.1 (x j).property.1)]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (x j).property.1 (g j).property.2).trans (x j).property.2) (by positivity)
  simpa only [one_pow] using bank_sq_sum he

theorem map_delta (g x y : Fin d → Action) (j : Fin d) :
    |(bankMap g x-bankMap g y) j|=
      (g j).val*|(x j).val-(y j).val|/(d+1:ℝ) := by
  change |(g j).val*(x j).val/(d+1:ℝ)-(g j).val*(y j).val/(d+1:ℝ)|=_
  rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_nonneg (g j).property.1,
    abs_of_pos (by positivity : (0:ℝ)<d+1)]

theorem bank_recover (g x y : Fin d → Action) (j : Fin d) :
    (g j).val*|(x j).val-(y j).val|≤
    ‖(bankRay g x).v-(bankRay g y).v‖*(d+1:ℝ) := by
  rw [←div_le_iff₀ (by positivity),←map_delta]
  exact (plane_bound _ j).trans
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (chart_lower (bank_map_sq g x) (bank_map_sq g y)))

theorem bank_precision {x : Bank d r} {m : BankNames g r online k} (h : bankKept x m) :
    ‖(bankRay g (bankVisible x)).v-(bankIdeal (headCode m)).v‖^2≤pix k^2 := by
  let y (j : Fin d) := binAim (headCode m j)
  have hq : ∀ j,|(bankMap g (bankVisible x)-bankMap g y) j|≤(pix k/2)/(d+1:ℝ) := by
    intro j
    rw [map_delta]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have he := bin_squared (head_bins h j)
    have hp := (pix_pos (signalDepth (g j) k)).le
    have h₁ : |(x.slots j 0).val-(y j).val|≤pix (signalDepth (g j) k)/2 := by
      rw [abs_sub_comm,←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      exact he
    unfold bankVisible
    linarith only [mul_le_mul_of_nonneg_left h₁ (g j).property.1,depth_close (g j) k]
  exact (chart_upper _ _).trans
    (le_trans (mul_le_mul_of_nonneg_left (bank_sq_sum hq) (by norm_num : (0:ℝ)≤4))
      (le_of_eq (by ring)))

end BankMap

section BankLag

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

open scoped Fin.NatCast in
theorem bank_lag (u v s : List (BankBits d r)) (j : Fin d) (i : Fin (r+1)) :
    |((bankAt (s++u)).slots j i).val-((bankAt (s++v)).slots j i).val|=
      |((bankAt u).slots j (i+(s.length:Fin (r+1)))).val-
        ((bankAt v).slots j (i+(s.length:Fin (r+1)))).val| *pix s.length := by
  induction s generalizing i with
  | nil => simp [pix]
  | cons a s ih =>
    have he : i+(↑(s.length+1) : Fin (r+1))=i+1+(s.length:Fin (r+1)) := by
      rw [Nat.cast_succ,add_comm (s.length:Fin (r+1)),add_assoc]
    simp only [List.length_cons,he,List.cons_append,bankAt,bankUpdate,pushDigit,
      step_shrink,ih,show pix (s.length+1)=pix s.length/2 by unfold pix;rw [pow_succ];ring]
    ring

def blanks (d r n : ℕ) : List (BankBits d r) :=
  List.replicate n (fun _ _ => false,false)

open scoped Fin.NatCast in
theorem bank_restore (u v : List (BankBits d r)) (j : Fin d) (i : Fin (r+1)) :
    |((bankAt (blanks d r i.val++u)).slots j 0).val-
      ((bankAt (blanks d r i.val++v)).slots j 0).val|=
      |((bankAt u).slots j i).val-((bankAt v).slots j i).val| *pix i.val := by
  rw [bank_lag,blanks,List.length_replicate,zero_add]
  have he : (i.val : Fin (r+1))=i :=
    Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt))
  rw [he]

def bankAim (m : BankNames g r online k) (q : Bin k) : Bank d r :=
  ⟨fun j i => binAim (m j i),binAim q⟩

def bankWord (m : BankNames g r online k) (q : Bin k) :=
  Classical.choose (bank_near (bankAim m q) (k+4))

theorem bank_target (m : BankNames g r online k) (q : Bin k) :
    bankClose (bankAim m q) (bankAt (bankWord m q)) (pix k/16) := by
  rw [←fine_pixel]
  exact (Classical.choose_spec (bank_near (bankAim m q) (k+4))).2

end BankLag

section BankUnique

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

def bankIndist (g : Fin d → Action) (online : Bool) (k : ℕ)
    (u v : List (BankBits d r)) :=
  ∀ s : List (BankBits d r),online=true ∨ s=[] →
    ‖(bankWorld g r (s++u)).v-(bankWorld g r (s++v)).v‖*(d+1:ℝ)≤pix k/8

theorem depth_cancel {a : Action} (ha : signalDepth a k≠0)
    {u : ℝ} (h : a.val*u≤pix k/8) : u≤pix (signalDepth a k)/4 := by
  have he := depth_away ha
  have hp : 0<a.val := by
    by_contra! hn
    have hz := le_antisymm hn a.property.1
    rw [hz] at he
    linarith only [he,pix_pos k]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,he]

theorem slots_close {u v : List (BankBits d r)} (h : bankIndist g online k u v)
    (j : Fin d) (i : Fin (r+1)) (hz : keep online (signalDepth (g j) k) i.val≠0) :
    |((bankAt u).slots j i).val-((bankAt v).slots j i).val|≤
      pix (keep online (signalDepth (g j) k) i.val)/4 := by
  have ho : online=true ∨ i.val=0 := by
    by_contra hn
    exact hz (by rw [keep,ite_eq_right hn])
  have ht : keep online (signalDepth (g j) k) i.val=signalDepth (g j) k-i.val := by
    rw [keep,ite_eq_left ho]
  have hi : i.val≤signalDepth (g j) k := by omega
  have hj : signalDepth (g j) k≠0 := by omega
  have hs : online=true ∨ blanks d r i.val=[] := by
    rcases ho with he|he
    · exact Or.inl he
    exact Or.inr (by simp [blanks,he])
  have he := depth_cancel hj ((bank_recover g _ _ j).trans (h _ hs))
  unfold bankVisible at he
  have hp : pix (signalDepth (g j) k)=pix (signalDepth (g j) k-i.val)*pix i.val := by
    unfold pix
    rw [one_div_mul_one_div,←pow_add,Nat.sub_add_cancel hi]
  rw [bank_restore,hp,mul_div_right_comm] at he
  rw [ht]
  exact (mul_le_mul_iff_left₀ (pix_pos i.val)).mp he

theorem bank_unique {m n : BankNames g r online k} {u v : Bin k}
    (h : bankIndist g online k (bankWord m u) (bankWord n v)) : m=n := by
  funext j i
  by_cases hz : keep online (signalDepth (g j) k) i.val=0
  · apply Fin.ext
    have he : 2^keep online (signalDepth (g j) k) i.val=1 := by rw [hz,pow_zero]
    omega
  have hk : keep online (signalDepth (g j) k) i.val≤k := by
    have hh := depth_bound (g j) k
    unfold keep
    split <;> omega
  have hu := (bank_target m u).2 j i
  have hv := (bank_target n v).2 j i
  have he := slots_close h j i hz
  apply bin_unique (x:=(bankAt (bankWord m u)).slots j i)
    (y:=(bankAt (bankWord n v)).slots j i)
  · exact hu.trans (div_le_div_of_nonneg_right (pix_le hk) (by norm_num))
  · exact hv.trans (div_le_div_of_nonneg_right (pix_le hk) (by norm_num))
  linarith only [he,pix_pos (keep online (signalDepth (g j) k) i.val)]

theorem rate_unique {m n : BankNames g r online k} {u v : Bin k}
    (h : |(bankAt (bankWord m u)).rate.val-(bankAt (bankWord n v)).rate.val|≤pix k/2) :
    u=v := bin_unique (bank_target m u).1 (bank_target n v).1 h

end BankUnique

section BankForcing

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}
variable {I M K L : Type}
def bankTol (d k : ℕ) := pix k/(64*(d+1:ℝ))

theorem bank_tol_pos (d k : ℕ) : 0<bankTol d k := by
  unfold bankTol
  exact div_pos (pix_pos k) (by positivity)

theorem bank_tol_max (d k : ℕ) : bankTol d k≤pix k/64 := by
  unfold bankTol
  exact div_le_div_of_nonneg_left (pix_pos k).le (by norm_num)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) d])

theorem bank_tol_sq (d k : ℕ) : bankTol d k^2≤1/4 := by
  have he : bankTol d k≤1/2 := by linarith only [bank_tol_max d k,pix_zero k]
  linarith only [(sq_le_sq₀ (bank_tol_pos d k).le (by norm_num : (0:ℝ)≤1/2)).mpr he]

theorem bank_tol_prod (d k : ℕ) : 8*bankTol d k*(d+1:ℝ)=pix k/8 := by
  unfold bankTol
  field_simp
  ring

theorem write_extend {f : List I → M} (hf : writes online f) {u v : List I} (he : f u=f v)
    (s : List I) (hs : online=true ∨ s=[]) : f (s++u)=f (s++v) := by
  rcases hs with hs|rfl
  · obtain ⟨P,rfl⟩ := hf hs
    exact write_next _ he _
  exact he

theorem bank_indist_criterion {u v : List (BankBits d r)}
    (h : ∀ s : List (BankBits d r),online=true ∨ s=[] →
      ‖(bankWorld g r (s++u)).v-(bankWorld g r (s++v)).v‖≤8*bankTol d k) :
    bankIndist g online k u v :=
  fun s hs => (mul_le_mul_of_nonneg_right (h s hs) (by positivity)).trans_eq (bank_tol_prod d k)

theorem bank_mem_forcing [Fintype M] {f : List (BankBits d r) → M}
    (hf : writes online f)
    (h : ∀ u v,f u=f v → ‖(bankWorld g r u).v-(bankWorld g r v).v‖≤8*bankTol d k) :
    2^bankBits g r online k≤Fintype.card M := by
  rw [←bank_card]
  refine Fintype.card_le_of_injective (fun m => f (bankWord m (noBits k))) ?_
  intro m n he
  exact bank_unique (bank_indist_criterion fun s hs => h _ _ (write_extend hf he s hs))

theorem bank_key_forcing [Fintype K] {f : List (BankBits d r) → Bool → K}
    (h : ∀ u v a b,f u a=f v b → a=b ∧
      ‖(bankWorld g r u).v-(bankWorld g r v).v‖≤8*bankTol d k) :
    2*2^presentBits g k≤Fintype.card K := by
  have hc : Fintype.card (Bool × BankNames g r false k)=2*2^presentBits g k := by
    simp only [Fintype.card_prod,Fintype.card_bool,bank_card,bankBits,presentBits,depth_terminal]
  rw [←hc]
  refine Fintype.card_le_of_injective (fun z => f (bankWord z.2 (noBits k)) z.1) ?_
  intro u v he
  obtain ⟨hs,hh⟩ := h _ _ _ _ he
  refine Prod.ext hs (bank_unique (u:=noBits k) (v:=noBits k) (bank_indist_criterion ?_))
  intro s hx
  rcases hx with ha|rfl
  · contradiction
  exact hh

end BankForcing

section BankLaw

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

variable {I M K L J : Type} [Fintype J]

theorem split_dist {x : Facing J} {P : Partners J M K} {m : M} {ε : ℝ} (hp : 0≤ε)
    (h : splitBill x P m≤ε^2) (a : Bool) :
    ‖x.v-P.point (P.pick m a)‖≤ε := by
  have he := fair_control (g:=fun r => 9*‖x.v-P.point (P.pick m r)‖^2)
    (fun _ => by positivity) a
  unfold splitBill at h
  rw [←sq_le_sq₀ (norm_nonneg _) hp]
  linarith only [h,he,sq_nonneg ε]

theorem split_pair {x y : Facing J} {P : Partners J M K} {m n : M} {ε : ℝ} (hp : 0≤ε)
    (hx : splitBill x P m≤ε^2) (hy : splitBill y P n≤ε^2)
    {a b : Bool} (he : P.pick m a=P.pick n b) :
    ‖x.v-y.v‖≤8*ε := by
  have ha := split_dist hp hx a
  rw [he] at ha
  have hb := split_dist hp hy b
  have hu := dist_triangle x.v (P.point (P.pick n b)) y.v
  simp only [dist_eq_norm] at hu
  rw [norm_sub_rev (P.point (P.pick n b)) y.v] at hu
  linarith only [ha,hb,hu,hp]

theorem bank_necessary [Fintype M] [Fintype K] [Fintype L]
    (h : bladeFits online (bankWorld g r) M K L (bankTol d k^2)) :
    2^bankBits g r online k≤Fintype.card M ∧ 2*2^presentBits g k≤Fintype.card K ∧
      4≤Fintype.card L := by
  obtain ⟨f,P,hf,hp⟩ := paired_required (bank_tol_sq _ _) h
  refine ⟨bank_mem_forcing hf ?_,bank_key_forcing (f:=fun u => P.pick (f u)) ?_,
    four_needed (bank_tol_sq _ _) h⟩
  · intro u v he
    exact split_pair (bank_tol_pos _ _).le (hp u).2 (hp v).2 (a:=true) (b:=true)
      (by rw [he])
  intro u v a b he
  refine ⟨?_,split_pair (bank_tol_pos _ _).le (hp u).2 (hp v).2 he⟩
  exact ((hp u).1 a).symm.trans ((congrArg P.mark he).trans ((hp v).1 b))

def bankBalls (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    BallTables (Option (Fin d)) (BankNames g r online k) (Bool × NowNames g k) SignPair :=
  fourEnds (fun j => (bankIdeal j.2).v) (fun m a => (a,headCode m)) Prod.fst 1

theorem bank_sufficient (g : Fin d → Action) (r : ℕ) (online : Bool) (k : ℕ) :
    bladeFits online (bankWorld g r) (BankNames g r online k) (Bool × NowNames g k)
      SignPair (9*pix k^2) := by
  obtain ⟨f,hf,hk⟩ := bank_names g r online k
  apply deploy_balls
  refine ⟨f,bankBalls g r online k,hf,fun w =>
    ⟨four_at (fun _ => rfl) (fun _ => (bankIdeal _).norm),?_⟩⟩
  rw [bankBalls,four_cost]
  exact fair_le fun _ => mul_le_mul_of_nonneg_left (bank_precision (hk w)) (by norm_num)

end BankLaw

section BankExtremes

variable {d r k : ℕ} {online : Bool} {g : Fin d → Action}

def unitGain : Action := ⟨1,zero_le_one,le_rfl⟩

theorem depth_full (k : ℕ) : signalDepth unitGain k=k := by
  have h := depth_close unitGain k
  have hu := depth_bound unitGain k
  change 1*pix (signalDepth unitGain k)≤_ at h
  rw [one_mul] at h
  by_contra hn
  have hk : signalDepth unitGain k+1≤k := by omega
  have he := h.trans (pix_le hk)
  rw [show pix (signalDepth unitGain k+1)=pix (signalDepth unitGain k)/2 by
    unfold pix;rw [pow_succ];ring] at he
  linarith only [he,pix_pos (signalDepth unitGain k)]

theorem depth_none (k : ℕ) : signalDepth zeroCoordinate k=0 := by
  by_contra hn
  have he := depth_away hn
  change pix k<2*0*pix (signalDepth zeroCoordinate k) at he
  linarith only [he,pix_pos k]

theorem full_bank_bits (d r k : ℕ) (online : Bool) :
    bankBits (fun _ : Fin d => unitGain) r online k=d*depthSum r online k ∧
    presentBits (fun _ : Fin d => unitGain) k=d*k := by
  simp [bankBits,presentBits,depth_full]

theorem mute_bank_bits (d r k : ℕ) (online : Bool) :
    bankBits (fun _ : Fin d => zeroCoordinate) r online k=0 ∧
    presentBits (fun _ : Fin d => zeroCoordinate) k=0 := by
  cases online <;> simp [bankBits,presentBits,depth_none,depth_zero,depth_terminal]

theorem mute_world (d r : ℕ) (w : List (BankBits d r)) :
    bankWorld (fun _ => zeroCoordinate) r w=sphereChart (0 : Plane (Fin d)) := by
  rw [bankWorld,bankRay]
  congr 1
  apply PiLp.ext
  intro i
  simp [bankMap,zeroCoordinate]

theorem constant_wedge {J I : Type} [Fintype J] (u : Facing J) (online : Bool) :
    bladeFits online (fun _ : List I => u) Unit (Unit × Bool) SignPair 0 := by
  apply ball_suffices
  let P : Writer I Unit := ⟨(),fun _ _ => ()⟩
  refine ⟨P.atWord,fun _ => u.v,fun _ => ⟨P,rfl⟩,fun _ => ?_⟩
  simp

theorem mute_budgets (d r : ℕ) (online : Bool) :
    bladeFits online (bankWorld (fun _ : Fin d => zeroCoordinate) r) Unit
      (Unit × Bool) SignPair 0 := by
  rw [funext (mute_world d r)]
  exact constant_wedge _ _

end BankExtremes

end Feedback

#print axioms Feedback.bank_next
#print axioms Feedback.bank_near
#print axioms Feedback.push_strict
#print axioms Feedback.bank_in
#print axioms Feedback.bank_card
#print axioms Feedback.present_card
#print axioms Feedback.bank_store
#print axioms Feedback.bank_names
#print axioms Feedback.head_bins
#print axioms Feedback.bank_sq_sum
#print axioms Feedback.bank_map_sq
#print axioms Feedback.map_delta
#print axioms Feedback.bank_recover
#print axioms Feedback.bank_precision
#print axioms Feedback.bank_lag
#print axioms Feedback.bank_restore
#print axioms Feedback.bank_target
#print axioms Feedback.depth_cancel
#print axioms Feedback.slots_close
#print axioms Feedback.bank_unique
#print axioms Feedback.rate_unique
#print axioms Feedback.bank_tol_pos
#print axioms Feedback.bank_tol_max
#print axioms Feedback.bank_tol_sq
#print axioms Feedback.bank_tol_prod
#print axioms Feedback.write_extend
#print axioms Feedback.bank_indist_criterion
#print axioms Feedback.bank_mem_forcing
#print axioms Feedback.bank_key_forcing
#print axioms Feedback.split_dist
#print axioms Feedback.split_pair
#print axioms Feedback.bank_necessary
#print axioms Feedback.bank_sufficient
#print axioms Feedback.depth_full
#print axioms Feedback.depth_none
#print axioms Feedback.full_bank_bits
#print axioms Feedback.mute_bank_bits
#print axioms Feedback.mute_world
#print axioms Feedback.constant_wedge
#print axioms Feedback.mute_budgets
