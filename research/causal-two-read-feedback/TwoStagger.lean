import TwoDualWeights

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Heights

def stride (dual : Bool) (n : ℕ) : ℝ := if dual then (n:ℝ) else 2*(n:ℝ)

def halfWidth (dual : Bool) (n i : ℕ) := vertical dual n i/denom dual n

def halfShift (dual : Bool) (n i : ℕ) := horizontal dual n i/denom dual n

def midpointAt (dual : Bool) (n i : ℕ) :=
  -1+(vertical dual n 0+2*stride dual n*i)/denom dual n

def bottom (dual : Bool) (n i : ℕ) := midpointAt dual n i-halfWidth dual n i

def top (dual : Bool) (n i : ℕ) := midpointAt dual n i+halfWidth dual n i

variable {n i : ℕ} {dual : Bool}

theorem swing_next (n i : ℕ) : swing n i+swing n (i+1)=0 := by
  have hi : i%2=0 ∧ (i+1)%2=1 ∨ i%2=1 ∧ (i+1)%2=0 := by omega
  rcases hi with ⟨hi,hj⟩|⟨hi,hj⟩ <;> norm_num [swing,hi,hj]

theorem swing_bound (n i : ℕ) : -((n:ℕ):ℝ)≤swing n i ∧ swing n i≤(n:ℝ) := by
  have hn : ((n%2:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.mod_le n 2
  have hp : (0:ℝ)≤(n%2:ℕ) := by positivity
  unfold swing
  split <;> constructor <;> linarith only [hn,hp]

theorem horizontal_nonneg (dual : Bool) (n i : ℕ) : 0≤horizontal dual n i := by
  unfold horizontal
  split
  · exact sub_nonneg.mpr (swing_bound n i).2
  exact le_rfl

theorem vertical_positive (dual : Bool) (hi : i<n) : 0<vertical dual n i := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  cases dual
  · simp [vertical,horizontal,hn]
  have hs : -((n:ℕ):ℝ)<swing n i := by
    by_cases he : i%2=0
    · simp only [swing,he,ite_true]
      exact lt_of_lt_of_le (neg_neg_of_pos hn) (by positivity)
    have hh : (n%2:ℕ)<n := by omega
    simp only [swing,he,ite_false]
    exact neg_lt_neg (by exact_mod_cast hh)
  simp only [vertical,horizontal,ite_true]
  linarith only [hs]

theorem horizontal_step (n i : ℕ) :
    horizontal true n i+horizontal true n (i+1)=2*stride true n := by
  simp only [horizontal,stride,ite_true]
  linarith only [swing_next n i]

theorem vertical_step (dual : Bool) (n i : ℕ) :
    vertical dual n i+vertical dual n (i+1)=2*stride dual n := by
  cases dual <;> simp only [vertical,horizontal,stride,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [swing_next n i]

theorem width_pos (dual : Bool) (hi : i<n) : 0<halfWidth dual n i :=
  div_pos (vertical_positive dual hi) (denom_pos dual (by omega))

theorem shift_pos (dual : Bool) (n i : ℕ) : 0≤halfShift dual n i := by
  unfold halfShift
  exact div_nonneg (horizontal_nonneg dual n i) (by unfold denom;split <;> positivity)

theorem contact_pos (dual : Bool) (hn : 0<n) : 0<contact dual n := width_pos dual hn

theorem corner_radius (dual : Bool) (hn : 0<n) (i : ℕ) :
    halfWidth dual n i^2+halfShift dual n i^2=floorCost dual n := by
  have hp := denom_pos dual hn
  unfold halfWidth halfShift floorCost
  field_simp
  linarith only [weight_squares dual n i]

end Heights

section Tiles

variable {n i : ℕ} {dual : Bool}

theorem end_numerator (dual : Bool) (n : ℕ) :
    vertical dual n 0+stride dual n*(n-1:ℝ)=denom dual n := by
  cases dual <;> simp [vertical,horizontal,swing,stride,denom] <;> ring

theorem start_bottom (dual : Bool) (n : ℕ) : bottom dual n 0= -1 := by
  simp [bottom,midpointAt,halfWidth]

theorem end_top (dual : Bool) (hn : 0<n) (hi : i+1=n) : top dual n i=1 := by
  have hp := denom_pos dual hn
  have he : (i:ℝ)+1=n := by exact_mod_cast hi
  unfold top midpointAt halfWidth
  rw [vertical_last dual hi,show (i:ℝ)=n-1 by linarith only [he]]
  field_simp
  linarith only [end_numerator dual n]

theorem tile_positive (dual : Bool) (hi : i<n) : bottom dual n i<top dual n i := by
  unfold bottom top
  linarith only [width_pos dual hi]

theorem tile_meet (dual : Bool) (n i : ℕ) : top dual n i=bottom dual n (i+1) := by
  have hs := vertical_step dual n i
  have ht : vertical dual n (i+1)=2*stride dual n-vertical dual n i := by
    linarith only [hs]
  unfold top bottom midpointAt halfWidth
  rw [ht,Nat.cast_succ]
  ring

theorem shift_meet (n i : ℕ) :
    midpointAt true n i+halfShift true n i=midpointAt true n (i+1)-halfShift true n (i+1) := by
  have hs := horizontal_step n i
  have ht : horizontal true n (i+1)=2*stride true n-horizontal true n i := by
    linarith only [hs]
  unfold midpointAt halfShift
  rw [ht,Nat.cast_succ]
  ring

theorem bottom_strict (dual : Bool) {j : ℕ} (hi : i<j) (hj : j≤n) :
    bottom dual n i<bottom dual n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [←tile_meet]
    by_cases h : i=j
    · rw [h]
      exact tile_positive dual (by omega)
    exact (ih (by omega) (by omega)).trans (tile_positive dual (by omega))

theorem tile_inside (dual : Bool) (hi : i<n) :
    -1≤bottom dual n i ∧ top dual n i≤1 := by
  have hn : 0<n := by omega
  have hh : bottom dual n n=1 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (congrArg (bottom dual n) hj).trans ((tile_meet _ _ _).symm.trans (end_top dual hn hj.symm))
  constructor
  · rw [←start_bottom dual n]
    by_cases he : i=0
    · rw [he]
    exact (bottom_strict dual (by omega) hi.le).le
  rw [tile_meet,←hh]
  by_cases he : i+1=n
  · rw [he]
  exact (bottom_strict dual (by omega) le_rfl).le

theorem tile_choice (dual : Bool) (hn : 0<n) {t : ℝ} (ht : bounded t) :
    ∃ i<n,t∈Set.Icc (bottom dual n i) (top dual n i) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let S := (Finset.range n).filter fun j => t≤top dual n j
  have hs : k∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ht.2.trans_eq (end_top dual hn hk.symm).symm⟩
  let i := S.min' ⟨k,hs⟩
  have hi : i∈S := Finset.min'_mem _ _
  have hj := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  refine ⟨i,hj,?_,(Finset.mem_filter.mp hi).2⟩
  by_cases hz : i=0
  · rw [hz,start_bottom]
    exact ht.1
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [h,←tile_meet]
  by_contra! ht'
  have hj' : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht'.le⟩
  have hu : i≤j := Finset.min'_le _ _ hj'
  omega

end Tiles

section Knots

def knot (dual : Bool) (n j : ℕ) := midpointAt dual n j-halfShift dual n j

def pin (t : ℝ) := min 1 (max (-1) t)

variable {n i : ℕ} {dual : Bool} {t : ℝ}

theorem pin_safe (t : ℝ) : bounded (pin t) :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem pin_keeps (h : bounded t) : pin t=t := by
  rw [pin,max_eq_right h.1,min_eq_right h.2]

theorem knot_single (n i : ℕ) : knot false n i=midpointAt false n i := by
  simp [knot,halfShift,horizontal]

theorem knot_next (n i : ℕ) :
    knot true n (i+1)=midpointAt true n i+halfShift true n i :=
  (shift_meet n i).symm

theorem knot_mono (n : ℕ) : Monotone (knot true n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [knot_next,knot]
  linarith only [shift_pos true n i]

theorem shift_initial (dual : Bool) (n : ℕ) : halfShift dual n 0≤halfWidth dual n 0 := by
  apply div_le_div_of_nonneg_right _ (by unfold denom;split <;> positivity)
  cases dual
  · simp [horizontal,vertical]
  simp [vertical,horizontal,swing]
  linarith only [show (0:ℝ)≤(n%2:ℕ) by positivity]

theorem knot_bound (dual : Bool) (hi : i<n) : bounded (knot dual n i) := by
  cases dual
  · obtain ⟨ha,hb⟩ := tile_inside false hi
    rw [knot_single]
    unfold top at hb
    unfold bottom at ha
    constructor <;> linarith only [ha,hb,width_pos false hi]
  constructor
  · refine le_trans ?_ (knot_mono n (Nat.zero_le i))
    unfold knot
    have h := start_bottom true n
    unfold bottom at h
    linarith only [h,shift_initial true n]
  refine le_trans ?_ (tile_inside true hi).2
  unfold knot top
  linarith only [shift_pos true n i,width_pos true hi]

theorem knot_endpoint (hn : 0<n) : bounded (knot true n n) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨(knot_bound true hn).1.trans (knot_mono n (Nat.zero_le _)),?_⟩
  have ht := end_top true hn hj.symm
  have hh : halfWidth true n j=halfWidth true n 0 := by
    unfold halfWidth
    rw [vertical_last true hj.symm]
  have hu : halfShift true n j=halfShift true n 0 := by
    simp only [halfShift,horizontal,swing_last hj.symm]
  rw [show knot true n n=knot true n (j+1) from congrArg (knot true n) hj,knot_next]
  unfold top at ht
  linarith only [ht,hh,hu,shift_initial true n]

theorem pinned_next (hi : i<n) :
    pin (knot true n (i+1))=midpointAt true n i+halfShift true n i := by
  have h : bounded (knot true n (i+1)) := by
    rcases Nat.eq_or_lt_of_le (show i+1≤n from hi) with he|he
    · rw [he]
      exact knot_endpoint (by omega)
    exact knot_bound true he
  rw [pin_keeps h,knot_next]

end Knots

section Coloring

def color (j : ℕ) : Bool := decide (j%2=1)

def indexAt (d : Profile) (n i : ℕ) (z : Bool) : ℕ :=
  if d.both then (if color i=z then i else i+1)
  else (if z=d.s then i else n)

def signOf (d : Profile) (n j : ℕ) : Bool :=
  if d.both then color j else (if j=n then !d.s else d.s)

def lineFocus (dual : Bool) (n j : ℕ) := pin (knot dual n j)

def residual (dual : Bool) (n i : ℕ) (t : ℝ) :=
  (t-midpointAt dual n i)^2+halfShift dual n i^2

variable {i n : ℕ} {t : ℝ}

theorem color_succ (i : ℕ) : color (i+1)= !color i := by
  apply Bool.eq_iff_iff.mpr
  simp [color]
  omega

theorem slot_at (d : Profile) (hi : i<n) (z : Bool) : indexAt d n i z≤n := by
  unfold indexAt
  split_ifs <;> omega

theorem sign_at (d : Profile) (hi : i<n) (z : Bool) : signOf d n (indexAt d n i z)=z := by
  rcases d with ⟨b,s⟩
  cases b
  · cases s <;> cases z <;> simp [signOf,indexAt,hi.ne]
  by_cases h : color i=z
  · simp [indexAt,signOf,h]
  simp [indexAt,signOf,color_succ,Bool.eq_not_of_ne h]

theorem centered_pair (t m u : ℝ) :
    lens (m-u) (m+u) t=(t-m)^2+u^2 := by unfold lens;ring

theorem residual_at (d : Profile) (hi : i<n) (t : ℝ) :
    lens (lineFocus d.both n (indexAt d n i (d.lane false)))
      (lineFocus d.both n (indexAt d n i (d.lane true))) t=
      residual d.both n i t := by
  rcases d with ⟨b,z⟩
  cases b
  · simp [Profile.lane,indexAt,lineFocus,pin_keeps (knot_bound false hi)]
    simp [knot_single,residual,halfShift,horizontal,lens]
  have hh := pin_keeps (knot_bound true hi)
  cases he : color i <;>
    simp only [Profile.lane,indexAt,lineFocus,he,ite_true,Bool.false_eq_true,
      Bool.true_eq_false,ite_false,hh,pinned_next hi] <;> unfold knot residual lens <;> ring

theorem residual_pay (dual : Bool) (hi : i<n) (ht : t∈Set.Icc (bottom dual n i) (top dual n i)) :
    residual dual n i t≤floorCost dual n := by
  obtain ⟨hl,hu⟩ := ht
  unfold bottom at hl
  unfold top at hu
  have he : |t-midpointAt dual n i|≤halfWidth dual n i :=
    abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  exact (add_le_add_left (sq_le_sq.mpr
    (he.trans (le_abs_self _))) _).trans_eq (corner_radius dual (by omega) i)

end Coloring

section SlotCost

variable {n i : ℕ} {t : ℝ}

theorem cap_floor (dual : Bool) (hn : 0<n) : floorCost dual n≤1 := by
  rw [floorCost,div_le_one (denom_pos dual hn)]
  by_cases he : n=1
  · subst n
    cases dual <;> norm_num [denom]
  have hp : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  unfold denom
  split <;> nlinarith only [hp,show (0:ℝ)≤(n%2:ℕ) by positivity]

theorem cap_contact (dual : Bool) (hn : 0<n) : contact dual n≤1 := by
  change halfWidth dual n 0≤1
  nlinarith only [corner_radius dual hn 0,cap_floor dual hn,sq_nonneg (halfShift dual n 0)]

theorem floor_descend (dual : Bool) (hn : 0<n) :
    floorCost dual (n+1)<floorCost dual n := by
  apply div_lt_div_of_pos_left (by norm_num) (denom_pos _ hn)
  have he : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (show n%2≤1 by omega)
  cases dual <;> simp only [denom,Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,Nat.cast_one] <;>
    linarith only [hp,he,show (0:ℝ)≤((n+1)%2:ℕ) by positivity]

theorem floor_antitone (dual : Bool) (hi : 0< i) (h : i≤n) :
    floorCost dual n≤floorCost dual i := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact (floor_descend dual (hi.trans_le h)).le.trans ih

theorem final_residual (dual : Bool) (hn : 0<n) (hi : i+1=n) (t : ℝ) :
    residual dual n i t=floorCost dual n-2*contact dual n*(1-t)+(1-t)^2 := by
  have ht := end_top dual hn hi
  have he : halfWidth dual n i=contact dual n := by
    unfold halfWidth contact
    rw [vertical_last dual hi]
  unfold top at ht
  have hf := corner_radius dual hn i
  rw [he] at ht hf
  unfold residual
  rw [show midpointAt dual n i=1-contact dual n by linarith only [ht]]
  linarith only [hf]

end SlotCost

section Addresses

abbrev Budget := Bool → ℕ

def reserve (s : Bool) (d : Profile) (N : Budget) : ℕ :=
  if s then N false+(if d.both then 1 else 0) else 0

def capacity (s : Bool) (d : Profile) (N : Budget) := N true+1+reserve s d N

abbrev Address (s : Bool) (d : Profile) (N : Budget) :=
  Fin (N true+1) ⊕ Fin (reserve s d N)

def activeSign (d : Profile) (z : Bool) := d.both=true ∨ z=d.s

instance activeDecidable (d : Profile) (z : Bool) : Decidable (activeSign d z) := by
  unfold activeSign
  infer_instance

variable {s e : Bool} {N : Budget} {n i : ℕ} {d : Profile}

theorem address_count (s : Bool) (d : Profile) (N : Budget) :
    Fintype.card (Address s d N)=capacity s d N := by
  simp [Address,capacity,Fintype.card_sum]

theorem lane_on (d : Profile) (z : Bool) : activeSign d (d.lane z) := by
  unfold activeSign Profile.lane
  split <;> simp_all

theorem reserve_ok {z : Bool} (hs : enabled s false) (hi : i<N false)
    (ha : activeSign d z) : indexAt d (N false) i z<reserve s d N := by
  have h := hs.resolve_right Bool.false_ne_true
  rw [reserve,ite_eq_left h]
  by_cases h' : d.both=true
  · rw [ite_eq_left h']
    exact Nat.lt_succ_of_le (slot_at d hi z)
  have hz := ha.resolve_left h'
  simp [indexAt,h',hz,hi]

def send (d : Profile) (he : enabled s e) (hi : i<N e) (z : Bool) :
    Address s d N := by
  by_cases h : activeSign d z
  · cases e
    · exact Sum.inr ⟨indexAt d (N false) i z,reserve_ok he hi h⟩
    · exact Sum.inl ⟨indexAt d (N true) i z,Nat.lt_succ_of_le (slot_at d hi z)⟩
  exact Sum.inl ⟨N true,Nat.lt_succ_self _⟩

def unpack : Address s d N → Bool × ℕ
  | Sum.inl j => (true,j.val)
  | Sum.inr j => (false,j.val)

def tagOf (s : Bool) (d : Profile) (N : Budget) (a : Address s d N) :=
  signOf d (N (unpack a).1) (unpack a).2

theorem read_on (he : enabled s e) (hi : i<N e) {z : Bool} (ha : activeSign d z) :
    unpack (send d he hi z)=(e,indexAt d (N e) i z) := by
  cases e <;> simp [send,ha,unpack]

theorem read_off (he : enabled s e) (hi : i<N e) {z : Bool} (ha : ¬activeSign d z) :
    unpack (send d he hi z)=(true,N true) := by
  simp [send,ha,unpack]

theorem tag_send (d : Profile) (he : enabled s e) (hi : i<N e) (z : Bool) :
    tagOf s d N (send d he hi z)=z := by
  unfold tagOf
  by_cases h : activeSign d z
  · rw [read_on he hi h]
    exact sign_at d hi z
  rw [read_off he hi h]
  have hb : ¬d.both=true := fun hh => h (Or.inl hh)
  have he' : z= !d.s := Bool.eq_not_of_ne fun hh => h (Or.inr hh)
  simp [signOf,hb,he']

end Addresses

section AddressDeployment

variable {M : Type} {s e : Bool} {N : Budget} {n i : ℕ} {d : Profile}

def secondAt (s : Bool) (d : Profile) (N : Budget) (a : Address s d N) : Probe where
  focus := lineFocus d.both (N (unpack a).1) (unpack a).2
  route := sg (polarity (unpack a).1 (tagOf s d N a))
  hfocus := pin_safe _
  hroute := sg_bounds _

theorem charge_send (P : Model) (d : Profile) (he : enabled s e) (hi : i<N e)
    {z : Bool} (ha : activeSign d z) (x : ℝ) :
    P.toll x e z (secondAt s d N (send d he hi z)) =
    P.β*(lineFocus d.both (N e) (indexAt d (N e) i z)-P.shape x)^2 := by
  simp [Model.toll,secondAt,tag_send,read_on he hi ha,sg_polarity]

def loadAt (P : Model) (d : Profile) (n i : ℕ) (x : ℝ) (a : Action) :=
  d.offset+(a.val-x)^2+d.mass*P.β*residual d.both n i (P.shape x)

theorem exact_slot (P : Model) (d : Profile) (he : enabled s e) (hi : i<N e)
    (x : ℝ) (a : Action) :
    charge P d x e a (fun z => secondAt s d N (send d he hi z)) =
      loadAt P d (N e) i x a := by
  simp only [charge,fair]
  rw [charge_send P d he hi (lane_on d false),charge_send P d he hi (lane_on d true),
    loadAt,←residual_at d hi]
  unfold lens
  ring

/-- Each prelude row gets a first action, an orientation and a tile.
The second stage never sees the prelude row or the old receipt. -/
structure Plan (M : Type) (s : Bool) (N : Budget) where
  aim : M → Action
  who : M → Bool
  slot : M → ℕ
  known : ∀ m, enabled s (who m)
  validSlot : ∀ m, slot m<N (who m)

def planBook (d : Profile) (R : Plan M s N) : Book M (Address s d N) where
  start := R.aim
  put m z := send d (R.known m) (R.validSlot m) z
  act := secondAt s d N
  tag := tagOf s d N

theorem plan_readable (d : Profile) (R : Plan M s N) (m : M) :
    readable (planBook d R) m := tag_send d (R.known m) (R.validSlot m)

theorem plan_regret (P : Model) (d : Profile) (R : Plan M s N) (m : M) (x : ℝ) :
    regret P x (R.who m) (row (deploy d (planBook d R)) m)=
      loadAt P d (N (R.who m)) (R.slot m) x (R.aim m) :=
  (deploy_bill P d _ _ (plan_readable d R m)).trans
    (exact_slot P d (R.known m) (R.validSlot m) x (R.aim m))

end AddressDeployment

end Feedback

#print axioms Feedback.swing_next
#print axioms Feedback.swing_bound
#print axioms Feedback.horizontal_nonneg
#print axioms Feedback.vertical_positive
#print axioms Feedback.horizontal_step
#print axioms Feedback.vertical_step
#print axioms Feedback.width_pos
#print axioms Feedback.shift_pos
#print axioms Feedback.contact_pos
#print axioms Feedback.corner_radius
#print axioms Feedback.end_numerator
#print axioms Feedback.start_bottom
#print axioms Feedback.end_top
#print axioms Feedback.tile_positive
#print axioms Feedback.tile_meet
#print axioms Feedback.shift_meet
#print axioms Feedback.bottom_strict
#print axioms Feedback.tile_inside
#print axioms Feedback.tile_choice
#print axioms Feedback.pin_safe
#print axioms Feedback.pin_keeps
#print axioms Feedback.knot_single
#print axioms Feedback.knot_next
#print axioms Feedback.knot_mono
#print axioms Feedback.shift_initial
#print axioms Feedback.knot_bound
#print axioms Feedback.knot_endpoint
#print axioms Feedback.pinned_next
#print axioms Feedback.color_succ
#print axioms Feedback.slot_at
#print axioms Feedback.sign_at
#print axioms Feedback.centered_pair
#print axioms Feedback.residual_at
#print axioms Feedback.residual_pay
#print axioms Feedback.cap_floor
#print axioms Feedback.cap_contact
#print axioms Feedback.floor_descend
#print axioms Feedback.floor_antitone
#print axioms Feedback.final_residual
#print axioms Feedback.address_count
#print axioms Feedback.lane_on
#print axioms Feedback.reserve_ok
#print axioms Feedback.read_on
#print axioms Feedback.read_off
#print axioms Feedback.tag_send
#print axioms Feedback.charge_send
#print axioms Feedback.exact_slot
#print axioms Feedback.plan_readable
#print axioms Feedback.plan_regret
