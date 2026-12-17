import TwoStagger

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RowForcing

variable {M K : Type} {I : Panel M} {B : Book M K} {P : Model} {d : Profile}
    {C x y : ℝ} {m n : M} {e f z u : Bool}

theorem holds_in (hv : valid I B P d C) (h : holds I m e x) : unitPt x := by
  obtain ⟨hx,hy,_⟩ := hv _ _ h.1
  exact ⟨hx.1.trans h.2.1,h.2.2.trans hy.2⟩

theorem holds_pay (hv : valid I B P d C) (h : holds I m e x) :
    B.bill P d x e m≤C := by
  obtain ⟨hx,hy,_,_,hl,hu⟩ := hv _ _ h.1
  exact endpoint_test P hx hy d e _ _ hl hu h.2

theorem holds_left (hv : valid I B P d C) (h : I.active m e) :
    holds I m e (I.lo m e) :=
  ⟨h,le_rfl,(hv _ _ h).2.2.1⟩

theorem same_panel (hv : valid I B P d C) (hx : holds I m e x)
    (hy : holds I m f y) : bottleneck P d x e y f≤C := by
  have hu := holds_pay hv hx
  have hv' := holds_pay hv hy
  unfold Book.bill at hu hv'
  linarith only [hu,hv',two_charges P d x e y f (B.start m) (fun z => B.act (B.put m z))]

theorem split_row (hv : valid I B P d C) (hc : C<d.offset+d.mass)
    (h : I.active m e) (h' : I.active m f) : e=f := by
  by_contra he
  have hu := (forget_bound _ _ _ _ _ _).trans
    (same_panel hv (holds_left hv h) (holds_left hv h'))
  rw [show lossBit e f=1 by simp [lossBit,he],splitSq] at hu
  linarith only [hc,hu,sq_nonneg ((I.lo m e-I.lo m f)/2)]

theorem lane_toll (P : Model) (d : Profile) (x : ℝ) (e : Bool) (a : Action)
    (b : Bool → Probe) (hz : activeSign d z) :
    P.toll x e z (b z)≤2*(charge P d x e a b-d.offset) := by
  rcases d with ⟨p,g⟩
  cases p
  · have he : z=g := hz.resolve_left Bool.false_ne_true
    change _≤2*(charge P (mono g) x e a b-16)
    rw [he,single_charge]
    linarith only [sq_nonneg (a.val-x)]
  change P.toll x e z (b z)≤2*(charge P double x e a b-0)
  rw [double_charge,fair_reindex _ z]
  linarith only [sq_nonneg (a.val-x),toll_nonneg P x e (!z) (b (!z))]

theorem route_precision (hv : valid I B P d C) (hc : C<d.offset+1/2)
    (h : I.active m e) (hz : activeSign d z) :
    ((B.act (B.put m z)).route-sg e*sg z)^2<1 := by
  have hp := lane_toll P d (I.lo m e) e (B.start m) (fun z => B.act (B.put m z)) hz
  have hh := holds_pay hv (holds_left hv h)
  unfold Book.bill at hh
  rw [Model.toll] at hp
  linarith only [hp,hh,hc,
    mul_nonneg P.weight.le (sq_nonneg ((B.act (B.put m z)).focus-P.shape (I.lo m e)))]

theorem reuse_tag (hv : valid I B P d C) (h : I.active m e) (h' : I.active n f)
    (he : B.put m z=B.put n u) : z=u :=
  ((hv _ _ h).2.2.2.1 z).symm.trans
    ((congrArg B.tag he).trans ((hv _ _ h').2.2.2.1 u))

theorem reuse_method (hv : valid I B P d C) (hc : C<d.offset+1/2)
    (h : I.active m e) (h' : I.active n f) (hz : activeSign d z)
    (he : B.put m z=B.put n z) : e=f := by
  by_contra hn
  have ha := route_precision hv hc h hz
  have hb := route_precision hv hc h' hz
  rw [he] at ha
  have hu := split_bound (sg e*sg z) (sg f*sg z) (B.act (B.put n z)).route
  rw [route_bit,show lossBit e f=1 by simp [lossBit,hn]] at hu
  linarith only [ha,hb,hu]

end RowForcing

section TicketRows

variable {M K : Type} [Fintype M]

open Classical in
def rows (I : Panel M) (e : Bool) : Finset M :=
  Finset.univ.filter fun m => I.active m e

open Classical in
def tickets (I : Panel M) (B : Book M K) (e z : Bool) : Finset K :=
  (rows I e).image fun m => B.put m z

def billWidth (I : Panel M) (B : Book M K) (d : Profile) (e : Bool) :=
  if d.both then (tickets I B e false).card+(tickets I B e true).card-1
  else (tickets I B e d.s).card

variable {I : Panel M} {B : Book M K} {P : Model} {d : Profile}
    {C : ℝ} {m : M} {e f z u s : Bool} {j : K}

theorem in_row : m∈rows I e ↔ I.active m e := by
  classical
  simp [rows]

theorem in_ticket : j∈tickets I B e z ↔ ∃ m,I.active m e ∧ B.put m z=j := by
  classical
  simp only [tickets,Finset.mem_image,in_row]

theorem rows_live (h : spans I s) (he : enabled s e) : (rows I e).Nonempty := by
  obtain ⟨m,hh⟩ := h e he 0 (by norm_num [unitPt])
  exact ⟨m,in_row.mpr hh.1⟩

theorem tickets_live (B : Book M K) (h : spans I s) (he : enabled s e) (z : Bool) :
    (tickets I B e z).Nonempty := by
  obtain ⟨m,hh⟩ := rows_live h he
  exact ⟨_,in_ticket.mpr ⟨m,in_row.mp hh,rfl⟩⟩

theorem tickets_pos (B : Book M K) (h : spans I s) (he : enabled s e) (z : Bool) :
    0<(tickets I B e z).card := Finset.card_pos.mpr (tickets_live B h he z)

theorem bill_positive (B : Book M K) (d : Profile) (h : spans I s) (he : enabled s e) :
    0<billWidth I B d e := by
  have h₀ := tickets_pos B h he false
  have h₁ := tickets_pos B h he true
  unfold billWidth
  split
  · omega
  exact tickets_pos B h he _

theorem distinct_rows (hv : valid I B P d C) (hc : C<d.offset+d.mass) (hne : e≠f) :
    Disjoint (rows I e) (rows I f) := by
  simp only [Finset.disjoint_left,in_row]
  exact fun _ h h' => hne (split_row hv hc h h')

theorem distinct_tickets (hv : valid I B P d C) (hne : z≠u) (e f : Bool) :
    Disjoint (tickets I B e z) (tickets I B f u) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨m,hm,rfl⟩ := in_ticket.mp hj
  obtain ⟨n,hn,hh⟩ := in_ticket.mp hj'
  exact hne (reuse_tag hv hm hn hh.symm)

theorem separate_tickets (hv : valid I B P d C) (hc : C<d.offset+1/2) (hne : e≠f)
    (hz : activeSign d z) : Disjoint (tickets I B e z) (tickets I B f z) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨m,hm,rfl⟩ := in_ticket.mp hj
  obtain ⟨n,hn,hh⟩ := in_ticket.mp hj'
  exact hne (reuse_method hv hc hm hn hz hh.symm)

end TicketRows

section TicketQuota

variable {M K : Type} [Fintype M] {I : Panel M} {B : Book M K}
    {P : Model} {d : Profile} {s : Bool} {C : ℝ}

theorem apart_card {A : Type} [Fintype A] {S T : Finset A} (h : Disjoint S T) :
    S.card+T.card≤Fintype.card A := by
  classical
  rw [←Finset.card_union_of_disjoint h]
  exact Finset.card_le_univ _

theorem row_cap (hv : valid I B P d C) (hc : C<d.offset+d.mass) :
    (rows I false).card+(rows I true).card≤Fintype.card M :=
  apart_card (distinct_rows hv hc Bool.false_ne_true)

variable [Fintype K]

theorem lane_cap (hv : valid I B P d C) (e : Bool) (z : Bool) :
    (tickets I B e z).card+(tickets I B e (!z)).card≤Fintype.card K :=
  apart_card (distinct_tickets hv (Bool.not_eq_not.mpr rfl) e e)

theorem single_cap (h : spans I s) (hv : valid I B P d C) :
    billWidth I B d true+1≤Fintype.card K := by
  have he : enabled s true := Or.inr rfl
  unfold billWidth
  split
  · have hh := lane_cap hv true false
    simp only [Bool.not_false] at hh
    have hp := tickets_pos B h he true
    omega
  have hh := lane_cap hv true d.s
  have hp := tickets_pos B h he (!d.s)
  omega

theorem cap_split_mono {z : Bool} (h : spans I true)
    (hv : valid I B P (mono z) C) (hc : C<(mono z).offset+1/2) :
    (tickets I B true z).card+1+(tickets I B false z).card≤Fintype.card K := by
  classical
  have hs := separate_tickets hv hc Bool.false_ne_true (z:=z) (Or.inr rfl)
  have ht : Disjoint (tickets I B true z∪tickets I B false z) (tickets I B true (!z)) :=
    Finset.disjoint_union_left.mpr ⟨distinct_tickets hv (Bool.not_eq_not.mpr rfl) _ _,
      distinct_tickets hv (Bool.not_eq_not.mpr rfl) _ _⟩
  have hu := apart_card ht
  rw [Finset.card_union_of_disjoint hs.symm] at hu
  have hp := tickets_pos B h (show enabled true true from Or.inr rfl) (!z)
  omega

theorem cap_split_dual (hv : valid I B P d C) (hd : d.both=true)
    (hc : C<d.offset+1/2) :
    ((tickets I B true false).card+(tickets I B true true).card)+
      ((tickets I B false false).card+(tickets I B false true).card)≤Fintype.card K := by
  classical
  have hq (z : Bool) := separate_tickets hv hc (Ne.symm Bool.false_ne_true)
    (z:=z) (Or.inl hd)
  have hr : Disjoint (tickets I B true false∪tickets I B false false)
      (tickets I B true true∪tickets I B false true) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨distinct_tickets hv Bool.false_ne_true _ _,distinct_tickets hv Bool.false_ne_true _ _⟩,
      Finset.disjoint_union_right.mpr
      ⟨distinct_tickets hv Bool.false_ne_true _ _,distinct_tickets hv Bool.false_ne_true _ _⟩⟩
  have hu := apart_card hr
  rw [Finset.card_union_of_disjoint (hq false),Finset.card_union_of_disjoint (hq true)] at hu
  omega

theorem same_capacity (h : spans I s) (hv : valid I B P d C) (hc : C<d.offset+1/2) :
    capacity s d (billWidth I B d)≤Fintype.card K := by
  cases s
  · simpa [capacity,reserve] using single_cap h hv
  rcases d with ⟨b,z⟩
  cases b
  · simpa [capacity,reserve,billWidth,mono] using cap_split_mono (z:=z) h hv hc
  have hu := cap_split_dual hv rfl hc
  have hp := tickets_pos B h (show enabled true true from Or.inr rfl) true
  have hp' := tickets_pos B h (show enabled true false from Or.inl rfl) true
  simp only [capacity,reserve,billWidth,ite_true]
  omega

end TicketQuota

section Foci

variable {M K : Type} [Fintype M] {I : Panel M} {B : Book M K}
    {P : Model} {d : Profile} {s e : Bool} {C x : ℝ} {m : M}

def actual (B : Book M K) (m : M) (z : Bool) := (B.act (B.put m z)).focus

def foci (B : Book M K) (h : spans I s) (he : enabled s e) (z : Bool) : Rack where
  pts := (tickets I B e z).image fun j => (B.act j).focus
  live := (tickets_live B h he z).image _
  safe := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact (B.act j).hfocus

theorem actual_mem (B : Book M K) (h : spans I s) (he : enabled s e)
    (hm : I.active m e) (z : Bool) :
    actual B m z∈(foci B h he z).pts :=
  Finset.mem_image.mpr ⟨B.put m z,in_ticket.mpr ⟨m,hm,rfl⟩,rfl⟩

theorem foci_size (B : Book M K) (h : spans I s) (he : enabled s e) (z : Bool) :
    (foci B h he z).size≤(tickets I B e z).card := Finset.card_image_le

def rackAt (B : Book M K) (d : Profile) (h : spans I s) (he : enabled s e) (i : Bool) :=
  foci B h he (d.lane i)

theorem rack_same (B : Book M K) (h : spans I s) (he : enabled s e)
    (hd : d.both=false) : rackAt B d h he false=rackAt B d h he true := by
  simp [rackAt,Profile.lane,hd]

theorem rack_size (B : Book M K) (d : Profile) (h : spans I s) (he : enabled s e) :
    slots d.both (rackAt B d h he false) (rackAt B d h he true)≤billWidth I B d e := by
  rcases d with ⟨b,z⟩
  cases b <;> simp only [slots,billWidth,rackAt,Profile.lane,Bool.false_eq_true,ite_false,ite_true]
  · exact foci_size B h he z
  exact Nat.sub_le_sub_right (Nat.add_le_add (foci_size B h he false) (foci_size B h he true)) 1

def priceScale (P : Model) (d : Profile) := d.mass*P.β

def realized (P : Model) (d : Profile) (B : Book M K) (m : M) (x : ℝ) :=
  lens (actual B m (d.lane false)) (actual B m (d.lane true)) (P.shape x)

def paidFloor (P : Model) (d : Profile) (n : ℕ) :=
  d.offset+priceScale P d*floorCost d.both n

theorem price_pos (P : Model) (d : Profile) : 0<priceScale P d :=
  mul_pos (mass_pos d).1 P.weight

theorem price_cap (P : Model) (d : Profile) : priceScale P d≤1/16 :=
  (mul_le_of_le_one_left P.weight.le (mass_pos d).2.1).trans (weight_cap P)

omit [Fintype M] in
theorem lens_price (P : Model) (d : Profile) (B : Book M K) (m : M) (x : ℝ) (e : Bool) :
    d.offset+((B.start m).val-x)^2+priceScale P d*realized P d B m x≤B.bill P d x e m := by
  simp only [Book.bill,charge,fair,priceScale,realized,lens,actual,Model.toll]
  have hh (i : Bool) := mul_nonneg (mass_pos d).1.le
    (sq_nonneg ((B.act (B.put m (d.lane i))).route-sg e*sg (d.lane i)))
  linarith only [hh false,hh true]

end Foci

section FloorLaw

variable {P : Model} {d : Profile} {C : ℝ} {s e : Bool} {n : ℕ}

theorem shape_continuous (P : Model) : Continuous P.shape := by
  unfold Model.shape
  fun_prop (disch:=first | exact pow_ne_zero _ (pivot_pos P).ne' | positivity)

theorem shape_onto (P : Model) {t : ℝ} (ht : bounded t) :
    ∃ x,unitPt x ∧ P.shape x=t := by
  have h : t∈Set.Icc (P.shape 0) (P.shape P.c) := by
    rw [shape_edge,shape_center]
    exact ht
  obtain ⟨x,hh,rfl⟩ := intermediate_value_Icc (pivot_pos P).le
    (shape_continuous P).continuousOn h
  exact ⟨x,⟨hh.1,hh.2.trans P.right.le⟩,rfl⟩

def ceilingAt (P : Model) (d : Profile) (C : ℝ) := (C-d.offset)/priceScale P d

theorem ceiling_exact (P : Model) (d : Profile) (C : ℝ) :
    priceScale P d*ceilingAt P d C=C-d.offset := by
  rw [ceilingAt,mul_div_cancel₀ _ (price_pos P d).ne']

theorem floor_cap (P : Model) (d : Profile) (hn : 0<n) :
    paidFloor P d n≤d.offset+1/16 :=
  add_le_add_right (le_trans (mul_le_of_le_one_right (price_pos P d).le (cap_floor _ hn))
    (price_cap P d)) _

theorem floor_drops (P : Model) (d : Profile) (hn : 0<n) :
    paidFloor P d (n+1)<paidFloor P d n :=
  add_lt_add_right (mul_lt_mul_of_pos_left (floor_descend _ hn) (price_pos P d)) _

theorem floor_order (P : Model) (d : Profile) {i : ℕ} (hi : 0< i) (h : i≤n) :
    paidFloor P d n≤paidFloor P d i :=
  add_le_add_right (mul_le_mul_of_nonneg_left (floor_antitone _ hi h) (price_pos P d).le) _

variable {M K : Type} [Fintype M] {I : Panel M} {B : Book M K}

theorem rack_sweep (h : spans I s) (hv : valid I B P d C) (he : enabled s e) :
    sweeps (rackAt B d h he false) (rackAt B d h he true) (ceilingAt P d C) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := shape_onto P ht
  obtain ⟨m,hm⟩ := h e he x hx
  refine ⟨_,actual_mem B h he hm.1 (d.lane false),_,actual_mem B h he hm.1 (d.lane true),?_⟩
  change realized P d B m x≤_
  apply (mul_le_mul_iff_right₀ (price_pos P d)).mp
  rw [ceiling_exact]
  linarith only [lens_price P d B m x e,holds_pay hv hm,sq_nonneg ((B.start m).val-x)]

theorem quota_floor (h : spans I s) (hv : valid I B P d C) (he : enabled s e)
    (hn : billWidth I B d e≤n) : paidFloor P d n≤C := by
  have hp := (bill_positive B d h he).trans_le hn
  have hf := cover_floor hp (rack_sweep h hv he) (rack_same B h he)
    ((rack_size B d h he).trans hn)
  have hh := mul_le_mul_of_nonneg_left hf (price_pos P d).le
  rw [ceiling_exact] at hh
  unfold paidFloor
  linarith only [hh]

end FloorLaw

section Tier

def tier (s : Bool) (d : Profile) (n : ℕ) := capacity s d (fun _ => n)

def tightTier (s : Bool) (d : Profile) (k n : ℕ) :=
  0<n ∧ tier s d n≤k ∧ k<tier s d (n+1)

variable {M K : Type} [Fintype M] {I : Panel M} {B : Book M K}
    {P : Model} {d : Profile} {s e : Bool} {C : ℝ} {i n : ℕ}

theorem tier_mono (s : Bool) (d : Profile) {N : Budget} (h : ∀ e,enabled s e → n≤N e) :
    tier s d n≤capacity s d N := by
  cases s
  · simp [tier,capacity,reserve,h true (Or.inr rfl)]
  simp only [tier,capacity,reserve,ite_true]
  exact Nat.add_le_add (Nat.add_le_add_right (h _ (Or.inl rfl)) _)
    (Nat.add_le_add_right (h _ (Or.inl rfl)) _)

theorem tier_room {N : Budget} (h : capacity s d N<tier s d (n+1)) :
    ∃ e, enabled s e ∧ N e≤n := by
  by_contra! hh
  exact h.not_ge (tier_mono _ _ hh)

theorem paid_allocation [Fintype K] (h : spans I s) (hv : valid I B P d C)
    (hn : 0<n) (hk : Fintype.card K<tier s d (n+1)) :
    paidFloor P d n≤C := by
  by_contra! hf
  have hc : C<d.offset+1/2 := by linarith only [hf,floor_cap P d hn]
  obtain ⟨_,he,hh⟩ := tier_room ((same_capacity h hv hc).trans_lt hk)
  exact hf.not_ge (quota_floor h hv he hh)

theorem no_smaller (h : spans I s) (hv : valid I B P d C)
    (he : enabled s e) (hh : C<paidFloor P d i) : i<billWidth I B d e := by
  by_contra! h'
  exact hh.not_ge (quota_floor h hv he h')

theorem exhaust [Fintype K] (h : spans I s) (hv : valid I B P d C)
    (hc : C<d.offset+1/2) (hk : Fintype.card K≤tier s d n)
    (hl : ∀ f,enabled s f → n≤billWidth I B d f) (he : enabled s e) :
    billWidth I B d e=n := by
  have hw := (same_capacity h hv hc).trans hk
  have h₁ := hl true (Or.inr rfl)
  cases s
  · have hz := he.resolve_left Bool.false_ne_true
    subst e
    simp only [capacity,tier,reserve,Bool.false_eq_true,ite_false] at hw
    omega
  have h₀ := hl false (Or.inl rfl)
  simp only [tier,capacity,reserve,ite_true] at hw
  cases e <;> omega

theorem tier_eq (d : Profile) (n : ℕ) :
    tier false d n=n+1 ∧ tier true d n=2*n+1+(if d.both then 1 else 0) := by
  simp [tier,capacity,reserve]
  omega

end Tier

section PaymentDevice

variable {M K L : Type} [Fintype M] [Fintype K] [Fintype L]
    {P : Model} {d : Profile} {s online : Bool} {C : ℝ}
    {n : ℕ} {D : Device M K L}

theorem offset_le (d : Profile) : d.offset≤16 := by
  unfold Profile.offset
  split <;> norm_num

theorem cost_below (P : Model) (d : Profile) (hn : 0<n) : paidFloor P d n<31 := by
  linarith only [floor_cap P d hn,offset_le d]

omit [Fintype L] in
theorem device_floor (h : serves online s P C D) (hd : compatible D d)
    (hn : 0<n) (hk : Fintype.card K<tier s d (n+1)) : paidFloor P d n≤C := by
  by_contra! he
  obtain ⟨I,hh,_,hv⟩ := build_certificate h hd (he.trans (cost_below P d hn))
  exact he.not_ge (paid_allocation hh hv hn hk)

omit [Fintype L] in
theorem paid_double (h : serves online s P C D)
    (hn : 0<n) (hk : Fintype.card K<tier s double (n+1)) :
    paidFloor P double n≤C :=
  device_floor h (Or.inl rfl) hn hk

theorem paid_single (h : serves online s P C D) (hl : Fintype.card L=3)
    (hn : 0<n) (hk : Fintype.card K<tier s (mono true) (n+1)) :
    paidFloor P (mono true) n≤C := by
  obtain ⟨z,hz⟩ := not_full D (by omega)
  exact device_floor (d:=mono z) h (Or.inr hz) hn hk

end PaymentDevice

end Feedback

#print axioms Feedback.holds_in
#print axioms Feedback.holds_pay
#print axioms Feedback.holds_left
#print axioms Feedback.same_panel
#print axioms Feedback.split_row
#print axioms Feedback.lane_toll
#print axioms Feedback.route_precision
#print axioms Feedback.reuse_tag
#print axioms Feedback.reuse_method
#print axioms Feedback.in_row
#print axioms Feedback.in_ticket
#print axioms Feedback.rows_live
#print axioms Feedback.tickets_live
#print axioms Feedback.tickets_pos
#print axioms Feedback.bill_positive
#print axioms Feedback.distinct_rows
#print axioms Feedback.distinct_tickets
#print axioms Feedback.separate_tickets
#print axioms Feedback.apart_card
#print axioms Feedback.row_cap
#print axioms Feedback.lane_cap
#print axioms Feedback.single_cap
#print axioms Feedback.cap_split_mono
#print axioms Feedback.cap_split_dual
#print axioms Feedback.same_capacity
#print axioms Feedback.actual_mem
#print axioms Feedback.foci_size
#print axioms Feedback.rack_same
#print axioms Feedback.rack_size
#print axioms Feedback.price_pos
#print axioms Feedback.price_cap
#print axioms Feedback.lens_price
#print axioms Feedback.shape_continuous
#print axioms Feedback.shape_onto
#print axioms Feedback.ceiling_exact
#print axioms Feedback.floor_cap
#print axioms Feedback.floor_drops
#print axioms Feedback.floor_order
#print axioms Feedback.rack_sweep
#print axioms Feedback.quota_floor
#print axioms Feedback.tier_mono
#print axioms Feedback.tier_room
#print axioms Feedback.paid_allocation
#print axioms Feedback.no_smaller
#print axioms Feedback.exhaust
#print axioms Feedback.tier_eq
#print axioms Feedback.offset_le
#print axioms Feedback.cost_below
#print axioms Feedback.device_floor
#print axioms Feedback.paid_double
#print axioms Feedback.paid_single
