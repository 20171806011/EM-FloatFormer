import TwoSmallBudgets

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section HalfWire

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem split_trigger (F : Fog J H) {D : VectorTables J M K L} {m : M}
    (h : fogCost F (vectorRow D m)<baseW F) :
    ∃ r,exitAt D m r true≠exitAt D m r false := by
  by_contra! hh
  exact (not_le.mpr h)
    ((le_fair (fun r => side_loop F (hh r))).trans (missing_sideW F D m))

theorem diff_tag {u : L → Bool} {r : Bool} {l k : L} (h : u l=r) (g : u k= !r) :
    l≠k := by
  intro he
  rw [he,g] at h
  cases r <;> contradiction

theorem belongs [Fintype L] (hl : Fintype.card L≤3) {u : L → Bool} {r : Bool}
    {a : Bool → L} (ha : a true≠a false) (hu : ∀ y,u (a y)=r)
    {l k : L} (hr : u l=r) (hs : u k= !r) : l=a true ∨ l=a false := by
  by_contra! hn
  let p (b : Bool) := if b then l else k
  have ht : ∀ y z,a y≠p z := by
    intro y z
    cases z
    · exact diff_tag (hu y) hs
    cases y
    · exact Ne.symm hn.2
    exact Ne.symm hn.1
  exact diff_tag hr hs (pair_of_three hl ha ht)

theorem same_two_means (g : L → ℝ) {p q : Bool → L} (hd : q true≠q false)
    (h : ∀ y,q y=p true ∨ q y=p false) :
    fair (fun y => g (q y))=fair (fun y => g (p y)) := by
  rw [fair,fair]
  rcases h true with a|a <;> rcases h false with b|b
  · exact (hd (a.trans b.symm)).elim
  · rw [a,b]
  · rw [a,b,add_comm]
  exact (hd (a.trans b.symm)).elim

variable {D : VectorTables J M K L} {r : Bool} {m n : M}

theorem opposite_loop [Fintype L] (hl : Fintype.card L≤3) (hu : uniformU D m)
    (hv : uniformU D n) (h : exitAt D m r true≠exitAt D m r false) :
    exitAt D n (!r) true=exitAt D n (!r) false :=
  pair_of_three hl h (fun y z => diff_tag (hu r y) (hv (!r) z))

def busAmp (D : VectorTables J M K L) (j : K) := radialMean (powerPair (vectorPair D j))

theorem active_amp [Fintype L] (hl : Fintype.card L≤3) (hu : uniformU D m)
    (hv : uniformU D n) (h : exitAt D m r true≠exitAt D m r false)
    (hn : exitAt D n r true≠exitAt D n r false) :
    busAmp D (gateAt D n r)=busAmp D (gateAt D m r) :=
  same_two_means (bookAmp D) (p:=exitAt D m r) hn
    (fun y => belongs hl h (hu r) (hv r y) (hu (!r) true))

theorem gate_disjoint (hu : uniformU D m) (hv : uniformU D n) (r : Bool) :
    gateAt D n r≠gateAt D m (!r) := by
  intro h
  exact diff_tag (hv r true) (hu (!r) true) (congrArg (fun j => D.save j true) h)

end HalfWire

section HalfFee

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def halfFee (F : Fog J H) (p : ℝ) (v : Plane (Option J)) :=
  baseW F+p^2/2-⟪flatLift (fogMean F),v⟫_ℝ

def oneBranch (online : Bool) (W : List I → Fog J H) (M K : Type) (E : ℝ) :=
  ∃ (f : List I → M) (route : M → K) (idle : K) (p : ℝ) (v : K → Plane (Option J)),
    writes online f ∧ (∀ w,route (f w)≠idle) ∧ 0≤p ∧
      (∀ j,‖v j‖≤p) ∧ ∀ w,halfFee (W w) p (v (route (f w)))≤E

open Classical in
def activePoint (D : VectorTables J M K L) (r : Bool) (p : ℝ) (j : K) :=
  if busAmp D j=p then paidPoint r (D.second j) (vectorPair D j)
  else quietAxis J p

theorem active_norm (D : VectorTables J M K L) (r : Bool) {p : ℝ} (hp : 0≤p) (j : K) :
    ‖activePoint D r p j‖≤p := by
  unfold activePoint
  split
  next h => exact (paid_norm _ _ _).trans_eq h
  exact (quiet_norm hp).le

theorem loop_bill (F : Fog J H) {D : VectorTables J M K L} {m : M} {r : Bool}
    (he : exitAt D m r true=exitAt D m r false) : baseW F≤sideBill F D m r := by
  rw [side_formula]
  have hu : 0≤sideU D m r := u_nonnegative _ _
  have hd := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (side_cap D m r)
  rw [side_abs,sq_abs] at hd
  linarith only [side_loop F he,hu,hd]

theorem active_bill (F : Fog J H) (D : VectorTables J M K L) (m : M)
    (r : Bool) {p : ℝ} (hp : 4≤p ∧ p≤5)
    (h : exitAt D m r true≠exitAt D m r false → busAmp D (gateAt D m r)=p) :
    baseW F+p^2-2*⟪flatLift (fogMean F),activePoint D r p (gateAt D m r)⟫_ℝ≤sideBill F D m r := by
  unfold activePoint
  split
  next he =>
    have hh := paid_charge F (side_cap D m r) (side_oriented D m r)
      (D.second (gateAt D m r)) (vectorPair D (gateAt D m r))
    rw [sq_mean] at hh
    rw [←he,busAmp,sideBill]
    linarith only [hh,show 0≤radialSpread (powerPair (vectorPair D (gateAt D m r)))
      from sq_nonneg _]
  next he =>
    have hh := loop_bill F (not_ne_iff.mp (mt h he))
    rw [quiet_inner]
    linarith only [hh,mul_nonneg (show 0≤p by linarith only [hp.1])
      (show 0≤8-p by linarith only [hp.2])]

theorem two_bills (F : Fog J H) (D : VectorTables J M K L) (m : M) (r : Bool) :
    2*fogCost F (vectorRow D m)=sideBill F D m r+sideBill F D m (!r) := by
  cases r <;> rw [side_risk,fair] <;> simp only [Bool.not_false,Bool.not_true] <;> ring

end HalfFee

section HalfLower

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem half_necessary [Fintype K] [Fintype L] {online : Bool} {W : List I → Fog J H}
    {E : ℝ} (hk : 2≤Fintype.card K) (hl : Fintype.card L≤3)
    (h : fogFits online W M K L E) : oneBranch online W M K E := by
  obtain ⟨f,D,hf,hd⟩ := h
  by_cases hs : ∀ w,baseW (W w)-8≤E
  · obtain ⟨i⟩ := pair_embed hk
    refine ⟨f,fun _ => i true,i false,4,fun _ => quietAxis J 4,hf,
      fun _ he => Bool.false_ne_true (i.injective he.symm),by norm_num,
      fun _ => (quiet_norm (by norm_num)).le,fun w => ?_⟩
    rw [halfFee,quiet_inner]
    linarith only [hs w]
  push Not at hs
  obtain ⟨u,hu⟩ := hs
  have hc : E≤17 := by linarith only [hu,(base_range (W u)).2]
  have hg (w : List I) := three_signs hl (W w) ((hd w).trans hc)
  obtain ⟨r,hr⟩ := split_trigger (W u) ((hd u).trans_lt (by linarith only [hu]))
  let p := busAmp D (gateAt D (f u) r)
  have hp : 4≤p ∧ p≤5 := paid_bounds _
  have hz : 0≤p := by linarith only [hp.1]
  refine ⟨f,(fun m => gateAt D m r),gateAt D (f u) (!r),p,activePoint D r p,hf,
    fun w => gate_disjoint (hg u) (hg w) r,hz,active_norm D r hz,fun w => ?_⟩
  have ha := active_bill (W w) D (f w) r hp (active_amp hl (hg u) (hg w) hr)
  have hb := loop_bill (W w) (opposite_loop hl (hg u) (hg w) hr)
  rw [halfFee]
  linarith only [ha,hb,two_bills (W w) D (f w) r,hd w]

def oneWire (route : M → K) : Wiring M K Unit where
  pick m _ := route m
  tag _ := true
  last _ _ := ()
  key _ := (true,true)

theorem one_cones (route : M → K) (X : Yard J K Unit) :
    cones (oneWire route) X ↔ (∀ j,‖X.1 j‖≤X.2 ()) ∧ 0≤X.2 () := by
  simp [cones,capAvg,oneWire,fair_const]
  exact fun _ => ⟨fun h => h (),fun h _ => h⟩

theorem one_cost (F : Fog J H) (route : M → K) (X : Yard J K Unit) (m : M) :
    halfFee F (X.2 ()) (X.1 (route m))=
      (baseW F+fogCone (oneWire route) X F m)/2 := by
  simp only [fog_cone_formula,halfFee,flatLift,baseW,capAvg,oneWire,fair_const]
  ring

end HalfLower

section HalfUpper

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {route : M → K} {X : Yard J K Unit}

def shortBook (J : Type) [Fintype J] (p : ℝ) : Option Bool → VectorReply J
  | none => socketReply J false false 0
  | some y => socketReply J true y p

open Classical in
def shortTables (hx : cones (oneWire route) X) (idle : K) (k : Option Bool ↪ L) :
    VectorTables J M K L where
  first _ := axis
  hand m z := if z then route m else idle
  second := radialCommand hx
  save j y := k (if j=idle then none else some y)
  decode l := shortBook J (X.2 ()) (Function.invFun k l)

theorem short_test (hx : cones (oneWire route) X) {idle : K} (k : Option Bool ↪ L)
    {m : M} (hm : route m≠idle) :
    vectorPair (shortTables hx idle k) (route m)=
      (fun y => socketReply J true y (X.2 ())) ∧
    vectorPair (shortTables hx idle k) idle=(fun y => socketReply J false y 0) := by
  have hk (q : Option Bool) : Function.invFun k (k q)=q :=
    Function.leftInverse_invFun k.injective q
  constructor
  · funext y
    simp only [vectorPair,shortTables,ite_eq_right hm,hk,shortBook]
  funext y
  simp [vectorPair,shortTables,hk,shortBook,socketReply]

theorem short_cost (hx : cones (oneWire route) X) {idle : K} (k : Option Bool ↪ L)
    {m : M} (hm : route m≠idle) (t : Facing J) :
    bladeCost t (vectorRow (shortTables hx idle k) m)≤
      25+(X.2 ())^2/2-⟪targetPlane t,X.1 (route m)⟫_ℝ := by
  obtain ⟨ha,hb⟩ := short_test hx k hm
  have ht := radial_hit hx (route m) t
  have hp : ⟪targetPlane t,X.1 (route m)⟫_ℝ≤
      X.2 ()*response t (sg true) (radialCommand hx (route m)) none := by
    simpa only [oneWire,capAvg,fair_const] using ht
  rw [blade_decomposition,fair]
  change (bladeLane t (sg false*1) (radialCommand hx idle)
      (vectorPair (shortTables hx idle k) idle)+
      bladeLane t (sg true*1) (radialCommand hx (route m))
      (vectorPair (shortTables hx idle k) (route m)))/2≤_
  rw [ha,hb,mul_one,mul_one,vector_radial_bill,vector_radial_bill]
  simp only [radialMean,radialSpread,fair_const]
  linarith only [hp]

theorem short_fog (hx : cones (oneWire route) X) {idle : K} (k : Option Bool ↪ L)
    {m : M} (hm : route m≠idle) (F : Fog J H) :
    fogCost F (vectorRow (shortTables hx idle k) m)≤halfFee F (X.2 ()) (X.1 (route m)) := by
  have hh := fog_mono F (fun i => short_cost hx k hm (F.pole i))
  rw [fog_sub,fog_const,fog_linear] at hh
  rw [fog_cost_formula,halfFee,fogOffset,baseW,flatLift]
  linarith only [hh]

theorem short_suffices [Fintype L] {W : List I → Fog J H} {online : Bool} {E : ℝ}
    (hl : 3≤Fintype.card L) (h : oneBranch online W M K E) : fogFits online W M K L E := by
  obtain ⟨f,j,k,p,v,hf,hj,hp,hv,hc⟩ := h
  have hx : cones (oneWire j) (v,(fun _ : Unit => p)) :=
    (one_cones _ _).mpr ⟨hv,hp⟩
  have hl' : Fintype.card (Option Bool)≤Fintype.card L := by
    rw [Fintype.card_option,Fintype.card_bool]
    exact hl
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le hl'
  exact ⟨f,shortTables hx k q,hf,fun w => (short_fog hx q (hj w) _).trans (hc w)⟩

theorem public_three_last [Fintype K] [Fintype L] (online : Bool) (W : List I → Fog J H)
    (M : Type) (hk : 2≤Fintype.card K) (hl : Fintype.card L=3) (E : ℝ) :
    fogFits online W M K L E ↔ oneBranch online W M K E :=
  ⟨half_necessary hk hl.le,short_suffices hl.ge⟩

end HalfUpper

section HalfPrice

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {S : Type} [Fintype S] (route : M → K) (u : S → M) (F : S → Fog J H) (w : S → ℝ)
variable [Fintype K]

def halfValue :=
  (25-hiddenAllowance F w+fogValue (oneWire route) u F w)/2

theorem half_value_formula (hw : distribution w) :
    halfValue route u F w=25-hiddenAllowance F w-
      (∑ j,‖gateVector (oneWire route) (fun q : S × H => u q.1) (actualPole F)
        (disintegrate F w) j‖)^2/2 := by
  let m := fun q : S × H => u q.1
  have hp := joint_weights F w hw
  have him := weight_total (oneWire route) m _ hp
  have hi := share_total (oneWire route).last
    (fun j => ‖gateVector (oneWire route) m (actualPole F) (disintegrate F w) j‖)
  simp only [Fintype.sum_unique] at him hi
  show (25-hiddenAllowance F w+
      (dualValue (oneWire route) m (actualPole F) (disintegrate F w)-hiddenAllowance F w))/2=_
  rw [dualValue,Fintype.sum_unique,him,nameSignal,hi]
  change _=25-hiddenAllowance F w-
    (∑ j,‖gateVector (oneWire route) m (actualPole F) (disintegrate F w) j‖)^2/2
  ring

omit [Fintype K] in
theorem half_average (hw : distribution w) (X : Yard J K Unit) :
    (∑ i,w i*halfFee (F i) (X.2 ()) (X.1 (route (u i))))=
      (25-hiddenAllowance F w+∑ i,w i*fogCone (oneWire route) X (F i) (u i))/2 := by
  have he (i : S) : baseW (F i)=25-fogOffset (F i) := by rw [baseW,fogOffset];ring
  simp only [one_cost _ route X,he,←mul_div_assoc,mul_add,mul_sub,
    ←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    hw.2,one_mul,hiddenAllowance]

theorem half_floor (hw : distribution w) {X : Yard J K Unit} (h : cones (oneWire route) X) :
    halfValue route u F w≤∑ i,w i*halfFee (F i) (X.2 ()) (X.1 (route (u i))) := by
  rw [halfValue,half_average route u F w hw]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (fog_value_floor (oneWire route) u F w hw h)) (by norm_num)

theorem half_attained (hw : distribution w) :
    ∃ X∈pocket J (oneWire route),
      (∑ i,w i*halfFee (F i) (X.2 ()) (X.1 (route (u i))))=halfValue route u F w := by
  obtain ⟨X,hx,hv⟩ := fog_value_exact (oneWire route) u F w hw
  exact ⟨X,hx,(half_average route u F w hw X).trans (by rw [hv];rfl)⟩

end HalfPrice

section HalfDual

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {A : Type} [Fintype K]

def halfPrices (j : M → K) (u : A → M) (F : A → Fog J H) (E : ℝ) :=
  ∀ s : Finset A,∀ w : (↥s) → ℝ,distribution w →
    halfValue j (fun i => u i.val) (fun i => F i.val) w≤E

omit [Fintype K] in
theorem half_jensen (F : Fog J H) (j : M → K) (m : M)
    (X Y : Yard J K Unit) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (he : a+b=1) :
    halfFee F ((a • X+b • Y).2 ()) ((a • X+b • Y).1 (j m))≤
      a*halfFee F (X.2 ()) (X.1 (j m))+b*halfFee F (Y.2 ()) (Y.1 (j m)) := by
  rw [one_cost _ j (a • X+b • Y),one_cost _ j X,one_cost _ j Y]
  linarith only [congrArg (fun u => u*baseW F) he,fog_cone_jensen (oneWire j) F m X Y ha hb he]

theorem half_adequate {j : M → K} {u : A → M} {F : A → Fog J H} {E : ℝ}
    (h : halfPrices j u F E) :
    ∃ X∈pocket J (oneWire j),∀ i,halfFee (F i) (X.2 ()) (X.1 (j (u i)))≤E := by
  refine all_price_tests (X:=Yard J K Unit) (A:=A) (C:=pocket J (oneWire j))
    (fun X i => halfFee (F i) (X.2 ()) (X.1 (j (u i)))) E
    (pocket_compact J (oneWire j)) (pocket_point J _) (pocket_convex J _) ?_
    (fun X _ Y _ _ _ ha hb he i => half_jensen (F i) j (u i) X Y ha hb he) ?_
  · intro i
    unfold halfFee
    fun_prop
  intro s w hw
  obtain ⟨X,hx,he⟩ := half_attained j (fun i : ↥s => u i.val) (fun i => F i.val) w hw
  exact ⟨X,hx,he.trans_le (h s w hw)⟩

theorem half_required {j : M → K} {u : A → M} {F : A → Fog J H} {E : ℝ}
    {p : ℝ} {v : K → Plane (Option J)} (hp : 0≤p) (hv : ∀ k,‖v k‖≤p)
    (he : ∀ i,halfFee (F i) p (v (j (u i)))≤E) : halfPrices j u F E := by
  intro s w hw
  have hx : cones (oneWire j) (v,(fun _ : Unit => p)) :=
    (one_cones _ _).mpr ⟨hv,hp⟩
  refine (half_floor j (fun i : ↥s => u i.val) (fun i => F i.val) w hw hx).trans ?_
  have hh : (∑ i,w i*E)=E := by rw [←Finset.sum_mul,hw.2,one_mul]
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (he i.val) (hw.1 i)).trans_eq hh

theorem public_three_prices [Fintype L] (online : Bool) (W : List I → Fog J H) (M : Type)
    (hk : 2≤Fintype.card K) (hl : Fintype.card L=3) (E : ℝ) :
    fogFits online W M K L E ↔
      ∃ (f : List I → M) (j : M → K) (k : K),writes online f ∧
        (∀ w,j (f w)≠k) ∧ halfPrices j f W E := by
  rw [public_three_last _ _ _ hk hl]
  constructor
  · rintro ⟨f,j,k,p,v,hf,hj,hp,hv,he⟩
    exact ⟨f,j,k,hf,hj,half_required hp hv he⟩
  rintro ⟨f,j,k,hf,hj,hh⟩
  obtain ⟨X,hx,he⟩ := half_adequate hh
  obtain ⟨hv,hp⟩ := (one_cones _ _).mp hx.1
  exact ⟨f,j,k,X.2 (),X.1,hf,hj,hp,hv,he⟩

end HalfDual

end Feedback

#print axioms Feedback.split_trigger
#print axioms Feedback.diff_tag
#print axioms Feedback.belongs
#print axioms Feedback.same_two_means
#print axioms Feedback.opposite_loop
#print axioms Feedback.active_amp
#print axioms Feedback.gate_disjoint
#print axioms Feedback.active_norm
#print axioms Feedback.loop_bill
#print axioms Feedback.active_bill
#print axioms Feedback.two_bills
#print axioms Feedback.half_necessary
#print axioms Feedback.one_cones
#print axioms Feedback.one_cost
#print axioms Feedback.short_test
#print axioms Feedback.short_cost
#print axioms Feedback.short_fog
#print axioms Feedback.short_suffices
#print axioms Feedback.public_three_last
#print axioms Feedback.half_value_formula
#print axioms Feedback.half_average
#print axioms Feedback.half_floor
#print axioms Feedback.half_attained
#print axioms Feedback.half_jensen
#print axioms Feedback.half_adequate
#print axioms Feedback.half_required
#print axioms Feedback.public_three_prices
