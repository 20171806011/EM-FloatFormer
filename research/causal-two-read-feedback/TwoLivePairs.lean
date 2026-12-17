import TwoAllRisks

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ExitBook

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

open Classical in
theorem book_one (u v : L → Bool) (r : Bool) (a : Bool → L)
    (ha : ∀ y,u (a y)=r) (hd : a true≠a false) :
    ∃ (mark : L → Bool) (sample : Bool → L),
      (∀ y,u (sample y)=r ∧ mark (sample y)=y) ∧
      (∀ l k,u l=r → u k=r → v l≠v k → mark l=v l) := by
  by_cases h : ∃ i j,u i=r ∧ u j=r ∧ v i=true ∧ v j=false
  · obtain ⟨i,j,hi,hj,hv,hw⟩ := h
    exact ⟨v,fun y => if y then i else j,fun y => by cases y <;> simp [hi,hj,hv,hw],
      fun _ _ _ _ _ => rfl⟩
  refine ⟨fun l => decide (l=a true),a,fun y => ⟨ha y,?_⟩,?_⟩
  · cases y <;> simp [Ne.symm hd]
  intro l k hl hk hv
  cases he : v l <;> cases ht : v k
  · exact (hv (he.trans ht.symm)).elim
  · exact (h ⟨k,l,hk,hl,ht,he⟩).elim
  · exact (h ⟨l,k,hl,hk,he,ht⟩).elim
  exact (hv (he.trans ht.symm)).elim

structure ExitBook (D : VectorTables J M K L) where
  mark : L → Bool
  sample : Bool → Bool → L
  keyed : ∀ r y,uTag D (sample r y)=r ∧ mark (sample r y)=y
  keeps : ∀ l k,uTag D l=uTag D k → wTag D l≠wTag D k → mark l=wTag D l

theorem book_exists (F : Fog J H) {D : VectorTables J M K L} {m : M}
    (hu : uniformU D m) (h : fogCost F (vectorRow D m)<9*‖fogMean F‖^2) :
    Nonempty (ExitBook D) := by
  choose mark sample hh he using fun r =>
    book_one (uTag D) (wTag D) r (exitAt D m r) (hu r) (no_loop_better F h r)
  refine ⟨⟨fun l => mark (uTag D l) l,sample,fun r y => ⟨(hh r y).1,?_⟩,
    fun l k h₁ h₂ => he _ l k rfl h₁.symm h₂⟩⟩
  rw [(hh r y).1]
  exact (hh r y).2

def currentSign (D : VectorTables J M K L) (j : K) := uTag D (D.save j true)
def swaps (D : VectorTables J M K L) (j : K) := wTag D (D.save j true)
def clearPair (D : VectorTables J M K L) (j : K) :=
  uTag D (D.save j true)=uTag D (D.save j false) ∧
  wTag D (D.save j true)≠wTag D (D.save j false)

theorem fair_flip (p : Bool → ℝ) (u : Bool) :
    fair (fun y => p (polarity u y))=fair p := by
  cases u <;> simp [fair,polarity,add_comm]

theorem book_marked (D : VectorTables J M K L) (B : ExitBook D) {j : K} (h : clearPair D j)
    (y : Bool) :
    uTag D (D.save j (polarity (swaps D j) y))=currentSign D j ∧
    B.mark (D.save j (polarity (swaps D j) y))=y := by
  have ht := B.keeps _ _ h.1 h.2
  have hf := B.keeps _ _ h.1.symm (Ne.symm h.2)
  have hu := h.1
  have hv := h.2
  unfold swaps currentSign
  cases he : wTag D (D.save j true) <;> cases hw : wTag D (D.save j false) <;>
    cases y <;> simp_all [polarity]

end ExitBook

section LivePairs

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def quietAxis (J : Type) [Fintype J] (p : ℝ) : Plane (Option J) := liftPlane p 0

theorem quiet_norm {p : ℝ} (hp : 0≤p) : ‖quietAxis J p‖=p := by
  rw [←sq_eq_sq₀ (norm_nonneg _) hp,quietAxis,lift_sq,norm_zero]
  ring

theorem quiet_inner (F : Fog J H) (p : ℝ) :
    ⟪flatLift (fogMean F),quietAxis J p⟫_ℝ=4*p := by
  simp [flatLift,quietAxis,lift_inner]

theorem quiet_upper (p : Bool → ℝ) (hp : ∀ y,4≤p y ∧ p y≤5) :
    fair (fun y => p y^2)-8*fair p≤ -15 := by
  have he (y : Bool) : p y^2-8*p y≤ -15 := by
    linarith only [mul_nonneg (sub_nonneg.mpr (hp y).1) (sub_nonneg.mpr (hp y).2),(hp y).2]
  rw [fair,fair]
  linarith only [he true,he false]

variable {D : VectorTables J M K L}

open Classical in
def liveWiring (B : ExitBook D) : Wiring M K L where
  pick := gateAt D
  tag := currentSign D
  last j y := if clearPair D j then D.save j (polarity (swaps D j) y) else B.sample (currentSign D j) y
  key l := (uTag D l,B.mark l)

theorem live_keyed (B : ExitBook D) {m : M} (hu : uniformU D m) : keyed (liveWiring B) m := by
  intro r
  have he : currentSign D (gateAt D m r)=r := hu r true
  refine ⟨he,fun y => ?_⟩
  simp only [liveWiring]
  split
  next h =>
    have ht := book_marked D B h y
    exact Prod.ext (ht.1.trans he) ht.2
  have ht := B.keyed (currentSign D (gateAt D m r)) y
  exact Prod.ext (ht.1.trans he) ht.2

def bookAmp (D : VectorTables J M K L) (l : L) := nameAmp (D.decode l).w

open Classical in
def liveYard (B : ExitBook D) : Yard J K L :=
  (fun j => if clearPair D j then paidPoint (currentSign D j) (D.second j) (vectorPair D j)
    else quietAxis J (capAvg (liveWiring B) (bookAmp D) j),bookAmp D)

theorem clear_mean (B : ExitBook D) {j : K} (h : clearPair D j) (f : ℝ → ℝ) :
    capAvg (liveWiring B) (fun l => f (bookAmp D l)) j=
      fair (fun y => f (powerPair (vectorPair D j) y)) := by
  simp only [capAvg,liveWiring,ite_eq_left h]
  exact fair_flip (fun y => f (powerPair (vectorPair D j) y)) _

theorem live_cones (B : ExitBook D) : cones (liveWiring B) (liveYard B) := by
  refine ⟨fun j => ?_,fun l => le_trans (by norm_num) (name_range (D.decode l).w).1⟩
  simp only [liveYard]
  split
  next h =>
    exact (paid_norm _ _ _).trans_eq (clear_mean B h id).symm
  exact (quiet_norm (le_fair fun y => le_trans (by norm_num)
    (name_range (D.decode ((liveWiring B).last j y)).w).1)).le

end LivePairs

section LiveCost

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {D : VectorTables J M K L}

theorem live_bound (F : Fog J H) (B : ExitBook D) {m : M} (hu : uniformU D m) (r : Bool) :
    baseW F+capAvg (liveWiring B) (fun l => bookAmp D l^2) (gateAt D m r)
      -2*⟪flatLift (fogMean F),(liveYard B).1 (gateAt D m r)⟫_ℝ≤sideBill F D m r := by
  have he : currentSign D (gateAt D m r)=r := hu r true
  simp only [liveYard]
  split
  next h =>
    have hc := clear_mean B h (fun x => x^2)
    rw [he,hc]
    exact paid_charge F (side_cap _ _ _) (side_oriented _ _ _) _ _
  next h =>
    have hs : wTag D (D.save (gateAt D m r) true)=wTag D (D.save (gateAt D m r) false) := by
      by_contra! ht
      exact h ⟨(hu r true).trans (hu r false).symm,ht⟩
    have hx : baseW F-25/2≤sideBill F D m r :=
      weak_lane F (side_cap _ _ _) _ (f:=vectorPair D (gateAt D m r)) hs
    rw [quiet_inner,capAvg,capAvg]
    have hb := quiet_upper (fun y => bookAmp D ((liveWiring B).last (gateAt D m r) y))
      (fun _ => name_range _)
    linarith only [hx,hb]

theorem live_cost (F : Fog J H) (B : ExitBook D) {m : M} (hu : uniformU D m) :
    fogCone (liveWiring B) (liveYard B) F m≤fogCost F (vectorRow D m) := by
  rw [fog_cone_formula,side_risk]
  change baseW F+fair (fun r =>
    capAvg (liveWiring B) (fun l => bookAmp D l^2) (gateAt D m r)-
    2*⟪flatLift (fogMean F),(liveYard B).1 (gateAt D m r)⟫_ℝ)≤_
  rw [fair,fair]
  linarith only [live_bound F B hu true,live_bound F B hu false]

theorem under_nine (F : Fog J H) {m : M} (h : fogCost F (vectorRow D m)≤9) :
    uniformU D m := by
  apply forced_u F
  linarith only [h,show 0≤fair (sideW F D m) from le_fair (w_nonneg _ _ _)]

end LiveCost

section Still

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

def stillWiring (M : Type) (i : Bool ↪ K) (k : SignPair ↪ L) : Wiring M K L where
  pick _ r := i r
  tag := Function.invFun i
  last j y := k (Function.invFun i j,y)
  key := Function.invFun k

def stillYard (J K L : Type) [Fintype J] : Yard J K L :=
  (fun _ => quietAxis J 4,fun _ => 4)

theorem still_keyed (m : M) (i : Bool ↪ K) (k : SignPair ↪ L) :
    keyed (stillWiring M i k) m := by
  intro r
  have hi := Function.leftInverse_invFun i.injective
  have hk := Function.leftInverse_invFun k.injective
  refine ⟨hi r,fun y => ?_⟩
  change Function.invFun k (k (Function.invFun i (i r),y))=(r,y)
  rw [hk,hi]

theorem still_cones (M J : Type) [Fintype J] (i : Bool ↪ K) (k : SignPair ↪ L) :
    cones (stillWiring M i k) (stillYard J K L) := by
  refine ⟨fun j => ?_,fun _ => by change (0:ℝ)≤4;norm_num⟩
  rw [stillYard,capAvg]
  simp only [quiet_norm (by norm_num : (0:ℝ)≤4),fair_const,le_refl]

theorem still_cost (F : Fog J H) (m : M) (i : Bool ↪ K) (k : SignPair ↪ L) :
    fogCone (stillWiring M i k) (stillYard J K L) F m=9*‖fogMean F‖^2 := by
  rw [fog_cone_formula]
  have he : ⟪liftPlane 4 ((3:ℝ) • fogMean F),quietAxis J 4⟫_ℝ=4*4 := quiet_inner F 4
  simp only [stillYard,capAvg,fair_const,he]
  ring

def publicCones (online : Bool) (W : List I → Fog J H) (M K L : Type) (E : ℝ) :=
  ∃ (f : List I → M) (D : Wiring M K L) (X : Yard J K L),writes online f ∧
    (∀ w,keyed D (f w)) ∧ cones D X ∧ ∀ w,fogCone D X (W w) (f w)≤E

theorem public_sufficient {online : Bool} {W : List I → Fog J H} {E : ℝ}
    (h : publicCones online W M K L E) : fogFits online W M K L E := by
  obtain ⟨f,D,X,hf,hd,hx,hc⟩ := h
  exact ⟨f,coneTables hx,hf,fun w => (fog_slack hx _ (hd w)).trans (hc w)⟩

theorem public_extract {A : Type} (W : A → Fog J H) (u : A → M)
    (i : Bool ↪ K) (k : SignPair ↪ L) {T : VectorTables J M K L} {E : ℝ}
    (h : ∀ a,fogCost (W a) (vectorRow T (u a))≤E) :
    ∃ (D : Wiring M K L) (X : Yard J K L),(∀ a,keyed D (u a)) ∧ cones D X ∧
      (∀ l,4≤X.2 l ∧ X.2 l≤5) ∧ ∀ a,fogCone D X (W a) (u a)≤E := by
  by_cases hs : ∀ a,9*‖fogMean (W a)‖^2≤E
  · exact ⟨_,_,fun _ => still_keyed _ i k,still_cones _ _ i k,
      fun _ => by norm_num [stillYard],fun a => (still_cost _ _ _ _).trans_le (hs a)⟩
  push Not at hs
  obtain ⟨a,ha⟩ := hs
  have hb := (base_range (W a)).2
  unfold baseW at hb
  have hu (q : A) := under_nine (W q) ((h q).trans (by linarith only [ha,hb]))
  obtain ⟨B⟩ := book_exists (W a) (hu a) ((h a).trans_lt ha)
  exact ⟨liveWiring B,liveYard B,fun q => live_keyed B (hu q),live_cones B,
    fun l => name_range (T.decode l).w,fun q => (live_cost _ _ (hu q)).trans (h q)⟩

end Still

section PublicAll

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype K] [Fintype L]

theorem pair_embed (h : 2≤Fintype.card K) : Nonempty (Bool ↪ K) :=
  Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_bool];exact h)

theorem four_embed (h : 4≤Fintype.card L) : Nonempty (SignPair ↪ L) :=
  Function.Embedding.nonempty_of_card_le (by simpa [SignPair] using h)

theorem public_all_risks (online : Bool) (W : List I → Fog J H) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (E : ℝ) :
    fogFits online W M K L E ↔ publicCones online W M K L E := by
  refine ⟨?_,public_sufficient⟩
  rintro ⟨f,T,hf,h⟩
  obtain ⟨D,X,hd,hx,_,hc⟩ :=
    public_extract W f (Classical.choice (pair_embed hk)) (Classical.choice (four_embed hl)) h
  exact ⟨f,D,X,hf,hd,hx,hc⟩

theorem public_all_prices (online : Bool) (W : List I → Fog J H) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (E : ℝ) :
    fogFits online W M K L E ↔
      ∃ (f : List I → M) (D : Wiring M K L),writes online f ∧
        (∀ w,keyed D (f w)) ∧ fogPrices D f W E := by
  rw [public_all_risks _ _ _ hk hl]
  constructor
  · rintro ⟨f,D,X,hf,hd,hx,hc⟩
    exact ⟨f,D,hf,hd,fog_cone_prices hx hc⟩
  rintro ⟨f,D,hf,hd,hp⟩
  obtain ⟨X,hx,hc⟩ := fog_from_prices hp
  exact ⟨f,D,X,hf,hd,hx.1,hc⟩

def clearFog (t : Facing J) : Fog J Unit where
  pole _ := t
  law _ := 1
  pmf := by simp [distribution]

theorem clear_mean_eq (t : Facing J) : fogMean (clearFog t)=t.v := by
  simp [fogMean,clearFog]

theorem clear_gap (t : Facing J) : fogOffset (clearFog t)=0 := by
  simp [fogOffset,clear_mean_eq,t.norm]

theorem clear_cost_eq (t : Facing J) (P : VectorTest J) :
    fogCost (clearFog t) P=bladeCost t P := by
  rw [fog_cost_formula,clear_gap]
  simp [fogAvg,clearFog]

omit [Fintype K] [Fintype L] in
theorem clear_cone_eq (D : Wiring M K L) (X : Yard J K L) (t : Facing J) (m : M) :
    fogCone D X (clearFog t) m=coneCost D X t m := by
  rw [fogCone,clear_gap]
  simp [fogAvg,clearFog]

theorem sphere_all_risks (online : Bool) (W : List I → Facing J) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (E : ℝ) :
    bladeFits online W M K L E ↔ coneFits online W M K L E := by
  simpa only [fogFits,bladeFits,clear_cost_eq,publicCones,clear_cone_eq,coneFits] using
    public_all_risks online (fun w => clearFog (W w)) M hk hl E

end PublicAll

section LiveSockets

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

theorem valid_tail (v : Plane (Option J)) {q : ℝ} (hv : ‖v‖≤q) :
    0≤q^2-‖restPlane v‖^2 ∧ v none≤√(q^2-‖restPlane v‖^2) := by
  have he := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hv)).mpr hv
  have ht : 0≤q^2-‖restPlane v‖^2 := by linarith only [he,rest_sq v,sq_nonneg (v none)]
  refine ⟨ht,(le_abs_self _).trans ?_⟩
  rw [←sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs,sq_sqrt ht]
  linarith only [he,rest_sq v]

def liveSocket (r : Bool) (p : Bool → ℝ) (v : Plane (Option J))
    (hp : ∀ y,4≤p y) (hv : ‖v‖≤radialMean p) : Socket J where
  sign := r
  x := (1/3:ℝ) • restPlane v
  a := √(radialMean p^2-‖restPlane v‖^2)
  p := p
  positive := lt_of_lt_of_le (by norm_num) (le_fair hp)
  radial y := le_trans (by norm_num) (hp y)
  offset := sqrt_nonneg _
  joins := by
    rw [sq_sqrt (valid_tail _ hv).1,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring

theorem live_socket_charge (F : Fog J H) (r : Bool) (p : Bool → ℝ) (v : Plane (Option J))
    (hp : ∀ y,4≤p y) (hv : ‖v‖≤radialMean p) :
    flatBill (fogMean F) (liveSocket r p v hp hv)≤
      baseW F+fair (fun y => p y^2)-2*⟪flatLift (fogMean F),v⟫_ℝ := by
  have hd := lift_inner 4 (v none) ((3:ℝ) • fogMean F) (restPlane v)
  rw [lift_rest,real_inner_smul_left] at hd
  rw [flatBill,baseW,sq_mean,flatLift,hd,norm_sub_sq_real]
  simp only [liveSocket,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos
    (by norm_num : (0:ℝ)<1/3)]
  linarith only [(valid_tail v hv).2,sq_sqrt (valid_tail v hv).1]

variable {D : Wiring M K L} {X : Yard J K L}

def liveTables (hx : cones D X) (hp : ∀ l,4≤X.2 l) : BallTables J M K L where
  slot j := liveSocket (D.tag j) (fun y => X.2 (D.last j y)) (X.1 j)
    (fun _ => hp _) (hx.1 j)
  pick := D.pick
  last := D.last
  book l := ((D.key l).1,(D.key l).2,X.2 l)

theorem live_ready (hx : cones D X) (hp : ∀ l,4≤X.2 l) {m : M} (h : keyed D m) :
    ballWired (liveTables hx hp) m := by
  intro r
  refine ⟨(h r).1,fun y => ?_⟩
  simp only [liveTables,laneSlot,liveSocket,(h r).2 y]

theorem live_fee (hx : cones D X) (hp : ∀ l,4≤X.2 l) (F : Fog J H) (m : M) :
    fair (fun r => flatBill (fogMean F) (laneSlot (liveTables hx hp) m r))≤fogCone D X F m := by
  have ht (r : Bool) :
      flatBill (fogMean F) (laneSlot (liveTables hx hp) m r)≤
        16+9*‖fogMean F‖^2+capAvg D (fun l => X.2 l^2) (D.pick m r)-
        2*⟪liftPlane 4 ((3:ℝ) • fogMean F),X.1 (D.pick m r)⟫_ℝ :=
    live_socket_charge F (D.tag _) (fun y => X.2 (D.last (D.pick m r) y)) _
      (fun _ => hp _) (hx.1 _)
  rw [fog_cone_formula,fair,fair]
  linarith only [ht false,ht true]

end LiveSockets

section AllBalls

variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable [Fintype K] [Fintype L]

theorem public_all_balls (online : Bool) (W : List I → Fog J H) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (E : ℝ) :
    fogFits online W M K L E ↔ flatBalls online (fun w => fogMean (W w)) M K L E := by
  refine ⟨?_,fog_deploy⟩
  rintro ⟨f,T,hf,h⟩
  obtain ⟨D,X,hd,hx,hh,hc⟩ :=
    public_extract W f (Classical.choice (pair_embed hk)) (Classical.choice (four_embed hl)) h
  exact ⟨f,liveTables hx (fun l => (hh l).1),hf,fun w =>
    ⟨live_ready _ _ (hd w),(live_fee _ _ _ _).trans (hc w)⟩⟩

theorem sphere_all_balls (online : Bool) (W : List I → Facing J) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (E : ℝ) :
    bladeFits online W M K L E ↔ ballsFit online W M K L E := by
  simpa only [fogFits,bladeFits,clear_cost_eq,flatBalls,clear_mean_eq,ballsFit,ballBill,
    flatBill,socketBill] using public_all_balls online (fun w => clearFog (W w)) M hk hl E

theorem sphere_all_prices (online : Bool) (W : List I → Facing J) (M : Type)
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L) (E : ℝ) :
    bladeFits online W M K L E ↔ wirePrices online W M K L E := by
  refine ⟨?_,price_suffices⟩
  intro h
  obtain ⟨f,D,X,hf,hd,hx,hc⟩ := (sphere_all_risks _ _ _ hk hl _).mp h
  exact ⟨f,D,hf,hd,cone_required hx hc⟩

def pairedFog (online : Bool) (W : List I → Fog J H) (M K : Type) (E : ℝ) :=
  ∃ (f : List I → M) (P : Partners J M K),writes online f ∧
    ∀ w,(∀ r,P.mark (P.pick (f w) r)=r) ∧
      fair (fun r => 9*‖fogMean (W w)-P.point (P.pick (f w) r)‖^2)≤E

theorem paired_any {online : Bool} {W : List I → Fog J H} {E : ℝ}
    (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (h : fogFits online W M K L E) : pairedFog online W M K E := by
  obtain ⟨f,B,hf,hb⟩ := (public_all_balls _ _ _ hk hl _).mp h
  refine ⟨f,toPartners B,hf,fun w => ⟨fun r => ((hb w).1 r).1,?_⟩⟩
  refine le_trans (fair_mono ?_) (hb w).2
  intro r
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem paired_public (online : Bool) (W : List I → Fog J H) (M : Type)
    (hk : 2≤Fintype.card K) (E : ℝ) :
    fogFits online W M K (K × Bool) E ↔ pairedFog online W M K E := by
  refine ⟨paired_any hk (by rw [Fintype.card_prod,Fintype.card_bool];omega),?_⟩
  rintro ⟨f,P,hf,hp⟩
  apply fog_deploy
  refine ⟨f,separateEnds P,hf,fun w => ⟨fun r => ?_,?_⟩⟩
  · simp [separateEnds,laneSlot,centerSocket,(hp w).1 r]
  simpa only [laneSlot,separateEnds,star_center_cost] using (hp w).2

theorem paired_sphere_all (online : Bool) (W : List I → Facing J) (M : Type)
    (hk : 2≤Fintype.card K) (E : ℝ) :
    bladeFits online W M K (K × Bool) E ↔ pairedFit online W M K E := by
  simpa only [fogFits,bladeFits,clear_cost_eq,pairedFog,clear_mean_eq,pairedFit,splitBill]
    using paired_public online (fun w => clearFog (W w)) M hk E

end AllBalls

end Feedback

#print axioms Feedback.book_one
#print axioms Feedback.book_exists
#print axioms Feedback.fair_flip
#print axioms Feedback.book_marked
#print axioms Feedback.quiet_norm
#print axioms Feedback.quiet_inner
#print axioms Feedback.quiet_upper
#print axioms Feedback.live_keyed
#print axioms Feedback.clear_mean
#print axioms Feedback.live_cones
#print axioms Feedback.live_bound
#print axioms Feedback.live_cost
#print axioms Feedback.under_nine
#print axioms Feedback.still_keyed
#print axioms Feedback.still_cones
#print axioms Feedback.still_cost
#print axioms Feedback.public_sufficient
#print axioms Feedback.public_extract
#print axioms Feedback.pair_embed
#print axioms Feedback.four_embed
#print axioms Feedback.public_all_risks
#print axioms Feedback.public_all_prices
#print axioms Feedback.clear_mean_eq
#print axioms Feedback.clear_gap
#print axioms Feedback.clear_cost_eq
#print axioms Feedback.clear_cone_eq
#print axioms Feedback.sphere_all_risks
#print axioms Feedback.valid_tail
#print axioms Feedback.live_socket_charge
#print axioms Feedback.live_ready
#print axioms Feedback.live_fee
#print axioms Feedback.public_all_balls
#print axioms Feedback.sphere_all_balls
#print axioms Feedback.sphere_all_prices
#print axioms Feedback.paired_any
#print axioms Feedback.paired_public
#print axioms Feedback.paired_sphere_all
