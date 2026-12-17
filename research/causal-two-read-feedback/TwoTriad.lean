import TwoSignedCenters

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Triad

/-- Three reachable histories. Gap is nine times the squared chord. -/
structure Triad (J : Type) [Fintype J] where
  mid : Facing J
  edge : Bool → Facing J
  gap : ℝ
  pos : 0<gap
  small : gap≤1
  chord : ∀ r,9*‖mid.v-(edge r).v‖^2=gap
  ends : 2*gap≤9*‖(edge false).v-(edge true).v‖^2

variable {J : Type} [Fintype J]
variable {I M K L : Type}

def triPoint (T : Triad J) : Option Bool → Facing J
  | none => T.mid
  | some r => T.edge r

def containsTriad (W : List I → Facing J) (T : Triad J) :=
  ∀ i,∃ w,W w=triPoint T i

def runsTriad (T : Triad J) (B : BallTables J M K L) (m : Option Bool → M) (E : ℝ) :=
  ∀ i,ballWired B (m i) ∧ ballBill (triPoint T i) B (m i)≤E

theorem triad_extract {W : List I → Facing J} {T : Triad J}
    {online : Bool} {E : ℝ} (hT : containsTriad W T) (hE : E<T.gap/4)
    (h : bladeFits online W M K L E) :
    ∃ (B : BallTables J M K L) (m : Option Bool → M),runsTriad T B m E := by
  have he : E≤1/4 := by linarith only [T.small,hE]
  obtain ⟨f,B,_,hf⟩ := (exact_vector_budgets _ _ _ _ _ he).mp h
  choose w hw using hT
  refine ⟨B,fun i => f (w i),fun i => ?_⟩
  rw [←hw i]
  exact hf _

theorem socket_min (t : Facing J) (s : Socket J) : 9*‖t.v-s.x‖^2≤socketBill t s :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

theorem socket_pos (t : Facing J) (s : Socket J) : 0≤socketBill t s :=
  le_trans (by positivity) (socket_min t s)

theorem socket_cost_pair (t u : Facing J) (s : Socket J) :
    9*‖t.v-u.v‖^2/2≤socketBill t s+socketBill u s := by
  have hh := bisector_identity s.x t.v u.v
  rw [norm_sub_rev s.x t.v,norm_sub_rev s.x u.v] at hh
  linarith only [hh,socket_min t s,socket_min u s,sq_nonneg ‖s.x-bisector t.v u.v‖]

theorem shared_picks (B : BallTables J M K L) {m n : M}
    (h : ∀ r,B.pick m r=B.pick n r) (t u : Facing J) :
    9*‖t.v-u.v‖^2/2≤ballBill t B m+ballBill u B n := by
  simp only [ballBill,laneSlot,fair,h]
  linarith only [socket_cost_pair t u (B.slot (B.pick n false)),
    socket_cost_pair t u (B.slot (B.pick n true))]

theorem triad_far (T : Triad J) {r s : Bool} (h : r≠s) :
    2*T.gap≤9*‖(T.edge r).v-(T.edge s).v‖^2 := by
  cases r <;> cases s
  · exact False.elim (h rfl)
  · exact T.ends
  · rw [norm_sub_rev];exact T.ends
  exact False.elim (h rfl)

theorem triad_spacing (T : Triad J) {i j : Option Bool} (h : i≠j) :
    T.gap≤9*‖(triPoint T i).v-(triPoint T j).v‖^2 := by
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (h rfl)
    | some s => exact (T.chord s).symm.le
  | some r =>
    cases j with
    | none => rw [norm_sub_rev];exact (T.chord r).symm.le
    | some s =>
      exact le_trans (by linarith only [T.pos])
        (triad_far T (r:=r) (s:=s) (fun he => h (congrArg some he)))

end Triad

section TriadSwitch

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {T : Triad J} {B : BallTables J M K L} {m : Option Bool → M} {E : ℝ}

theorem triad_marked (h : runsTriad T B m E) (hE : E<T.gap/4)
    {i j : Option Bool} (he : ∀ r,B.pick (m i) r=B.pick (m j) r) : i=j := by
  by_contra hn
  linarith only [triad_spacing T hn,hE,shared_picks B he (triPoint T i) (triPoint T j),
    (h i).2,(h j).2]

theorem triad_injective [Fintype M] (h : runsTriad T B m E) (hE : E<T.gap/4) :
    3≤Fintype.card M := by
  have hi : Function.Injective m := fun _ _ he =>
    triad_marked h hE fun _ => by rw [he]
  simpa using Fintype.card_le_of_injective m hi

theorem triad_half_cost (h : runsTriad T B m E) (i : Option Bool) (r : Bool) :
    socketBill (triPoint T i) (laneSlot B (m i) r)≤2*E :=
  (fair_control (g:=fun s => socketBill (triPoint T i) (laneSlot B (m i) s))
    (fun _ => socket_pos _ _) r).trans (mul_le_mul_of_nonneg_left (h i).2 (by norm_num))

def edgeRoute (B : BallTables J M K L) (m : Option Bool → M) (u : Bool × Bool) :=
  B.pick (m (some u.2)) u.1

theorem edge_injective (h : runsTriad T B m E) (hE : E<T.gap/4) :
    Function.Injective (edgeRoute B m) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  change B.pick (m (some i)) r=B.pick (m (some j)) s at he
  have hp : laneSlot B (m (some i)) r=laneSlot B (m (some j)) s := congrArg B.slot he
  have hr : r=s := by
    rw [←((h (some i)).1 r).1,←((h (some j)).1 s).1,hp]
  refine Prod.ext hr ?_
  change i=j
  by_contra hn
  have hi := triad_half_cost h (some i) r
  have hj := triad_half_cost h (some j) s
  rw [hp,triPoint] at hi
  rw [triPoint] at hj
  linarith only [hi,hj,socket_cost_pair (T.edge i) (T.edge j) (laneSlot B (m (some j)) s),
    hE,triad_far T hn]

theorem triad_keys [Fintype K] (h : runsTriad T B m E) (hE : E<T.gap/4) :
    4≤Fintype.card K := by
  simpa using Fintype.card_le_of_injective _ (edge_injective h hE)

theorem forced_switch [Fintype K] (h : runsTriad T B m E) (hE : E<T.gap/4)
    (hk : Fintype.card K≤4) :
    ∃ e : Bool → Bool, (∀ r,e (!r)= !(e r)) ∧
      ∀ r,B.pick (m none) r=B.pick (m (some (e r))) r := by
  have hs : Function.Surjective (edgeRoute B m) := by
    by_contra hn
    have ht := Fintype.card_lt_of_injective_not_surjective _ (edge_injective h hE) hn
    norm_num at ht
    exact (not_lt.mpr hk) ht
  have hf (r : Bool) : ∃ i,B.pick (m none) r=B.pick (m (some i)) r := by
    obtain ⟨⟨s,i⟩,he⟩ := hs (B.pick (m none) r)
    have hp : laneSlot B (m (some i)) s=laneSlot B (m none) r := congrArg B.slot he
    have hsr : s=r := by rw [←((h (some i)).1 s).1,←((h none).1 r).1,hp]
    subst s
    exact ⟨i,he.symm⟩
  choose e he using hf
  have hh : e false≠e true := by
    intro hx
    have hn : none=some (e true) := triad_marked h hE (fun r => by
      cases r
      · rw [he false,hx]
      exact he true)
    contradiction
  refine ⟨e,?_,he⟩
  intro r
  cases r <;> simp only [Bool.not_true,Bool.not_false] <;>
    cases ea : e false <;> cases eb : e true <;> first | rfl | exact False.elim (hh (ea.trans eb.symm))

end TriadSwitch

section TriadBlend

variable {J : Type} [Fintype J]

def chordBlend (u v : Plane J) (a : ℝ) := (1-a) • u+a • v

def chordRadius (d a : ℝ) := √(25-a*(1-a)*d)

def chordPenalty (s : Socket J) (q : ℝ) := fair (fun y => (s.p y-q)^2)

theorem chordBlend_square (u v : Plane J) (a : ℝ) :
    ‖chordBlend u v a‖^2=(1-a)*‖u‖^2+a*‖v‖^2-a*(1-a)*‖u-v‖^2 := by
  rw [chordBlend,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow (|a|),sq_abs,sq_abs,norm_sub_sq_real]
  ring

theorem target_distance (t u : Facing J) :
    ‖targetPlane t-targetPlane u‖^2=9*‖t.v-u.v‖^2 := by
  rw [norm_sub_sq_real,target_sq,target_sq,targetPlane,targetPlane,lift_inner,
    real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real,t.norm,u.norm]
  ring

theorem chord_norm (T : Triad J) (e : Bool) (a : ℝ) :
    ‖chordBlend (targetPlane T.mid) (targetPlane (T.edge e)) a‖=chordRadius T.gap a := by
  rw [chordRadius]
  have he := chordBlend_square (targetPlane T.mid) (targetPlane (T.edge e)) a
  rw [target_sq,target_sq,target_distance,T.chord] at he
  rw [←show ‖chordBlend (targetPlane T.mid) (targetPlane (T.edge e)) a‖^2=25-a*(1-a)*T.gap
    from by linarith only [he],sqrt_sq (norm_nonneg _)]

theorem chord_shortfall (s : Socket J) (v : Plane (Option J)) :
    chordPenalty s ‖v‖≤‖v‖^2+fair (fun y => s.p y^2)-2*⟪v,conePoint s⟫_ℝ := by
  have he := (le_abs_self _).trans (abs_real_inner_le_norm v (conePoint s))
  rw [cone_norm] at he
  simp only [chordPenalty,radialMean,fair] at *
  linarith only [he]

theorem paired_chord_lower (T : Triad J) (e : Bool) (a : ℝ) (s : Socket J) :
    a*(1-a)*T.gap+chordPenalty s (chordRadius T.gap a)≤
      (1-a)*socketBill T.mid s+a*socketBill (T.edge e) s := by
  have he := chord_shortfall s (chordBlend (targetPlane T.mid) (targetPlane (T.edge e)) a)
  have hu := chordBlend_square (targetPlane T.mid) (targetPlane (T.edge e)) a
  rw [target_sq,target_sq,target_distance,T.chord] at hu
  rw [hu,chord_norm,chordBlend,inner_add_left,real_inner_smul_left,real_inner_smul_left] at he
  rw [←cone_charge,←cone_charge]
  linarith only [he]

theorem single_chord_lower (t : Facing J) (s : Socket J) :
    chordPenalty s 5≤socketBill t s := by
  have he := chord_shortfall s (targetPlane t)
  rw [target_sq,target_plane_norm,cone_charge] at he
  exact he

end TriadBlend

section TriadNames

abbrev SignPair := Bool × Bool

abbrev freeSides (p q : SignPair → ℝ) := {s : SignPair // p s≠q s}

abbrev tiedSides (p q : SignPair → ℝ) := {s : SignPair // p s=q s}

variable {L : Type}

theorem side_count [Fintype L] (book : L → Bool × Bool × ℝ)
    (a b : SignPair → L) (p q : SignPair → ℝ)
    (ha : ∀ s,book (a s)=(s.1,s.2,p s)) (hb : ∀ s,book (b s)=(s.1,s.2,q s)) :
    8≤Fintype.card L+Fintype.card (tiedSides p q) := by
  let f : SignPair ⊕ freeSides p q → L := Sum.elim a (fun s => b s.val)
  have hi : Function.Injective f := by
    intro i j he
    have hh := congrArg book he
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [f,Sum.elim_inl,ha,Prod.mk.injEq] at hh
        exact congrArg Sum.inl (Prod.ext hh.1 hh.2.1)
      | inr j =>
        simp only [f,Sum.elim_inl,Sum.elim_inr,ha,hb,Prod.mk.injEq] at hh
        have he' : i=j.val := Prod.ext hh.1 hh.2.1
        exact False.elim (j.property ((congrArg p he').symm.trans hh.2.2))
    | inr i =>
      cases j with
      | inl j =>
        simp only [f,Sum.elim_inl,Sum.elim_inr,ha,hb,Prod.mk.injEq] at hh
        have he' : i.val=j := Prod.ext hh.1 hh.2.1
        exact False.elim (i.property ((congrArg p he').trans hh.2.2.symm))
      | inr j =>
        simp only [f,Sum.elim_inr,hb,Prod.mk.injEq] at hh
        exact congrArg Sum.inr (Subtype.ext (Prod.ext hh.1 hh.2.1))
  have hk := Fintype.card_le_of_injective f hi
  unfold tiedSides
  rw [Fintype.card_sum] at hk
  unfold freeSides at hk
  rw [Fintype.card_subtype_compl] at hk
  norm_num [SignPair] at hk ⊢
  omega

def tieCost (a q : ℝ) := a/(1+a)*(5-q)^2

def tieTag (p q : SignPair → ℝ) (s : SignPair) (c : ℝ) := if p s=q s then c else 0

theorem tie_sum (p q : SignPair → ℝ) (c : ℝ) :
    (∑ s,tieTag p q s c)=Fintype.card (tiedSides p q)*c := by
  unfold tiedSides
  rw [Fintype.card_subtype]
  simp only [tieTag,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem tie_count_cost (p q : SignPair → ℝ) (s : SignPair) {a : ℝ} (ha : 0≤a) (d : ℝ) :
    tieTag p q s (tieCost a d)≤(p s-d)^2+a*(q s-5)^2 := by
  unfold tieTag
  split
  · next h =>
    rw [h,tieCost,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg ((1+a)*q s-d-5*a)]
  positivity

end TriadNames

section TriadTariff

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {T : Triad J} {B : BallTables J M K L} {m : Option Bool → M} {E : ℝ}

def centralSlot (B : BallTables J M K L) (m : Option Bool → M) (r : Bool) :=
  laneSlot B (m none) r

def singleSlot (B : BallTables J M K L) (m : Option Bool → M) (e : Bool → Bool) (r : Bool) :=
  laneSlot B (m (some (e (!r)))) r

def tupleAmp (g : Bool → Socket J) (s : SignPair) := (g s.1).p s.2

def billTax (B : BallTables J M K L) (m : Option Bool → M)
    (e : Bool → Bool) (a d : ℝ) :=
  fair fun r => chordPenalty (centralSlot B m r) d+a*chordPenalty (singleSlot B m e r) 5

theorem tied_min [Fintype L] (h : runsTriad T B m E) (e : Bool → Bool)
    {a : ℝ} (ha : 0≤a) (d : ℝ) :
    ((8-Fintype.card L:ℕ):ℝ)/4*tieCost a d≤billTax B m e a d := by
  let p := tupleAmp (centralSlot B m)
  let q := tupleAmp (singleSlot B m e)
  have hc : 8≤Fintype.card L+Fintype.card (tiedSides p q) :=
    side_count B.book (fun s => B.last (B.pick (m none) s.1) s.2)
      (fun s => B.last (B.pick (m (some (e (!s.1)))) s.1) s.2) p q
      (fun s => ((h none).1 s.1).2 s.2)
      (fun s => ((h _).1 s.1).2 s.2)
  have hn : ((8-Fintype.card L:ℕ):ℝ)≤Fintype.card (tiedSides p q) := by
    exact_mod_cast (show 8-Fintype.card L≤Fintype.card (tiedSides p q) by omega)
  have hb := (Finset.sum_le_sum (s:=Finset.univ) fun s _ => tie_count_cost p q s ha d)
  rw [tie_sum] at hb
  have hu : (∑ s,((p s-d)^2+a*(q s-5)^2))=4*billTax B m e a d := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,p,q,tupleAmp,billTax,chordPenalty,fair]
    ring
  rw [hu] at hb
  have hp : 0≤tieCost a d := by unfold tieCost;positivity
  linarith only [hb,mul_le_mul_of_nonneg_right hn hp]

end TriadTariff

section TriadLower

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {T : Triad J} {B : BallTables J M K L} {m : Option Bool → M} {E : ℝ}

theorem branch_price (h : runsTriad T B m E) {e : Bool → Bool}
    (hp : ∀ r,B.pick (m none) r=B.pick (m (some (e r))) r)
    {a : ℝ} (ha : 0≤a) (r : Bool) :
    a*(1-a)*T.gap+chordPenalty (centralSlot B m r) (chordRadius T.gap a)
      +a*chordPenalty (singleSlot B m e (!r)) 5≤
      (1-a)*socketBill T.mid (centralSlot B m r)+2*a*E := by
  have hu : socketBill (T.edge (e r)) (centralSlot B m r)+
      socketBill (T.edge (e r)) (singleSlot B m e (!r))≤2*E := by
    have he := (h (some (e r))).2
    rw [triPoint,ballBill,fair_reindex _ r] at he
    rw [centralSlot,singleSlot,Bool.not_not,laneSlot,hp r]
    change socketBill (T.edge (e r)) (laneSlot B (m (some (e r))) r)+_≤_
    linarith only [he]
  linarith only [paired_chord_lower T (e r) a (centralSlot B m r),
    mul_le_mul_of_nonneg_left (single_chord_lower (T.edge (e r)) (singleSlot B m e (!r))) ha,
    mul_le_mul_of_nonneg_left hu ha]

theorem triad_bill (h : runsTriad T B m E) {e : Bool → Bool}
    (hp : ∀ r,B.pick (m none) r=B.pick (m (some (e r))) r)
    {a : ℝ} (ha : 0≤a) (hb : a≤1) :
    a*(1-a)*T.gap+billTax B m e a (chordRadius T.gap a)≤(1+a)*E := by
  have hm : fair (fun r => socketBill T.mid (centralSlot B m r))≤E := (h none).2
  have he := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hb)
  have h₁ := branch_price h hp ha false
  have h₂ := branch_price h hp ha true
  rw [Bool.not_false] at h₁
  rw [Bool.not_true] at h₂
  rw [billTax,fair]
  rw [fair] at he
  linarith only [he,h₁,h₂]

def triPrice (d a : ℝ) (n : ℕ) :=
  (a*(1-a)*d+((8-n:ℕ):ℝ)/4*tieCost a (chordRadius d a))/(1+a)

theorem triad_pressure [Fintype K] [Fintype L]
    (h : runsTriad T B m E) (hE : E<T.gap/4) (hk : Fintype.card K≤4)
    {a : ℝ} (ha : 0≤a) (hb : a≤1) :
    triPrice T.gap a (Fintype.card L)≤E := by
  obtain ⟨e,_,hp⟩ := forced_switch h hE hk
  rw [triPrice,div_le_iff₀ (by positivity)]
  linarith only [triad_bill h hp ha hb,tied_min h e ha (chordRadius T.gap a)]

end TriadLower

section TriadBeta

def switchShare := √2-1

def switchFloor (d : ℝ) := switchShare^2*d

theorem switch_range : 2/5<switchShare ∧ switchShare<5/12 := by
  unfold switchShare
  have he := sq_sqrt (show (0:ℝ)≤2 by norm_num)
  constructor <;> nlinarith only [he,sqrt_nonneg (2:ℝ)]

theorem switch_pos : 0<switchShare := by linarith only [switch_range.1]

theorem switch_under : switchShare≤1 := by linarith only [switch_range.2]

theorem switch_equation : switchShare^2+2*switchShare=1 := by
  unfold switchShare
  linarith only [sq_sqrt (show (0:ℝ)≤2 by norm_num)]

theorem switch_relation : (1-switchShare)^2=2*switchShare^2 := by
  linarith only [switch_equation]

theorem floor_join (d : ℝ) :
    switchShare*(1-switchShare)*d=(1+switchShare)*switchFloor d := by
  unfold switchFloor
  linarith only [congrArg (fun u => u*switchShare*d) switch_equation]

theorem floor_range {d : ℝ} (hd : 0<d) :
    0<switchFloor d ∧ switchFloor d<d/5 := by
  have he : switchShare^2<1/5 := by linarith only [switch_equation,switch_range.1]
  exact ⟨mul_pos (pow_pos switch_pos 2) hd,by
    unfold switchFloor
    linarith only [mul_lt_mul_of_pos_right he hd]⟩

theorem floor_drop {d : ℝ} (hd : 0<d) (hu : d≤1) :
    (1+switchShare)*switchFloor d/10≤5-chordRadius d switchShare := by
  have hh := floor_range hd
  have hf : 0≤25-(1+switchShare)*switchFloor d := by
    linarith only [hu,hh.2,mul_le_mul_of_nonneg_right switch_under hh.1.le]
  have he : chordRadius d switchShare^2=25-(1+switchShare)*switchFloor d := by
    rw [chordRadius,floor_join,sq_sqrt hf]
  linarith only [he,sq_nonneg (5-chordRadius d switchShare)]

theorem floor_tie {d : ℝ} (hd : 0<d) (hu : d≤1) :
    (1+switchShare)*switchFloor d^2/250≤tieCost switchShare (chordRadius d switchShare) := by
  have hh := floor_drop hd hu
  have hp := switch_pos
  have he := (sq_le_sq₀ (div_nonneg (mul_nonneg (by positivity)
    (floor_range hd).1.le) (by norm_num))
    (show 0≤5-chordRadius d switchShare by
      have hd' := (floor_range hd).1
      exact le_trans (by positivity) hh)).mpr hh
  rw [tieCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_right switch_range.1.le (sq_nonneg ((1+switchShare)*switchFloor d))]

theorem floor_bound {d : ℝ} (hd : 0<d) (hu : d≤1) (n : ℕ) :
    switchFloor d+((8-n:ℕ):ℝ)*switchFloor d^2/1000≤triPrice d switchShare n := by
  have hp := switch_pos
  rw [triPrice,le_div_iff₀ (by positivity),floor_join]
  linarith only [mul_le_mul_of_nonneg_left (floor_tie hd hu) (Nat.cast_nonneg (α:=ℝ) (8-n))]

end TriadBeta

section TriadGap

variable {J : Type} [Fintype J]
variable {I M K L : Type}
variable {T : Triad J} {B : BallTables J M K L} {m : Option Bool → M} {E : ℝ}

theorem triad_surcharge [Fintype K] [Fintype L] {online : Bool}
    {W : List I → Facing J} (hT : containsTriad W T) (hk : Fintype.card K≤4)
    (h : bladeFits online W M K L E) :
    switchFloor T.gap+((8-Fintype.card L:ℕ):ℝ)*switchFloor T.gap^2/1000≤E := by
  rcases lt_or_ge E (T.gap/4) with he|he
  · obtain ⟨_,_,hb⟩ := triad_extract hT he h
    exact (floor_bound T.pos T.small _).trans
      (triad_pressure hb he hk switch_pos.le switch_under)
  have hh := floor_range T.pos
  have hc : ((8-Fintype.card L:ℕ):ℝ)≤8 := by
    exact_mod_cast (show 8-Fintype.card L≤8 by omega)
  have hl : switchFloor T.gap≤1 := by linarith only [T.small,hh.2]
  linarith only [he,T.pos,hh.1,hh.2,mul_le_mul_of_nonneg_right hc (sq_nonneg (switchFloor T.gap)),
    mul_le_mul_of_nonneg_right hl hh.1.le]

theorem triad_forces [Fintype M] [Fintype K] [Fintype L] {online : Bool}
    {W : List I → Facing J} (hT : containsTriad W T) (hk : Fintype.card K≤4)
    (he : E≤switchFloor T.gap) (h : bladeFits online W M K L E) :
    E=switchFloor T.gap ∧ 3≤Fintype.card M ∧ Fintype.card K=4 ∧ 8≤Fintype.card L := by
  have hp := floor_range T.pos
  have hu : E<T.gap/4 := by linarith only [T.pos,hp.2,he]
  obtain ⟨_,_,hb⟩ := triad_extract hT hu h
  have hl := triad_surcharge hT hk h
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (8-Fintype.card L)) (sq_nonneg (switchFloor T.gap))
  refine ⟨by linarith only [he,hl,hh],triad_injective hb hu,le_antisymm hk (triad_keys hb hu),?_⟩
  by_contra! hn
  have h₀ : (0:ℝ)<((8-Fintype.card L:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  linarith only [he,hl,mul_pos h₀ (pow_pos hp.1 2)]

end TriadGap

end Feedback

#print axioms Feedback.triad_extract
#print axioms Feedback.socket_min
#print axioms Feedback.socket_pos
#print axioms Feedback.socket_cost_pair
#print axioms Feedback.shared_picks
#print axioms Feedback.triad_far
#print axioms Feedback.triad_spacing
#print axioms Feedback.triad_marked
#print axioms Feedback.triad_injective
#print axioms Feedback.triad_half_cost
#print axioms Feedback.edge_injective
#print axioms Feedback.triad_keys
#print axioms Feedback.forced_switch
#print axioms Feedback.chordBlend_square
#print axioms Feedback.target_distance
#print axioms Feedback.chord_norm
#print axioms Feedback.chord_shortfall
#print axioms Feedback.paired_chord_lower
#print axioms Feedback.single_chord_lower
#print axioms Feedback.side_count
#print axioms Feedback.tie_sum
#print axioms Feedback.tie_count_cost
#print axioms Feedback.tied_min
#print axioms Feedback.branch_price
#print axioms Feedback.triad_bill
#print axioms Feedback.triad_pressure
#print axioms Feedback.switch_range
#print axioms Feedback.switch_pos
#print axioms Feedback.switch_under
#print axioms Feedback.switch_equation
#print axioms Feedback.switch_relation
#print axioms Feedback.floor_join
#print axioms Feedback.floor_range
#print axioms Feedback.floor_drop
#print axioms Feedback.floor_tie
#print axioms Feedback.floor_bound
#print axioms Feedback.triad_surcharge
#print axioms Feedback.triad_forces
