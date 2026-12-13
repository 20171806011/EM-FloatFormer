import TwoAxisPairs
import TwoPriceIndex

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SeamLocks

variable {M K : Type} {I : Panel M} {B : Chart M K} {n i j : ℕ} {e s : Bool}
  {x u v : ℝ} {m : M}

structure HeldChart [Fintype M] (I : Panel M) (B : Chart M K) (e s : Bool) (n : ℕ) : Prop where
  whole : spans I s
  cost : priced I B (floorCost true n)
  active : enabled s e
  count : ticketsUsed I B e≤n+1

def seamLeft (n i : ℕ) := (bottom true n i+1)/2

theorem seam_space (hi : i<n) : 0≤seamLeft n i ∧ seamLeft n i<seam n i := by
  unfold seamLeft seam
  constructor
  · linarith only [(tile_inside true hi).1]
  linarith only [tile_positive true hi]

theorem seam_width (n i : ℕ) : seam n i-seamLeft n i=halfWidth true n i := by
  unfold seam seamLeft top bottom
  ring

theorem seam_before (hi : i<j) (hj : j<n) : seam n i≤seamLeft n j := by
  have he : seam n i≤seam n (j-1) := by
    rcases (show i≤j-1 by omega).eq_or_lt with h|h
    · rw [h]
    exact (seam_strict h (by omega)).le
  rw [seam,seam,tile_meet true n (j-1),show j-1+1=j by omega] at he
  exact he

variable [Fintype M]

theorem seam_uncrossed (h : HeldChart I B e s n) (hi : i<n) (hm : I.active m e)
    (hu : I.lo m e<seam n i) : I.hi m e≤seam n i := by
  by_contra! hv
  have hp := peak_charge h.whole h.cost h.active h.count hi hm hm
  obtain ⟨_,_,_,_,hl,hr⟩ := h.cost _ _ hm
  have he := lens_slack hu hv hl hr
  linarith only [he,hp,mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)]

theorem seam_fixed (h : HeldChart I B e s n) (hi : i<n) :
    ∃ m,I.active m e ∧ I.hi m e=seam n i ∧
      B.fee m (I.hi m e)=floorCost true n := by
  have hh := seam_reached hi
  obtain ⟨m,hm,hl,hr⟩ := left_room h.whole h.active hh.1 hh.2
  have ht := (seam_uncrossed h hi hm hl).antisymm hr
  refine ⟨m,hm,ht,le_antisymm (h.cost _ _ hm).2.2.2.2.2 ?_⟩
  rw [ht]
  exact peak_charge h.whole h.cost h.active h.count hi hm hm

theorem seam_listing (h : HeldChart I B e s n) (hm : Fintype.card M=n) :
    ∃ g : Fin n ≃ M,∀ i,I.active (g i) e ∧ I.hi (g i) e=seam n i.val ∧
      B.fee (g i) (I.hi (g i) e)=floorCost true n := by
  choose g hg using fun i : Fin n => seam_fixed h i.isLt
  have hi : Function.Injective g := by
    intro i j he
    have ha := (hg i).2.1
    rw [he,(hg j).2.1] at ha
    rcases lt_trichotomy i.val j.val with hh|hh|hh
    · exact ((seam_strict hh j.isLt).ne ha.symm).elim
    · exact Fin.ext hh
    exact ((seam_strict hh i.isLt).ne ha).elim
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,by rw [Fintype.card_fin,hm]⟩
  exact ⟨Equiv.ofBijective g hb,hg⟩

theorem seam_matching (h : HeldChart I B e s n) (hm : Fintype.card M=n) (m : M) :
    ∃ i : Fin n,I.active m e ∧ I.hi m e=seam n i.val ∧ I.lo m e=seamLeft n i.val ∧
      B.fee m (I.hi m e)=floorCost true n := by
  obtain ⟨g,hg⟩ := seam_listing h hm
  obtain ⟨i,rfl⟩ := g.surjective m
  obtain ⟨ha,hu,hq⟩ := hg i
  have ht := seam_space i.isLt
  refine ⟨i,ha,hu,le_antisymm ?_ ?_,hq⟩
  · obtain ⟨v,hv,hl,hr⟩ := right_room h.whole h.active ht.1
      (ht.2.trans_le (seam_reached i.isLt).2)
    obtain ⟨j,rfl⟩ := g.surjective v
    rw [(hg j).2.1] at hr
    rcases lt_trichotomy i.val j.val with hh|hh|hh
    · have hx := seam_uncrossed h i.isLt hv (hl.trans_lt ht.2)
      rw [(hg j).2.1] at hx
      exact (hx.not_gt (seam_strict hh j.isLt)).elim
    · rwa [←Fin.ext hh] at hl
    exact (hr.not_ge (seam_before hh i.isLt)).elim
  by_cases hi : i.val=0
  · rw [seamLeft,hi,start_bottom]
    linarith only [(h.cost _ _ ha).1.1]
  have he : seamLeft n i.val=seam n (i.val-1) := by
    rw [seamLeft,seam,tile_meet,show i.val-1+1=i.val by omega]
  rw [he] at ht ⊢
  by_contra! hh
  have hx := seam_uncrossed h (i:=i.val-1) (by omega) ha hh
  exact hx.not_gt (ht.2.trans_eq hu.symm)

end SeamLocks

section CompressedPanel

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}
variable {P : RailIntervals A} {C : ColumnRows A K} {n : ℕ}

theorem train_pos (P : RailIntervals A) (hs : S.Nonempty) : 0<trains P S :=
  Finset.sum_pos (fun i _ => sub_pos.mpr (P.pos i)) hs

def railPlace (P : RailIntervals A) (S : Finset A) (x : ℝ) :=
  collapseAt P S x/trains P S

theorem place_valid (P : RailIntervals A) (hs : S.Nonempty) (x : ℝ) :
    unitPt (railPlace P S x) := by
  have ht := length_inside P S x
  have hp := train_pos P hs
  exact ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩

theorem place_order (P : RailIntervals A) (hs : S.Nonempty) : Monotone (railPlace P S) :=
  fun _ _ h => div_le_div_of_nonneg_right (sub_nonneg.mp (collapse_delta P S h).1)
    (train_pos P hs).le

theorem place_exact (P : RailIntervals A) (hi : i∈S) :
    trains P S*(railPlace P S (P.hi i)-railPlace P S (P.lo i))=P.hi i-P.lo i := by
  rw [railPlace,railPlace,←sub_div,mul_div_cancel₀ _ (train_pos P ⟨i,hi⟩).ne']
  exact le_antisymm (collapse_delta P S (P.pos i).le).2 (collapse_includes hi)

def rolledPanel (P : RailIntervals A) (S : Finset A) : Panel (↥S) where
  active _ e := e=true
  lo i _ := railPlace P S (P.lo i.val)
  hi i _ := railPlace P S (P.hi i.val)

theorem rolled_spans (P : RailIntervals A) (hs : S.Nonempty) : spans (rolledPanel P S) false := by
  intro e he x hx
  have hv := train_pos P hs
  have hh : x*trains P S∈Set.Icc (0:ℝ) (trains P S) :=
    ⟨mul_nonneg hx.1 hv.le,mul_le_of_le_one_left hv.le hx.2⟩
  obtain ⟨i,hi,z,hz,ht⟩ := collapse_hits hs hh
  have hu : railPlace P S z=x := by rw [railPlace,ht,mul_div_cancel_right₀ _ hv.ne']
  refine ⟨⟨i,hi⟩,he.resolve_left Bool.false_ne_true,?_⟩
  rw [←hu]
  exact ⟨place_order P hs hz.1,place_order P hs hz.2⟩

variable [DecidableEq K]

def rolledKeys (C : ColumnRows A K) (S : Finset A) := S.biUnion (columnNames C)

def rolledKey (C : ColumnRows A K) (S : Finset A) (i : ↥S) (r : Bool) :
    ↥(rolledKeys C S) :=
  ⟨C.pick i.val r,Finset.mem_biUnion.mpr ⟨i.val,i.property,
    by cases r <;> simp [columnNames]⟩⟩

def rolledChart (C : ColumnRows A K) (P : RailIntervals A) (hs : S.Nonempty) :
    Chart (↥S) (↥(rolledKeys C S)) where
  atSlot := rolledKey C S
  owner j := (true,C.tag j.val)
  value j := ripple (railPlace P S (C.point j.val))
  safe _ := ripple_range (place_valid P hs _)

theorem rolled_cost (C : ColumnRows A K) (P : RailIntervals A) (hs : S.Nonempty)
    (i : ↥S) (x : ℝ) :
    trains P S^2*(rolledChart C P hs).fee i (railPlace P S x)≤2*columnCost C i.val x := by
  have hp := train_pos P hs
  change trains P S^2*lens (ripple (railPlace P S (C.point (C.pick i.val false))))
    (ripple (railPlace P S (C.point (C.pick i.val true)))) (ripple (railPlace P S x))≤_
  unfold lens ripple railPlace columnCost
  field_simp
  have ht (r) := collapse_le P S x (C.point (C.pick i.val r))
  linarith only [ht false,ht true]

end CompressedPanel

section ClosedBlock

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}
variable {P : RailIntervals A} {C : ColumnRows A K} {n : ℕ}

theorem train_scale (hn : 0<n) (he : trains P S=R*railCap n) :
    trains P S^2*floorCost true n=4*R^2 := by
  rw [he,rail_reach,mul_pow,mul_pow]
  linarith only [congrArg (fun x : ℝ => 4*R^2*x) (floor_reach hn)]

variable [DecidableEq K]

theorem rolled_priced (hs : S.Nonempty) (hn : 0<n) (he : trains P S=R*railCap n)
    (hh : railServes C P R) :
    priced (rolledPanel P S) (rolledChart C P hs) (floorCost true n) := by
  intro i e ha
  change e=true at ha
  subst e
  have hv (x : ℝ) (hx : x∈Set.Icc (P.lo i.val) (P.hi i.val)) :
      (rolledChart C P hs).fee i (railPlace P S x)≤floorCost true n := by
    apply le_of_mul_le_mul_left _ (pow_pos (train_pos P hs) 2)
    rw [train_scale hn he]
    linarith only [rolled_cost C P hs i x,(hh i.val).2 x hx]
  refine ⟨place_valid _ hs _,place_valid _ hs _,place_order P hs (P.pos _).le,
    fun z => Prod.ext rfl ((hh _).1 z),?_,?_⟩
  · exact hv _ ⟨le_rfl,(P.pos _).le⟩
  exact hv _ ⟨(P.pos _).le,le_rfl⟩

theorem rolled_held (hs : S.Nonempty) (hn : 0<n) (he : trains P S=R*railCap n)
    (hh : railServes C P R) (hk : (rolledKeys C S).card≤n+1) :
    HeldChart (rolledPanel P S) (rolledChart C P hs) true false n := by
  have hp := rolled_priced hs hn he hh
  have ht := entries_over hp true
  rw [Fintype.card_coe] at ht
  exact ⟨rolled_spans P hs,hp,Or.inr rfl,ht.trans hk⟩

def exactLengths (n : ℕ) (R d : ℝ) := ∃ j<n,d=R*railCap n*halfWidth true n j

theorem block_pressure (he : trains P S=R*railCap S.card)
    (hh : railServes C P R) (hk : (rolledKeys C S).card≤S.card+1)
    (hi : i∈S) : exactLengths S.card R (P.hi i-P.lo i) ∧
      columnCost C i (P.hi i)=2*R^2 := by
  have hs : S.Nonempty := ⟨i,hi⟩
  have hv := rolled_held hs hs.card_pos he hh hk
  obtain ⟨j,_,hr,hl,hx⟩ := seam_matching hv (Fintype.card_coe _) ⟨i,hi⟩
  change railPlace P S (P.hi i)=_ at hr
  change railPlace P S (P.lo i)=_ at hl
  change (rolledChart C P hs).fee ⟨i,hi⟩ (railPlace P S (P.hi i))=_ at hx
  refine ⟨⟨j.val,j.isLt,?_⟩,le_antisymm ((hh _).2 _ ⟨(P.pos _).le,le_rfl⟩) ?_⟩
  · rw [←place_exact P hi,hr,hl,seam_width,he]
  have ht := rolled_cost C P hs ⟨i,hi⟩ (P.hi i)
  rw [hx,train_scale hs.card_pos he] at ht
  change 4*R^2≤2*columnCost C i (P.hi i) at ht
  linarith only [ht]

end ClosedBlock

section RailStrict

variable {m n k i j a b : ℕ} {R V U X Y Z h g t r : ℝ}

theorem rail_rises {n : ℕ} (h : 0<n) : n<railCap n := by
  have hq : (1:ℝ)<√2 := by
    rw [←sq_lt_sq₀ zero_le_one (by positivity),sq_sqrt (by norm_num)]
    norm_num
  have hn : (0:ℝ)<n := by exact_mod_cast h
  exact (lt_mul_of_one_lt_left hn hq).trans_le (rail_low _)

theorem rail_next_strict (hn : 0<n) : railCap (n+1)<2+railCap n := by
  have h : (((n+1)%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : (n+1)%2≤1)
  rw [←sq_lt_sq₀ (rail_nn _) (add_nonneg (by norm_num) (rail_nn _)),
    rail_sq,add_sq (2:ℝ),rail_sq,Nat.cast_add,Nat.cast_one]
  linarith only [h,rail_rises hn,Nat.cast_nonneg (α:=ℝ) (n%2)]

theorem rail_double_strict (n : ℕ) : 2+railCap n<railCap (n+2) := by
  rw [←sq_lt_sq₀ (add_nonneg (by norm_num) (rail_nn _)) (rail_nn _),add_sq,
    rail_sq,rail_sq,show (n+2)%2=n%2 by omega]
  push_cast
  linarith only [rail_ceiling n]

theorem rail_consecutive (hn : 0<n) : railCap n<railCap (n+1) := by
  rw [←sq_lt_sq₀ (rail_nn _) (rail_nn _),rail_sq,rail_sq,Nat.cast_add,Nat.cast_one]
  have h : ((n%2:ℕ):ℝ)≤1 := by exact_mod_cast (by omega : n%2≤1)
  linarith only [h,show (0:ℝ)<n by exact_mod_cast hn,Nat.cast_nonneg (α:=ℝ) ((n+1)%2)]

theorem rail_solo (hm : 0<m) (hn : 0<n)
    (he : 2+railCap (m+n-1)≤railCap m+railCap n) : m=1 ∨ n=1 := by
  by_contra! hh
  have h : ((m+n-1:ℕ):ℝ)=m+n-1 := by rw [Nat.cast_sub (by omega)];push_cast;rfl
  have hp : √2<(3:ℝ)/2 := by
    rw [←sq_lt_sq₀ (by positivity) (by norm_num),sq_sqrt (by norm_num)]
    norm_num
  have hu := rail_low (m+n-1)
  rw [h] at hu
  linarith only [hp,hu,he,rail_premium (by omega : 2≤m),rail_premium (by omega : 2≤n)]

theorem rail_exact_counts (hk : m+1≤k) (hu : k≤2*m)
    (hh : railOK m k i n) (hv : jointCap m k≤2*(i:ℝ)+railCap n) :
    i+n=m ∧ 2*i+n+1=k := by
  unfold railOK at hh
  have ht : i+n=m := by
    by_contra hn
    by_cases h : i=0
    · have hp := best_run (show railOK m k i (n+1) by unfold railOK;omega)
      linarith only [hp,hv,rail_consecutive hh.1]
    have hp := best_run (show railOK m k (i-1) (n+2) by unfold railOK;omega)
    rw [Nat.cast_sub (by omega : 1≤ i),Nat.cast_one] at hp
    linarith only [hp,hv,rail_double_strict n]
  refine ⟨ht,?_⟩
  by_contra hl
  have hp := best_run (show railOK m k (i+1) (n-1) by unfold railOK;omega)
  have hz := rail_next_strict (by omega : 0<n-1)
  rw [show n-1+1=n by omega] at hz
  rw [Nat.cast_succ] at hp
  linarith only [hp,hv,hz]

theorem joint_exact_counts (hk : m+1≤k) (hu : k≤2*m) (hm : 0< i) (hj : 2≤j)
    (hi : i≤m) (hl : j≤k) (hv : jointCap m k≤jointCap i j) : i=m ∧ j=k := by
  have hp := rail_choice hm hj
  have hh := rail_exact_counts hk hu ⟨hp.1,hp.2.1.trans hi,hp.2.2.trans hl⟩ hv
  unfold railOK at hp
  omega

end RailStrict

section RailGroups

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}
variable {P : RailIntervals A} {C : ColumnRows A K} {n : ℕ}
variable {k m t a b : ℕ}

theorem rail_just_one (h : exactLengths 1 R x) : x=2*R := by
  obtain ⟨i,hi,he⟩ := h
  rw [show i=0 by omega,rail_one] at he
  norm_num [halfWidth,vertical,horizontal,swing,denom] at he
  linarith only [he]

def bindingRows (C : ColumnRows A K) (P : RailIntervals A) (S : Finset A)
    (R : ℝ) (t n : ℕ) :=
  (∀ i∈S,(exactLengths n R (P.hi i-P.lo i) ∨ P.hi i-P.lo i=2*R) ∧
    columnCost C i (P.hi i)=2*R^2) ∧
  (0<t → ∃ i∈S,P.hi i-P.lo i=2*R)

theorem two_parts {a b n t : ℕ} (ha : 0<a) (hb : 0<b) (hn : a+b=n+1)
    (hr : 0<R) (hu : u≤R*railCap a) (hv : v≤R*(2*(t:ℝ)+railCap b))
    (he : u+v=R*(2*((t+1:ℕ):ℝ)+railCap n)) :
    u=R*railCap a ∧ v=R*(2*(t:ℝ)+railCap b) ∧ (a=1 ∨ b=1) := by
  have hh : a+b-1=n := by omega
  have hy := rail_join ha hb
  rw [hh] at hy
  rw [Nat.cast_succ] at he
  have hx := mul_le_mul_of_nonneg_left hy hr.le
  refine ⟨by linarith only [hx,hu,hv,he],by linarith only [hx,hu,hv,he],rail_solo ha hb ?_⟩
  rw [hh]
  apply le_of_mul_le_mul_left _ hr
  linarith only [hu,hv,he]

variable [DecidableEq K]

theorem rail_tag_max (h : railServes C P R) (S : Finset A) :
    (rolledKeys C S).card≤2*S.card := by
  refine Finset.card_biUnion_le.trans ?_
  have hh (i) : (columnNames C i).card=2 := column_size (h i).1
  simp only [hh,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  exact le_rfl

theorem rail_group_cap (hh : railServes C P R) (hr : 0≤R) (hs : S.Nonempty) :
    trains P S≤R*jointCap S.card (rolledKeys C S).card := by
  classical
  exact joint_subsets hr (q:=columnNames C) (fun i => column_size (hh i).1)
    (fun _ => column_lower hr hh) hs

theorem rail_group_price (hh : railServes C P R) (hr : 0≤R) (hs : S.Nonempty)
    (hm : S.card=t+n) (hk : (rolledKeys C S).card=S.card+t+1) :
    trains P S≤R*(2*(t:ℝ)+railCap n) := by
  have ha := rail_tag_max hh S
  have he := rail_group_cap hh hr hs
  rw [joint_mix (by omega : S.card+1≤(rolledKeys C S).card) ha,
    show (rolledKeys C S).card-S.card-1=t by omega,
    show 2*S.card-(rolledKeys C S).card+1=n by omega] at he
  exact he

theorem rail_partition [DecidableEq A] (hh : railServes C P R)
    (hs : S.Nonempty) (hk : (rolledKeys C S).card=S.card+(t+1)+1) :
    ∃ T U : Finset A,T.Nonempty ∧ U.Nonempty ∧ S=T∪U ∧
      S.card=T.card+U.card ∧ trains P S=trains P T+trains P U ∧
      (rolledKeys C T).card=T.card+1 ∧ (rolledKeys C U).card=U.card+t+1 := by
  have hp : S.card+1<(S.biUnion (columnNames C)).card := by
    unfold rolledKeys at hk
    omega
  obtain ⟨T,ht,hn,he,hd⟩ := split_slots (q:=columnNames C) (fun i => column_size (hh i).1) hs hp
  have hu := Finset.union_sdiff_of_subset ht.1
  have hv : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr ht.2
  have hf := Finset.card_sdiff_add_card_eq_card ht.1
  refine ⟨T,S \ T,hn,hv,hu.symm,by omega,?_,he,?_⟩
  · rw [trains,trains,trains,←Finset.sum_union Finset.disjoint_sdiff,hu]
  have hx := Finset.card_union_of_disjoint hd
  rw [←Finset.union_biUnion,hu] at hx
  unfold rolledKeys at *
  omega

end RailGroups

section RailBinding

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}
variable {P : RailIntervals A} {C : ColumnRows A K} {n : ℕ}
variable {k m t a b : ℕ}

theorem binding_solo (h : bindingRows C P S R t 1) (hi : i∈S) :
    P.hi i-P.lo i=2*R :=
  ((h.1 _ hi).1).elim rail_just_one id

theorem join_binding [DecidableEq A] {U : Finset A} (hs : S=T∪U)
    (ht : T.Nonempty) (hu : U.Nonempty) (ha : bindingRows C P T R 0 a)
    (hb : bindingRows C P U R t b) (hn : a+b=n+1) (hh : a=1 ∨ b=1) :
    bindingRows C P S R (t+1) n := by
  refine ⟨fun i hi => ?_,fun _ => ?_⟩
  · rw [hs,Finset.mem_union] at hi
    rcases hi with hi|hi
    · refine ⟨?_,(ha.1 i hi).2⟩
      rcases hh with h|h
      · rw [h] at ha
        exact Or.inr (binding_solo ha hi)
      rw [show n=a by omega]
      exact (ha.1 i hi).1
    refine ⟨?_,(hb.1 i hi).2⟩
    rcases hh with h|h
    · rw [show n=b by omega]
      exact (hb.1 i hi).1
    rw [h] at hb
    exact Or.inr (binding_solo hb hi)
  rw [hs]
  rcases hh with h|h
  · rw [h] at ha
    obtain ⟨i,hi⟩ := ht
    exact ⟨i,Finset.mem_union_left _ hi,binding_solo ha hi⟩
  rw [h] at hb
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,Finset.mem_union_right _ hi,binding_solo hb hi⟩

variable [DecidableEq K]

theorem binding_block (hh : railServes C P R) (hk : (rolledKeys C S).card≤S.card+1)
    (he : trains P S=R*railCap S.card) : bindingRows C P S R 0 S.card :=
  ⟨fun _ hi => ⟨Or.inl (block_pressure he hh hk hi).1,(block_pressure he hh hk hi).2⟩,
    fun h => (Nat.lt_irrefl _ h).elim⟩

theorem rails_balance (hh : railServes C P R) (hr : 0<R) (hs : S.Nonempty)
    (hm : S.card=t+n) (hk : (rolledKeys C S).card=S.card+t+1)
    (he : trains P S=R*(2*(t:ℝ)+railCap n)) : bindingRows C P S R t n := by
  classical
  induction t generalizing S n with
  | zero =>
    simp only [zero_add,add_zero,Nat.cast_zero,mul_zero] at hm hk he
    rw [←hm] at he ⊢
    exact binding_block hh hk.le he
  | succ t ih =>
    obtain ⟨T,U,ht,hu,hx,hc,hd,ht',hu'⟩ := rail_partition hh hs hk
    let b := U.card-t
    have hp : 0<b := by
      have ha := rail_tag_max hh U
      unfold b
      omega
    have hm' : U.card=t+b := by unfold b at *;omega
    have ha := column_lower hr.le hh ht
    change trains P T≤R*railCap ((rolledKeys C T).card-1) at ha
    rw [ht',Nat.add_sub_cancel] at ha
    have hb := rail_group_price hh hr.le hu hm' hu'
    have hn : T.card+b=n+1 := by omega
    obtain ⟨h₁,h₂,h₃⟩ := two_parts ht.card_pos hp hn hr ha hb (hd.symm.trans he)
    exact join_binding hx ht hu (binding_block hh ht'.le h₁) (ih hu hm' hu' h₂) hn h₃

end RailBinding

section ColumnUsed

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}
variable {P : RailIntervals A} {C : ColumnRows A K} {n : ℕ}
variable {k m t a b : ℕ}

structure JointBoundary [Fintype K] (m k : ℕ) (C : ColumnRows A K) (P : RailIntervals A) (S : Finset A)
    (R : ℝ) : Prop where
  low : m+1≤k
  high : k≤2*m
  slots : Fintype.card K≤k
  cells : S.card≤m
  live : S.Nonempty
  radius : 0<R
  chart : railServes C P R
  span : R*jointCap m k≤trains P S

variable [Fintype K]

theorem joint_cells (h : JointBoundary m k C P S R) :
    S.card=m ∧ Fintype.card K=k := by
  have hk : 2≤Fintype.card K := by
    classical
    exact (slots_min (q:=columnNames C) (fun i => column_size (h.chart i).1) h.live).trans
      (Finset.card_le_univ _)
  have he := h.span.trans (column_pay h.radius.le h.chart h.live)
  exact joint_exact_counts h.low h.high h.live.card_pos hk h.cells h.slots
    ((mul_le_mul_iff_right₀ h.radius).mp he)

theorem joint_uses (h : JointBoundary m k C P S R) (j : K) :
    ∃ i∈S,∃ z,C.pick i z=j := by
  classical
  have hh := h.span.trans (rail_group_cap h.chart h.radius.le h.live)
  have hk := slots_min (q:=columnNames C) (fun i => column_size (h.chart i).1) h.live
  have he := joint_exact_counts h.low h.high h.live.card_pos hk h.cells
    ((Finset.card_le_univ _).trans h.slots) ((mul_le_mul_iff_right₀ h.radius).mp hh)
  have ht := Finset.eq_univ_of_card _ (he.2.trans (joint_cells h).2.symm)
  have hm : j∈S.biUnion (columnNames C) := by rw [ht];exact Finset.mem_univ j
  obtain ⟨i,hi,ha⟩ := Finset.mem_biUnion.mp hm
  refine ⟨i,hi,?_⟩
  rcases Finset.mem_insert.mp ha with hp|hp
  · exact ⟨false,hp.symm⟩
  exact ⟨true,(Finset.mem_singleton.mp hp).symm⟩

theorem joint_boundary_rows (h : JointBoundary m k C P S R) :
    bindingRows C P S R (k-m-1) (2*m-k+1) := by
  classical
  have he := joint_cells h
  have hk := slots_min (q:=columnNames C) (fun i => column_size (h.chart i).1) h.live
  have hh := rail_group_cap h.chart h.radius.le h.live
  have hq := joint_exact_counts h.low h.high h.live.card_pos hk h.cells
    ((Finset.card_le_univ _).trans h.slots) ((mul_le_mul_iff_right₀ h.radius).mp (h.span.trans hh))
  have hn := h.high
  have hd := h.low
  have hk' : (rolledKeys C S).card=k := hq.2
  rw [hk',he.1] at hh
  have ht := hh.antisymm h.span
  rw [joint_mix hd hn] at ht
  exact rails_balance h.chart h.radius h.live (by omega) (by omega) ht

theorem joint_columns_unique (h : JointBoundary m k C P S R) :
    Function.Injective (fun j => (C.tag j,C.point j)) := by
  classical
  let q (j : K) := (C.tag j,C.point j)
  let T := Finset.univ.image q
  let u : K → ↥T := fun j => ⟨q j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let D : ColumnRows A (↥T) :=
    ⟨fun j => j.val.2,fun j => j.val.1,fun i z => u (C.pick i z)⟩
  have ht : JointBoundary m k D P S R :=
    ⟨h.low,h.high,by rw [Fintype.card_coe];exact Finset.card_image_le.trans (Finset.card_univ.trans_le h.slots),h.cells,h.live,h.radius,h.chart,h.span⟩
  have he := (joint_cells ht).2
  rw [Fintype.card_coe] at he
  have hh := (Finset.card_image_iff.mp (he.trans
    ((joint_cells h).2.symm.trans Finset.card_univ.symm)))
  exact fun _ _ hv => hh (Finset.mem_univ _) (Finset.mem_univ _) hv

end ColumnUsed

end Feedback

#print axioms Feedback.seam_space
#print axioms Feedback.seam_width
#print axioms Feedback.seam_before
#print axioms Feedback.seam_uncrossed
#print axioms Feedback.seam_fixed
#print axioms Feedback.seam_listing
#print axioms Feedback.seam_matching
#print axioms Feedback.train_pos
#print axioms Feedback.place_valid
#print axioms Feedback.place_order
#print axioms Feedback.place_exact
#print axioms Feedback.rolled_spans
#print axioms Feedback.rolled_cost
#print axioms Feedback.train_scale
#print axioms Feedback.rolled_priced
#print axioms Feedback.rolled_held
#print axioms Feedback.block_pressure
#print axioms Feedback.rail_rises
#print axioms Feedback.rail_next_strict
#print axioms Feedback.rail_double_strict
#print axioms Feedback.rail_consecutive
#print axioms Feedback.rail_solo
#print axioms Feedback.rail_exact_counts
#print axioms Feedback.joint_exact_counts
#print axioms Feedback.rail_just_one
#print axioms Feedback.two_parts
#print axioms Feedback.rail_tag_max
#print axioms Feedback.rail_group_cap
#print axioms Feedback.rail_group_price
#print axioms Feedback.rail_partition
#print axioms Feedback.binding_solo
#print axioms Feedback.join_binding
#print axioms Feedback.binding_block
#print axioms Feedback.rails_balance
#print axioms Feedback.joint_cells
#print axioms Feedback.joint_uses
#print axioms Feedback.joint_boundary_rows
#print axioms Feedback.joint_columns_unique
