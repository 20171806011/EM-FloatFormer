import TwoJointCenters

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RailIntervals

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}

structure RailIntervals (A : Type) where
  lo : A → ℝ
  hi : A → ℝ
  pos : ∀ i,lo i<hi i
  split : ∀ i j,i≠j → hi i≤lo j ∨ hi j≤lo i

variable {P : RailIntervals A}

def trains (P : RailIntervals A) (S : Finset A) :=
  ∑ j∈S,(P.hi j-P.lo j)

def collapseAt (P : RailIntervals A) (S : Finset A) (x : ℝ) :=
  ∑ j∈S,(min (P.hi j) x-min (P.lo j) x)

theorem rail_last (P : RailIntervals A) (hs : S.Nonempty) :
    ∃ i∈S,∀ j∈S,j≠i → P.hi j≤P.lo i := by
  obtain ⟨i,hi,he⟩ := Finset.exists_max_image S P.lo hs
  refine ⟨i,hi,fun j hj h => (P.split j i h).resolve_right ?_⟩
  exact ((he j hj).trans_lt (P.pos i)).not_ge

theorem rail_order_sum {q : ℝ → ℝ} (hq : Monotone q)
    (hv : ∀ i∈S,P.hi i≤v) (hu : ∀ i∈S,u≤P.lo i) (h : u≤v) :
    ∑ j∈S,(q (P.hi j)-q (P.lo j)) ≤ q v-q u := by
  classical
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [Finset.sum_empty]
      exact sub_nonneg.mpr (hq h)
    obtain ⟨i,hi,he⟩ := rail_last P hs
    have ht := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun j hj => he j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      (fun j hj => hu j (Finset.mem_erase.mp hj).2) (hu i hi)
    rw [←Finset.sum_erase_add _ _ hi]
    linarith only [ht,hq (hv i hi)]

theorem length_inside (P : RailIntervals A) (S : Finset A) (x : ℝ) :
    collapseAt P S x∈Set.Icc 0 (trains P S) := by
  constructor
  · apply Finset.sum_nonneg
    exact fun i _ => sub_nonneg.mpr (min_le_min (P.pos i).le le_rfl)
  apply Finset.sum_le_sum
  intro i _
  have h := P.pos i
  simp only [min_def]
  split_ifs <;> linarith

theorem squeeze_ant (h : x≤y) : Monotone (fun z : ℝ => min z y-min z x) := by
  intro a b hab
  simp only [min_def]
  split_ifs <;> linarith

theorem collapse_delta (P : RailIntervals A) (S : Finset A) (h : x≤y) :
    collapseAt P S y-collapseAt P S x∈Set.Icc 0 (y-x) := by
  let q := fun z : ℝ => min z y-min z x
  have he : collapseAt P S y-collapseAt P S x=∑ j∈S,(q (P.hi j)-q (P.lo j)) := by
    rw [collapseAt,collapseAt,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold q
    ring
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (squeeze_ant h (P.pos i).le)),?_⟩
  rcases S.eq_empty_or_nonempty with rfl|hs
  · rw [Finset.sum_empty]
    exact sub_nonneg.mpr h
  obtain ⟨i,hi,hu⟩ := Finset.exists_min_image S P.lo hs
  obtain ⟨j,hj,hv⟩ := Finset.exists_max_image S P.hi hs
  have ht := rail_order_sum (P:=P) (squeeze_ant h) hv hu ((P.pos i).le.trans (hv _ hi))
  have hh : q (P.hi j)≤y-x := by unfold q;simp only [min_def];split_ifs <;> linarith
  have hh' : 0≤q (P.lo i) := sub_nonneg.mpr (min_le_min le_rfl h)
  exact ht.trans (by change q _-q _≤_;linarith only [hh,hh'])

theorem collapse_le (P : RailIntervals A) (S : Finset A) (x y : ℝ) :
    (collapseAt P S x-collapseAt P S y)^2≤(x-y)^2 := by
  rcases le_total y x with h|h
  · exact pow_le_pow_left₀ (collapse_delta P S h).1 (collapse_delta P S h).2 _
  rw [sub_sq_comm,sub_sq_comm x]
  exact pow_le_pow_left₀ (collapse_delta P S h).1 (collapse_delta P S h).2 _

end RailIntervals

section CollapseHits

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}
variable {P : RailIntervals A}

theorem collapse_full (h : ∀ i∈S,P.hi i≤x) : collapseAt P S x=trains P S := by
  unfold collapseAt trains
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq_left (h i hi),min_eq_left ((P.pos i).le.trans (h i hi))]

theorem collapse_zero (h : ∀ i∈S,x≤P.lo i) : collapseAt P S x=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [min_eq_right ((h i hi).trans (P.pos i).le),min_eq_right (h i hi),sub_self]

theorem collapse_hits (hs : S.Nonempty) (hx : x∈Set.Icc 0 (trains P S)) :
    ∃ i∈S,∃ z∈Set.Icc (P.lo i) (P.hi i),collapseAt P S z=x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨i,hi,he⟩ := rail_last P hs
    let T := S.erase i
    have hh : trains P S=trains P T+(P.hi i-P.lo i) :=
      (Finset.sum_erase_add _ _ hi).symm
    have hu (z : ℝ) : collapseAt P S z=collapseAt P T z+
        (min (P.hi i) z-min (P.lo i) z) :=
      (Finset.sum_erase_add _ _ hi).symm
    have hT (j : A) (hj : j∈T) : P.hi j≤P.lo i :=
      he j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
    by_cases h : x<trains P T
    · have ht : T.Nonempty := by
        by_contra hn
        have hz : trains P T=0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hn,trains,Finset.sum_empty]
        linarith only [h,hz,hx.1]
      obtain ⟨j,hj,z,hz,rfl⟩ := ih T (Finset.erase_ssubset hi) ht ⟨hx.1,h.le⟩
      have hz' := hz.2.trans (hT _ hj)
      refine ⟨j,(Finset.mem_erase.mp hj).2,z,hz,?_⟩
      rw [hu,min_eq_right (hz'.trans (P.pos i).le),min_eq_right hz',sub_self,add_zero]
    let z := P.lo i+(x-trains P T)
    have hz : z∈Set.Icc (P.lo i) (P.hi i) := by
      unfold z
      exact ⟨by linarith only [h],by linarith only [hx.2,hh]⟩
    refine ⟨i,hi,z,hz,?_⟩
    rw [hu,collapse_full (fun j hj => (hT j hj).trans hz.1),
      min_eq_right hz.2,min_eq_left hz.1]
    unfold z
    ring

end CollapseHits

section RailSplit

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}

variable [DecidableEq A] [DecidableEq K] {q : A → Finset K}

theorem split_slots (hq : ∀ i,(q i).card=2) (hs : S.Nonempty)
    (hk : S.card+1<(S.biUnion q).card) :
    ∃ T ⊂ S,T.Nonempty ∧ (T.biUnion q).card=T.card+1 ∧ Disjoint (T.biUnion q) ((S \ T).biUnion q) := by
  let B := S.powerset.filter fun U => U.Nonempty ∧ (U.biUnion q).card≤U.card+1
  have hb : B.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hi),Finset.singleton_nonempty _,?_⟩⟩
    rw [Finset.singleton_biUnion,hq,Finset.card_singleton]
  obtain ⟨T,ht,he⟩ := Finset.exists_max_image B Finset.card hb
  obtain ⟨ht',hn,hu⟩ := Finset.mem_filter.mp ht
  have hh := Finset.mem_powerset.mp ht'
  have hd : T≠S := by
    intro h
    rw [h] at hu
    exact hk.not_ge hu
  have ht'' := Finset.ssubset_iff_subset_ne.mpr ⟨hh,hd⟩
  have hmax (i) (hi : i∈S) (hv : i∉T) : T.card+2<((q i) ∪ (T.biUnion q)).card := by
    by_contra! hl
    have ha : (insert i T:Finset A)∈B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hi hh),Finset.insert_nonempty _ _,?_⟩
      rw [Finset.biUnion_insert,Finset.card_insert_of_notMem hv]
      exact hl
    have ha' := he _ ha
    rw [Finset.card_insert_of_notMem hv] at ha'
    omega
  refine ⟨T,ht'',hn,?_,Finset.disjoint_left.mpr ?_⟩
  · obtain ⟨i,hi,hv⟩ := (Finset.ssubset_iff_of_subset hh).mp ht''
    have hx := Finset.card_union_add_card_inter (q i) (T.biUnion q)
    rw [hq] at hx
    have hz := hmax i hi hv
    omega
  intro j hj hl
  obtain ⟨i,hi,hj'⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨hi',hv⟩ := Finset.mem_sdiff.mp hi
  have hx := Finset.card_union_add_card_inter (q i) (T.biUnion q)
  have hy : (q i ∩ T.biUnion q).Nonempty := ⟨j,Finset.mem_inter.mpr ⟨hj',hj⟩⟩
  rw [hq] at hx
  have hz := hy.card_pos
  have ha := hmax i hi' hv
  omega

omit [DecidableEq A] in
theorem slots_min (hq : ∀ i,(q i).card=2) (hs : S.Nonempty) : 2≤(S.biUnion q).card := by
  obtain ⟨i,hi⟩ := hs
  exact (hq i).symm.trans_le (Finset.card_le_card fun j hj =>
    Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)

theorem joint_subsets {P : RailIntervals A} (hr : 0≤R) (hq : ∀ i,(q i).card=2)
    (hb : ∀ T : Finset A,T.Nonempty → trains P T≤R*railCap ((T.biUnion q).card-1))
    (hs : S.Nonempty) : trains P S≤R*jointCap S.card (S.biUnion q).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (S.biUnion q).card≤S.card+1
    · rw [joint_thin (slots_min hq hs) h]
      exact hb S hs
    obtain ⟨T,ht,hn,_,hd⟩ := split_slots hq hs (lt_of_not_ge h)
    have ht' := Finset.ssubset_iff_subset_ne.mp ht
    have hu := Finset.union_sdiff_of_subset ht'.1
    have hv : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr ht.2
    have hl : S \ T ⊂ S := by
      apply (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,ht'.1 hi,fun he => (Finset.mem_sdiff.mp he).2 hi⟩
    have hp := joint_pair hn.card_pos (slots_min hq hn) hv.card_pos (slots_min hq hv)
    have he : T.card+(S \ T).card=S.card := by
      rw [←Finset.card_union_of_disjoint Finset.disjoint_sdiff,hu]
    have hk : (T.biUnion q).card+((S \ T).biUnion q).card=(S.biUnion q).card := by
      rw [←Finset.card_union_of_disjoint hd,←Finset.union_biUnion,hu]
    have hh : trains P T+trains P (S \ T)=trains P S := by
      rw [trains,trains,←Finset.sum_union Finset.disjoint_sdiff,hu,trains]
    rw [he,hk] at hp
    have hy := mul_le_mul_of_nonneg_left hp hr
    rw [mul_add] at hy
    rw [←hh]
    exact (add_le_add (ih T ht hn) (ih _ hl hv)).trans hy

end RailSplit

section ColumnRows

variable {A K : Type} {x y u v V R : ℝ} {S T : Finset A} {i j : A}

structure ColumnRows (A K : Type) where
  point : K → ℝ
  tag : K → Bool
  pick : A → Bool → K

variable {P : RailIntervals A} {C : ColumnRows A K}

def columnValid (C : ColumnRows A K) (i : A) := ∀ z,C.tag (C.pick i z)=z

def columnCost (C : ColumnRows A K) (i : A) (x : ℝ) :=
  (x-C.point (C.pick i false))^2+(x-C.point (C.pick i true))^2

def railServes (C : ColumnRows A K) (P : RailIntervals A) (R : ℝ) :=
  ∀ i,columnValid C i ∧ ∀ x∈Set.Icc (P.lo i) (P.hi i),columnCost C i x≤2*R^2

theorem column_pair (h : columnValid C i) : C.pick i false≠C.pick i true :=
  fun he => Bool.false_ne_true ((h false).symm.trans ((congrArg C.tag he).trans (h true)))

variable [DecidableEq K]

def columnNames (C : ColumnRows A K) (i : A) : Finset K :=
  {C.pick i false,C.pick i true}

theorem column_size (h : columnValid C i) : (columnNames C i).card=2 :=
  Finset.card_pair (column_pair h)

theorem column_lower (hr : 0≤R) (h : railServes C P R) (hs : S.Nonempty) :
    trains P S≤R*railCap ((S.biUnion (columnNames C)).card-1) := by
  let U := S.biUnion (columnNames C)
  let g (j : ↥U) := collapseAt P S (C.point j.val)
  have hh : pairsCover g (trains P S) R := by
    intro x hx
    obtain ⟨i,hi,z,hz,rfl⟩ := collapse_hits hs hx
    have hu : C.pick i false∈U :=
      Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_self _ _⟩
    have hv : C.pick i true∈U :=
      Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    refine ⟨⟨_,hu⟩,⟨_,hv⟩,fun he => column_pair (h i).1 (congrArg Subtype.val he),?_⟩
    exact (add_le_add (collapse_le _ _ _ _) (collapse_le _ _ _ _)).trans ((h i).2 z hz)
  have hu : 2≤U.card := slots_min (q:=columnNames C) (fun i => column_size (h i).1) hs
  have ht := rail_pair_bound hr (u:=g) (fun i => length_inside _ _ _) hh
    (by rw [Fintype.card_coe];exact hu)
  rw [Fintype.card_coe] at ht
  exact ht

omit [DecidableEq K] in
theorem column_pay [Fintype K] (hr : 0≤R) (h : railServes C P R)
    (hs : S.Nonempty) : trains P S≤R*jointCap S.card (Fintype.card K) := by
  classical
  have hv (i : A) : (columnNames C i).card=2 := column_size (h i).1
  exact (joint_subsets hr hv (fun _ => column_lower hr h) hs).trans
    (mul_le_mul_of_nonneg_left (joint_le hs.card_pos (slots_min hv hs) le_rfl
      (Finset.card_le_univ _)) hr)

omit [DecidableEq K] in
theorem column_each (hr : 0≤R) (h : railServes C P R) (i : A) :
    P.hi i-P.lo i≤2*R := by
  classical
  have hh := column_lower hr h (Finset.singleton_nonempty i)
  rw [trains,Finset.sum_singleton,Finset.singleton_biUnion,column_size (h i).1,
    show (2:ℕ)-1=1 from rfl,rail_one,mul_comm] at hh
  exact hh

end ColumnRows

end Feedback

#print axioms Feedback.rail_last
#print axioms Feedback.rail_order_sum
#print axioms Feedback.length_inside
#print axioms Feedback.squeeze_ant
#print axioms Feedback.collapse_delta
#print axioms Feedback.collapse_le
#print axioms Feedback.collapse_full
#print axioms Feedback.collapse_zero
#print axioms Feedback.collapse_hits
#print axioms Feedback.split_slots
#print axioms Feedback.slots_min
#print axioms Feedback.joint_subsets
#print axioms Feedback.column_pair
#print axioms Feedback.column_size
#print axioms Feedback.column_lower
#print axioms Feedback.column_pay
#print axioms Feedback.column_each
