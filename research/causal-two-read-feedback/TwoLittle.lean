import TwoWindowCost

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Five

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem few_outcomes (k : ℕ) :
    (4-(k:ℝ))*halfSpan^2/4≤leastLoud k := by
  obtain ⟨M,K,L,_,_,_,D,_,_,hl,hd⟩ := late_end k false
  obtain ⟨I,hi,_,hp⟩ := raw_envelope hd
  obtain ⟨u,v,hu⟩ := take_corners hi hp (Or.inr rfl) (least_loud k).1
  have he : (Fintype.card L:ℝ)≤k+4 := by exact_mod_cast hl
  linarith only [cost_endpoints hu,mul_le_mul_of_nonneg_right he (sq_nonneg halfSpan)]

theorem four_exact : leastLoud 0=halfSpan^2 := by
  apply le_antisymm ((least_loud 0).2.2 _ _ (flat_price 0))
  have h := few_outcomes 0
  norm_num at h
  linarith only [h]

theorem six_exact : leastLoud 2=sixCost := by
  apply le_antisymm (price_required (k:=2) (end_six false))
  exact six_floor (by norm_num) (late_end 2 false)

def fiveVector (j : ℕ) :=
  if j=0 then weak else if j<4 then middle else strong

theorem center_inside : weak<middle ∧ middle<strong := by
  constructor <;> linarith only [middle_range,weak_range,strong_range]

def fiveList : OrderedLoud where
  v := fiveVector
  inside j := by
    unfold fiveVector
    split_ifs <;> constructor <;> linarith only [center_inside]
  asc := by
    intro i j hij
    unfold fiveVector
    split_ifs <;> first | omega | linarith only [center_inside]

def fiveCost := 3*halfSpan^2/4

theorem five_gate : edgeAt fiveList 1 1=middle := by
  change (weak+strong)/2=middle
  linarith only [radial_values]

theorem five_costs :
    pane fiveList 0 weak=fiveCost ∧ pane fiveList 1 strong=fiveCost ∧
    pane fiveList 0 middle=halfSpan^2/4 ∧ pane fiveList 1 middle=halfSpan^2/4 := by
  simp only [pane,expand_four,fiveList]
  have hh : fiveVector 0=weak := rfl
  have ha : fiveVector 1=middle := rfl
  have hb : fiveVector 2=middle := rfl
  have hc : fiveVector 3=middle := rfl
  have hd : fiveVector 4=strong := rfl
  norm_num only [hh,ha,hb,hc,hd,Nat.reduceAdd]
  rw [radial_values.1,radial_values.2]
  unfold fiveCost
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem five_priced : pricedWindows fiveList 1 fiveCost := by
  obtain ⟨hl,hr,ha,hb⟩ := five_costs
  have hm : halfSpan^2/4≤fiveCost := by unfold fiveCost;linarith only [sq_nonneg halfSpan]
  intro i hi
  interval_cases i
  · rw [edge_first,five_gate,hl,ha]
    exact ⟨le_rfl,hm⟩
  rw [five_gate,edge_last,hb,hr]
  exact ⟨hm,le_rfl⟩

theorem five_exact : leastLoud 1=fiveCost := by
  apply le_antisymm ((least_loud 1).2.2 _ _ five_priced)
  unfold fiveCost
  convert few_outcomes 1 using 1
  norm_num

end Five

section LittleOnline

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem outer_registered (A : OrderedLoud) (h : i=0 ∨ i=k+1) :
    ∃ q : ℚ,(q:ℝ)=cutAt A k i := by
  rcases h with rfl|rfl
  · exact ⟨0,by rw [cut_left,Rat.cast_zero]⟩
  exact ⟨1,by rw [cut_right,Rat.cast_one]⟩

theorem four_running (s : Bool) :
    ∃ m,affordable true s m (2*sliceSize s 0) 4 (leastLoud 0) := by
  rw [four_exact]
  apply run_windows (flat_price 0)
  intro i hi j hj hk _
  exact outer_registered _ (by omega)

theorem five_clear : registeredEnds fiveList 1 fiveCost := by
  intro i hi j hj hk he
  by_cases h : j=1
  · subst j
    rw [five_gate] at he
    have hl : halfSpan^2/4<fiveCost := by
      unfold fiveCost
      nlinarith only [span_range]
    interval_cases i
    · exact (hl.ne (five_costs.2.2.1.symm.trans he)).elim
    exact (hl.ne (five_costs.2.2.2.symm.trans he)).elim
  exact outer_registered _ (by omega)

theorem five_running (s : Bool) :
    ∃ m,affordable true s m (2*sliceSize s 1) 5 (leastLoud 1) := by
  rw [five_exact]
  exact run_windows five_priced five_clear s

end LittleOnline

section SevenRatios

theorem cube_two : ∃ z : ℝ,z∈Set.Icc (5/4:ℝ) (63/50) ∧ z^3=2 := by
  have hc : Continuous (fun z : ℝ => z^3) := by fun_prop
  exact intermediate_value_Icc (by norm_num : (5:ℝ)/4≤63/50) hc.continuousOn
    (show (2:ℝ) ∈ Set.Icc ((5/4:ℝ)^3) ((63/50:ℝ)^3) by constructor <;> norm_num)

def doubleRoot : ℝ := Classical.choose cube_two
def outerRatio := 2-doubleRoot
def innerRatio := doubleRoot^2-1

theorem double_root : doubleRoot∈Set.Icc (5/4:ℝ) (63/50) ∧ doubleRoot^3=2 :=
  Classical.choose_spec cube_two

theorem outer_band : 37/50≤outerRatio ∧ outerRatio≤3/4 := by
  unfold outerRatio
  obtain ⟨h₁,h₂⟩ := double_root.1
  constructor <;> linarith only [h₁,h₂]

theorem inner_band : 1/2≤ innerRatio ∧ innerRatio≤3/5 := by
  unfold innerRatio
  obtain ⟨h₁,h₂⟩ := double_root.1
  constructor <;> nlinarith only [h₁,h₂]

theorem seven_pressure : outerRatio=(2-outerRatio)*innerRatio := by
  unfold outerRatio innerRatio
  linarith only [double_root.2]

theorem seven_values :
    3-2*outerRatio-2*innerRatio-innerRatio^2=0 := by
  unfold outerRatio innerRatio
  linarith only [congrArg (fun z => z*doubleRoot) double_root.2]

def sevenCost := halfSpan^2*(outerRatio^2+2*innerRatio^2)/4

theorem seven_range : 0<sevenCost ∧ sevenCost<1/4 := by
  have hv : 0<outerRatio := by linarith only [outer_band]
  have hw : 0< innerRatio := by linarith only [inner_band]
  have hd : 0<halfSpan := by linarith only [span_range]
  have ha : outerRatio^2+2*innerRatio^2≤2 := by nlinarith only [outer_band,inner_band]
  have hb : halfSpan^2<1/2 := by nlinarith only [span_range]
  unfold sevenCost
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg halfSpan),hb]⟩

def sevenRow (i : ℕ) :=
  if i=0 then weak else if i=1 then middle-outerRatio*halfSpan
  else if i=2 then middle-innerRatio*halfSpan
  else if i=3 then middle
  else if i=4 then middle+innerRatio*halfSpan
  else if i=5 then middle+outerRatio*halfSpan else strong

theorem seven_increases : Monotone sevenRow := by
  apply monotone_nat_of_le_succ
  intro i
  have hh : 0<halfSpan := by linarith only [span_range]
  have hl := mul_le_mul_of_nonneg_right (show 0≤ innerRatio by linarith only [inner_band]) hh.le
  have hu := mul_le_mul_of_nonneg_right
    (show innerRatio≤outerRatio by linarith only [inner_band,outer_band]) hh.le
  have h₀ := mul_le_mul_of_nonneg_right (show outerRatio≤1 by linarith only [outer_band]) hh.le
  by_cases hi : i≤5
  · interval_cases i <;> norm_num [sevenRow] <;>
      linarith only [hl,hu,h₀,radial_values]
  have he (j : ℕ) (hj : 5<j) : sevenRow j=strong := by
    unfold sevenRow
    split_ifs <;> first | omega | rfl
  rw [he _ (by omega),he (i+1) (by omega)]

def sevenList : OrderedLoud where
  v := sevenRow
  inside i := by
    constructor
    · exact seven_increases (show 0≤ i by omega)
    have he : sevenRow (i+6)=strong := by
      simp [sevenRow]
    exact (seven_increases (show i≤ i+6 by omega)).trans_eq he
  asc := seven_increases

end SevenRatios

section SevenWindows

theorem neighbor_same (A : OrderedLoud) {i k : ℕ} (hi : i<k) :
    pane A i (edgeAt A k (i+1))=pane A (i+1) (edgeAt A k (i+1)) := by
  rw [edgeAt,ite_eq_right (by omega),ite_eq_left (show i+1≤k from hi)]
  simp only [Nat.add_sub_cancel,pane,expand_four,seamAt]
  ring

theorem seven_outer_left : pane sevenList 0 weak=sevenCost := by
  have hh := congrArg (fun x : ℝ => x*halfSpan^2) seven_values
  norm_num [pane,expand_four,sevenList,sevenRow,sevenCost]
  rw [radial_values.1]
  linarith only [hh]

theorem seven_outer_right : pane sevenList 3 strong=sevenCost := by
  have hh := congrArg (fun x : ℝ => x*halfSpan^2) seven_values
  norm_num [pane,expand_four,sevenList,sevenRow,sevenCost]
  rw [radial_values.2]
  linarith only [hh]

theorem seven_center_price : pane sevenList 1 (edgeAt sevenList 3 2)=sevenCost := by
  norm_num [pane,expand_four,sevenList,sevenRow,sevenCost,edgeAt,seamAt]
  ring

theorem side_credit :
    ((1+innerRatio)*halfSpan/2)*((innerRatio+outerRatio/2-1)*halfSpan)≤0 := by
  have hd : 0<halfSpan := by linarith only [span_range]
  have h₁ : 0<1+innerRatio := by linarith only [inner_band]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [inner_band,outer_band]) hd.le)

theorem seven_first_price : pane sevenList 0 (edgeAt sevenList 3 1)≤sevenCost := by
  rw [←seven_outer_left]
  norm_num [pane,expand_four,sevenList,sevenRow,edgeAt,seamAt]
  rw [radial_values.1]
  linarith only [side_credit]

theorem seven_third_price : pane sevenList 3 (edgeAt sevenList 3 3)≤sevenCost := by
  rw [←seven_outer_right]
  norm_num [pane,expand_four,sevenList,sevenRow,edgeAt,seamAt]
  rw [radial_values.2]
  linarith only [side_credit]

theorem seven_priced : pricedWindows sevenList 3 sevenCost := by
  have ha := neighbor_same sevenList (show 0<3 by decide)
  have hb := neighbor_same sevenList (show 1<3 by decide)
  have hc := neighbor_same sevenList (show 2<3 by decide)
  intro i hi
  interval_cases i
  · exact ⟨seven_outer_left.le,seven_first_price⟩
  · exact ⟨ha.symm.trans_le seven_first_price,seven_center_price.le⟩
  · exact ⟨hb.symm.trans_le seven_center_price.le,hc.trans_le seven_third_price⟩
  exact ⟨seven_third_price,seven_outer_right.le⟩

end SevenWindows

section SevenReduction

def spreadOne (A : OrderedLoud) := (A.v 5-A.v 1)/2
def spreadTwo (A : OrderedLoud) := (A.v 4-A.v 2)/2
def sevenGate (A : OrderedLoud) := edgeAt A 3 2
def sevenSides (A : OrderedLoud) := (pane A 0 weak+pane A 3 strong)/2
def sevenCore (A : OrderedLoud) := pane A 1 (sevenGate A)

def sideBound (u v : ℝ) :=
  ((halfSpan-u)^2+(halfSpan-v)^2+halfSpan^2)/4

def coreBound (u v : ℝ) := (u^2+2*v^2)/4

theorem sides_reduced (A : OrderedLoud) :
    sideBound (spreadOne A) (spreadTwo A)+(sevenGate A-middle)^2/4≤sevenSides A := by
  have ha : sevenGate A=(A.v 1+A.v 5)/2 := rfl
  rw [ha]
  simp only [spreadOne,spreadTwo,sideBound,sevenSides,pane,expand_four]
  rw [radial_values.1,radial_values.2]
  linarith only [sq_nonneg (A.v 0-(middle-halfSpan)),sq_nonneg (A.v 6-(middle+halfSpan)),
    sq_nonneg ((A.v 2+A.v 4)/2-middle),sq_nonneg (A.v 3-middle)]

theorem core_reduced (A : OrderedLoud) :
    coreBound (spreadOne A) (spreadTwo A)≤sevenCore A := by
  have ha : sevenGate A=(A.v 1+A.v 5)/2 := rfl
  simp only [spreadOne,spreadTwo,coreBound,sevenCore,pane,expand_four,ha]
  linarith only [sq_nonneg (A.v 3-(A.v 1+A.v 5)/2),
    sq_nonneg ((A.v 2+A.v 4)/2-(A.v 1+A.v 5)/2)]

theorem corner_eq :
    sideBound (outerRatio*halfSpan) (innerRatio*halfSpan)=sevenCost := by
  unfold sideBound sevenCost
  linarith only [congrArg (fun x : ℝ => x*halfSpan^2) seven_values]

theorem core_eq :
    coreBound (outerRatio*halfSpan) (innerRatio*halfSpan)=sevenCost := by
  unfold coreBound sevenCost
  ring

theorem reduced_pays (u v : ℝ) : sevenCost≤
    outerRatio*sideBound u v+(1-outerRatio)*coreBound u v := by
  have hh : 0≤2-outerRatio := by linarith only [outer_band]
  have h₀ := sq_nonneg (u-outerRatio*halfSpan)
  have h₁ := mul_nonneg hh (sq_nonneg (v-innerRatio*halfSpan))
  have hp := congrArg (fun a : ℝ => a*(v-innerRatio*halfSpan)*halfSpan) seven_pressure
  have ha := congrArg (fun a : ℝ => outerRatio*a) corner_eq
  have hb := congrArg (fun a : ℝ => (1-outerRatio)*a) core_eq
  unfold sideBound at ha ⊢
  unfold coreBound at hb ⊢
  linarith only [ha,hb,h₀,h₁,hp]

theorem seven_dual (A : OrderedLoud) :
    sevenCost+outerRatio*(sevenGate A-middle)^2/4≤
      outerRatio*sevenSides A+(1-outerRatio)*sevenCore A := by
  have hl : 0≤outerRatio := by linarith only [outer_band]
  have hr : 0≤1-outerRatio := by linarith only [outer_band]
  linarith only [mul_le_mul_of_nonneg_left (sides_reduced A) hl,
    mul_le_mul_of_nonneg_left (core_reduced A) hr,reduced_pays (spreadOne A) (spreadTwo A)]

end SevenReduction

section SevenClose

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}


theorem seven_three (h : pricedWindows A 3 C) :
    sevenSides A≤C ∧ sevenCore A≤C := by
  have ha : pane A 0 weak≤C := (h 0 (by decide)).1
  have hb : pane A 3 strong≤C := (h 3 le_rfl).2
  exact ⟨by unfold sevenSides;linarith only [ha,hb],(h 1 (by decide)).2⟩

theorem dual_pays (h : pricedWindows A 3 C) :
    sevenCost+outerRatio*(sevenGate A-middle)^2/4≤C := by
  obtain ⟨ha,hb⟩ := seven_three h
  have hp := mul_le_mul_of_nonneg_left ha (show 0≤outerRatio by linarith only [outer_band])
  have hq := mul_le_mul_of_nonneg_left hb (show 0≤1-outerRatio by linarith only [outer_band])
  exact (seven_dual A).trans (by linarith only [hp,hq])

theorem seven_exact : leastLoud 3=sevenCost := by
  obtain ⟨A,h⟩ := (least_loud 3).2.1
  have hh : 0≤outerRatio := by linarith only [outer_band]
  exact le_antisymm ((least_loud 3).2.2 _ _ seven_priced)
    (by linarith only [dual_pays h,mul_nonneg hh (sq_nonneg (sevenGate A-middle))])

theorem central_fee (h : pricedWindows A 3 C) :
    sevenCost-3*(C-sevenCost)≤sevenCore A := by
  have hh : 0≤outerRatio := by linarith only [outer_band]
  obtain ⟨ha,hb⟩ := seven_three h
  have hp := mul_le_mul_of_nonneg_left ha hh
  have hq := mul_le_mul_of_nonneg_right outer_band.2 (sub_nonneg.mpr hb)
  linarith only [hp,hq,seven_dual A,mul_nonneg hh (sq_nonneg (sevenGate A-middle))]

def tightSeven (m : ℕ) := sevenCost+guardWidth m^2/256

theorem seven_tolerance (m : ℕ) :
    tightSeven m=sevenCost+pix (8*m+32) := by
  unfold tightSeven guardWidth
  rw [show 8*m+32=4*m+12+(4*m+12)+8 by omega]
  unfold pix
  rw [pow_add,pow_add]
  ring

theorem guarded_seven (m : ℕ) : sevenCost<tightSeven m ∧ tightSeven m<1/2 := by
  unfold tightSeven
  have hp := guard_positive m
  constructor
  · linarith only [sq_pos_of_pos hp]
  nlinarith only [hp,guard_small m,seven_range]

theorem seven_points {m : ℕ} (h : pricedWindows A 3 (tightSeven m)) :
    |sevenGate A-middle|≤guardWidth m/4 := by
  have he := dual_pays h
  have hp := mul_le_mul_of_nonneg_right outer_band.1 (sq_nonneg (sevenGate A-middle))
  unfold tightSeven at he
  rw [←sq_le_sq₀ (abs_nonneg _) (by have := guard_positive m;positivity),sq_abs]
  linarith only [he,hp,sq_nonneg (guardWidth m)]

end SevenClose

section SevenBarrier

variable {A : OrderedLoud} {i j k : ℕ} {t x C : ℝ}
  {M K L : Type} {D : SDevice M K L} {m : M} {e s online : Bool} {I : Panel M}


theorem seven_center_abs {n : ℕ} (h : pricedWindows A 3 (tightSeven n)) :
    |cutAt A 3 2-crossing|≤guardWidth n/2 := by
  have hp := seven_points h
  have ha := cut_unit A 3 2
  have he : intensity (cutAt A 3 2)=sevenGate A := intensity_peel (edge_inside _ _ _)
  rcases le_total (cutAt A 3 2) crossing with hl|hl
  · have hd := (intensity_diff crossing_unit ha hl).1
    rw [he,crossing_value] at hd
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [(abs_le.mp hp).1,hd,guard_positive n]
  have hd := (intensity_diff ha crossing_unit hl).1
  rw [he,crossing_value] at hd
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [(abs_le.mp hp).2,hd,guard_positive n]

theorem seven_blocked [Fintype L] {n : ℕ} (hl : Fintype.card L≤7)
    (hs : spans I s) (hp : rawPriced I D (tightSeven n)) (e : Bool) :
    blocked I e crossing (guardWidth n) := by
  obtain ⟨A,⟨H⟩⟩ := sorted_loud D (k:=3) hl
  have hc : tightSeven n≤1 := by linarith only [guarded_seven n]
  have ha := necessary_windows H hs hp hc
  let z := cutAt A 3 2
  have hdist : |z-crossing|≤guardWidth n/2 := seven_center_abs ha
  have he : intensity z=sevenGate A := intensity_peel (edge_inside _ _ _)
  intro m u v hu hv h₁ h₂
  obtain ⟨hx,_,_,hg,_⟩ := hp m e hu.1
  have hh := correctly_keyed hx (hg.trans hc)
  have hy : intensity z∈Set.Icc (edgeAt A 3 1) (edgeAt A 3 2) := by
    rw [he]
    exact ⟨edge_asc _ _ (by norm_num : 1≤2),le_rfl⟩
  have hm := pane_bound H hh e (i:=1) (by norm_num) (cut_unit A 3 2) hy
  change pane A 1 (intensity z)≤gap z e (testRow D m) at hm
  rw [he] at hm
  have hw : sevenCost-3*(tightSeven n-sevenCost)≤gap z e (testRow D m) :=
    (central_fee ha).trans hm
  have hG := guard_positive n
  have hf : guardWidth n/2≤z-u := by linarith only [h₁,(abs_le.mp hdist).1]
  have hg' : guardWidth n/2≤v-z := by linarith only [h₂,(abs_le.mp hdist).2]
  have hx' : z∈Set.Icc u v := by constructor <;> linarith only [hf,hg',hG]
  have hq := gap_interval (raw_cost hp hu) (raw_cost hp hv) hx'
  have ht := mul_le_mul hf hg' (by positivity) (by linarith only [hf,hG])
  unfold tightSeven at hq hw
  linarith only [hq,hw,ht,sq_pos_of_pos hG]

end SevenBarrier

section SevenLaw

variable {M K L : Type} [Fintype M] [Fintype L] {D : SDevice M K L}
    {I : Panel M} {s e : Bool} {m k l a : ℕ} {C : ℝ}

theorem seven_necessary (hl : l≤7) (h : affordable true s a k l C)
    (hc : C≤tightSeven m) : copies s (m+2)≤a := by
  obtain ⟨M,K,L,_,_,_,D,ha,_,hl',hd⟩ := lift_cost h le_rfl le_rfl le_rfl hc
  obtain ⟨I,hi,hs,hp⟩ := raw_envelope hd
  have hh (e) (he : enabled s e) :=
    crossing_count hi (seven_blocked (hl'.trans hl) hi hp e)
      (last_cut hi (raw_chart hp (by linarith only [guarded_seven m])) he) he (hs rfl)
  have hu := hh true (Or.inr rfl)
  cases s
  · exact hu.trans ((Finset.card_le_univ _).trans ha)
  have hv := hh false (Or.inl rfl)
  have he := (rows_exclusive (raw_chart hp (by linarith only [guarded_seven m]))).trans ha
  simp only [copies,ite_true]
  omega

theorem seven_impossible (s : Bool) (a k l : ℕ) (hl : l≤7) :
    ¬affordable true s a k l sevenCost := by
  intro h
  have he := seven_necessary hl h (guarded_seven a).1.le
  unfold copies at he
  split at he <;> omega


theorem seven_writer (s : Bool) (N : ℕ) :
    affordable true s (copies s (64*(N+5)+1)) (copies s 128) 7
      (sevenCost+pix N) := by
  have hu := exact_to_stream seven_priced s (N+5)
  have hv : 24*pix (N+5)≤pix N := by
    rw [show pix (N+5)=pix N/32 by unfold pix;rw [pow_add];ring]
    linarith only [pix_pos N]
  have hs : 2*sliceSize s 3=copies s 128 := by cases s <;> rfl
  rw [hs] at hu
  exact lift_cost hu le_rfl le_rfl le_rfl (add_le_add_right hv _)

end SevenLaw

end Feedback

#print axioms Feedback.few_outcomes
#print axioms Feedback.four_exact
#print axioms Feedback.six_exact
#print axioms Feedback.center_inside
#print axioms Feedback.five_gate
#print axioms Feedback.five_costs
#print axioms Feedback.five_priced
#print axioms Feedback.five_exact
#print axioms Feedback.outer_registered
#print axioms Feedback.four_running
#print axioms Feedback.five_clear
#print axioms Feedback.five_running
#print axioms Feedback.cube_two
#print axioms Feedback.double_root
#print axioms Feedback.outer_band
#print axioms Feedback.inner_band
#print axioms Feedback.seven_pressure
#print axioms Feedback.seven_values
#print axioms Feedback.seven_range
#print axioms Feedback.seven_increases
#print axioms Feedback.neighbor_same
#print axioms Feedback.seven_outer_left
#print axioms Feedback.seven_outer_right
#print axioms Feedback.seven_center_price
#print axioms Feedback.side_credit
#print axioms Feedback.seven_first_price
#print axioms Feedback.seven_third_price
#print axioms Feedback.seven_priced
#print axioms Feedback.sides_reduced
#print axioms Feedback.core_reduced
#print axioms Feedback.corner_eq
#print axioms Feedback.core_eq
#print axioms Feedback.reduced_pays
#print axioms Feedback.seven_dual
#print axioms Feedback.seven_three
#print axioms Feedback.dual_pays
#print axioms Feedback.seven_exact
#print axioms Feedback.central_fee
#print axioms Feedback.seven_tolerance
#print axioms Feedback.guarded_seven
#print axioms Feedback.seven_points
#print axioms Feedback.seven_center_abs
#print axioms Feedback.seven_blocked
#print axioms Feedback.seven_necessary
#print axioms Feedback.seven_impossible
#print axioms Feedback.seven_writer
