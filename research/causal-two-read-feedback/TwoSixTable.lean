import TwoSixGeometry

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section LanePrice

def promised (z : Bool) (u : ℝ) (y : Bool) : Report := (8*sg z,u*sg y)

def alignment (x t : ℝ) := (16+scaleAt x*scaleAt t)/intensity t
def lanePrice (x t u : ℝ) := (16+scaleAt x^2+u^2)/2-u*alignment x t

def pairedPrice (x p q u : ℝ) := lanePrice x p middle+lanePrice x q u

theorem alignment_exact (x t : ℝ) (e z : Bool) :
    replyGain x e axis z (aimAt e z (ripple t))=alignment x t := by
  change 4*(4/intensity t)+sg e*sg z*1*scaleAt x*(sg e*sg z*scaleAt t/intensity t)=_
  unfold alignment
  have hp := intensity_pos t
  field_simp
  linarith only [congrArg (fun r : ℝ => scaleAt x*scaleAt t*r)
    (show (sg e*sg z)^2=1 by rw [mul_pow,sg_sq,sg_sq,one_mul])]

theorem paid_lane (x t u : ℝ) (e z : Bool) :
    chargeZ x e axis z (aimAt e z (ripple t)) (promised z u)=2*lanePrice x t u := by
  simp only [chargeZ,fair,squareFee,alignment_exact,promised,lanePrice,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  change _=2*((16+scaleAt x^2+u^2)/2-u*alignment x t)
  unfold axis
  dsimp only
  linarith only [sg_sq z]

theorem alignment_self (x : ℝ) : alignment x x=intensity x := by
  rw [alignment,←pow_two,←intensity_sq,div_eq_iff (intensity_pos _).ne',pow_two]

theorem lane_self (x u : ℝ) : lanePrice x x u=(intensity x-u)^2/2 := by
  rw [lanePrice,alignment_self,←intensity_sq]
  ring

theorem paired_self (x u : ℝ) : pairedPrice x x x u=
    ((intensity x-middle)^2+(intensity x-u)^2)/2 := by
  rw [pairedPrice,lane_self,lane_self,add_div]

theorem endpoint_low : pairedPrice 0 0 0 weak=sixCost := by
  rw [paired_self]
  change ((weak-middle)^2+(weak-weak)^2)/2=halfSpan^2/2
  rw [radial_values.1]
  ring

theorem endpoint_high : pairedPrice 1 1 1 strong=sixCost := by
  rw [paired_self]
  change ((strong-middle)^2+(strong-strong)^2)/2=halfSpan^2/2
  rw [radial_values.2]
  ring

theorem gate_low : pairedPrice crossing crossing crossing weak=sixCost := by
  rw [paired_self,crossing_value,radial_values.1,sixCost]
  ring

theorem gate_high : pairedPrice crossing crossing crossing strong=sixCost := by
  rw [paired_self,crossing_value,radial_values.2,sixCost]
  ring

theorem lane_blend (x y r p u : ℝ) :
    lanePrice (mix x y r) p u=mix (lanePrice x p u) (lanePrice y p u) r-2*variance x y r := by
  simp only [lanePrice,alignment,mix,variance,scale_line]
  ring

theorem price_interval {x y t p q u : ℝ} (hx : pairedPrice x p q u≤sixCost)
    (hy : pairedPrice y p q u≤sixCost) (ht : t∈Set.Icc x y) :
    pairedPrice t p q u≤sixCost := by
  obtain ⟨r,hr,rfl⟩ := blend_between ht
  have he := mix_le hr hx hy
  simp only [pairedPrice,lane_blend]
  simp only [pairedPrice,mix] at he ⊢
  linarith only [he,var_nonneg (x:=x) (y:=y) hr]

end LanePrice

section LaneCeiling

theorem quarter_intensity : intensity (1/4)≤47169906/10^7 := by
  have he := intensity_sq (1/4)
  rw [scale_line] at he
  nlinarith only [he,intensity_pos (1/4)]

theorem later_intensity : intensity (3/4)≤53150730/10^7 := by
  have he := intensity_sq (3/4)
  rw [scale_line] at he
  nlinarith only [he,intensity_pos (3/4)]

theorem lane_ceiling {a b u x t c : ℝ} (hl : 0≤a) (hu : a≤u) (hv : u≤b)
    (hc : 0≤c) (hd : c≤alignment x t) :
    lanePrice x t u≤(16+scaleAt x^2+b^2)/2-a*c := by
  unfold lanePrice
  have hh := pow_le_pow_left₀ (hl.trans hu) hv 2
  linarith only [hh,mul_le_mul hu hd hc (hl.trans hu)]

theorem low_ceiling {x p q c d : ℝ}
    (hc : 0≤c) (hd : 0≤d) (hp : c≤alignment x p) (hq : d≤alignment x q)
    (ht : 16+(2+2*x)^2+((506449511/10^8)^2+(447213596/10^8)^2)/2-
      (506449509/10^8*c+447213595/10^8*d)≤1754446/10^7) :
    pairedPrice x p q weak≤sixCost := by
  have ha := lane_ceiling (by norm_num) middle_sharp.1 middle_sharp.2 hc hp
  have hb := lane_ceiling (by norm_num) weak_sharp.1 weak_sharp.2 hd hq
  rw [scale_line] at ha hb
  unfold pairedPrice
  linarith only [ha,hb,ht,six_sharp]

theorem high_ceiling {x p q c d : ℝ}
    (hc : 0≤c) (hd : 0≤d) (hp : c≤alignment x p) (hq : d≤alignment x q)
    (ht : 16+(2+2*x)^2+((506449511/10^8)^2+(565685425/10^8)^2)/2-
      (506449509/10^8*c+565685424/10^8*d)≤1754446/10^7) :
    pairedPrice x p q strong≤sixCost := by
  have ha := lane_ceiling (by norm_num) middle_sharp.1 middle_sharp.2 hc hp
  have hb := lane_ceiling (by norm_num) strong_sharp.1 strong_sharp.2 hd hq
  rw [scale_line] at ha hb
  unfold pairedPrice
  linarith only [ha,hb,ht,six_sharp]

end LaneCeiling

section TableChecks

theorem check_weak : pairedPrice (1/8) (0) (0) weak≤sixCost := by
  have hp : 458393/10^5≤alignment (1/8) (0) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,scale_line]
    change _*weak≤_
    linarith only [weak_sharp]
  exact low_ceiling (by norm_num) (by norm_num) hp hp (by norm_num)

theorem check_quarter : pairedPrice (1/8) (1/4) (1/4) weak≤sixCost := by
  have hp : 458449/10^5≤alignment (1/8) (1/4) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,scale_line]
    linarith only [quarter_intensity]
  exact low_ceiling (by norm_num) (by norm_num) hp hp (by norm_num)

theorem check_early : pairedPrice (3/8) (1/4) (1/4) weak≤sixCost := by
  have hp : 484949/10^5≤alignment (3/8) (1/4) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,scale_line]
    linarith only [quarter_intensity]
  exact low_ceiling (by norm_num) (by norm_num) hp hp (by norm_num)

theorem check_entry : pairedPrice (3/8) (crossing) (crossing) weak≤sixCost := by
  have hp : 484595/10^5≤alignment (3/8) (crossing) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,crossing_value]
    linarith only [middle_sharp,gate_sharp]
  exact low_ceiling (by norm_num) (by norm_num) hp hp (by norm_num)

theorem check_exit : pairedPrice (11/16) (crossing) (crossing) strong≤sixCost := by
  have hp : 522929/10^5≤alignment (11/16) (crossing) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,crossing_value]
    linarith only [middle_sharp,gate_sharp]
  exact high_ceiling (by norm_num) (by norm_num) hp hp (by norm_num)

theorem check_later : pairedPrice (11/16) (crossing) (3/4) strong≤sixCost := by
  have hp : 522929/10^5≤alignment (11/16) (crossing) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,crossing_value]
    linarith only [middle_sharp,gate_sharp]
  have hq : 523275/10^5≤alignment (11/16) (3/4) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,scale_line]
    linarith only [later_intensity]
  exact high_ceiling (by norm_num) (by norm_num) hp hq (by norm_num)

theorem check_late : pairedPrice (13/16) (crossing) (3/4) strong≤sixCost := by
  have hp : 538263/10^5≤alignment (13/16) (crossing) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,crossing_value]
    linarith only [middle_sharp,gate_sharp]
  have hq : 539738/10^5≤alignment (13/16) (3/4) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,scale_line]
    linarith only [later_intensity]
  exact high_ceiling (by norm_num) (by norm_num) hp hq (by norm_num)

theorem check_strong : pairedPrice (13/16) (1) (1) strong≤sixCost := by
  have hp : 539168/10^5≤alignment (13/16) (1) := by
    rw [alignment,le_div_iff₀ (intensity_pos _),scale_line,scale_line]
    change _*strong≤_
    linarith only [strong_sharp]
  exact high_ceiling (by norm_num) (by norm_num) hp hp (by norm_num)

end TableChecks

section TenDevice

/-- Rows 2 and 3 use the same angular probe twice but store
different amplitudes in the positive first lane. -/
abbrev Ten := Fin 4 ⊕ Fin 6

def sendTen (i : Fin 6) (r : Bool) : Ten :=
  if r then .inr i else .inl (![0,1,2,2,2,3] i)

def arm (j : Ten) : Bool := j.elim (fun _ => false) (fun _ => true)

def angleAt (j : Ten) : ℝ :=
  j.elim ![0,1/4,crossing,1] ![0,1/4,crossing,crossing,3/4,1]

def tagAt (j : Ten) : Fin 3 :=
  j.elim (fun _ => 0) ![1,1,1,2,2,2]

def amount (j : Fin 3) : ℝ := ![middle,weak,strong] j

def tableAnswer (l : Fin 3 × Bool) : Report :=
  promised (decide (l.1≠0)) (amount l.1) l.2

def sixDesign {M : Type} (s : Bool) (row : M → Fin 6) :
    SDevice (Context s × M) (Context s × Ten) (Fin 3 × Bool) where
  first _ := axis
  write m z := (m.1,sendTen (row m.2) z)
  next j := aimAt j.1.val (arm j.2) (ripple (angleAt j.2))
  save j y := (tagAt j.2,y)
  answer := tableAnswer

def bookPrice (i : Fin 6) (x : ℝ) := pairedPrice x (angleAt (sendTen i false))
  (angleAt (sendTen i true)) (amount (tagAt (sendTen i true)))

theorem tag_rule (i : Fin 6) (z : Bool) :
    arm (sendTen i z)=z ∧ decide (tagAt (sendTen i z)≠0)=z := by
  fin_cases i <;> cases z <;> decide

theorem singleton_amount (i : Fin 6) : amount (tagAt (sendTen i false))=middle := rfl

theorem design_charge {s : Bool} (e : Context s) (i : Fin 6) (z : Bool) (x : ℝ) :
    chargeZ x e.val axis z (aimAt e.val (arm (sendTen i z))
      (ripple (angleAt (sendTen i z)))) (fun y => tableAnswer (tagAt (sendTen i z),y))=
      2*lanePrice x (angleAt (sendTen i z)) (amount (tagAt (sendTen i z))) := by
  simp only [tableAnswer,(tag_rule i z).1,(tag_rule i z).2]
  exact paid_lane _ _ _ _ _

theorem design_gap {M : Type} {s : Bool} (e : Context s) (f : M → Fin 6)
    (m : M) (x : ℝ) :
    gap x e.val (testRow (sixDesign s f) (e,m))=bookPrice (f m) x := by
  let T := testRow (sixDesign s f) (e,m)
  have hh (z) : chargeZ x e.val T.a z (T.b z) (T.output z)=
      2*lanePrice x (angleAt (sendTen (f m) z)) (amount (tagAt (sendTen (f m) z))) :=
    design_charge e (f m) z x
  change gap x e.val T=_
  rw [gap,fair,hh,hh,singleton_amount,bookPrice,pairedPrice]
  ring

theorem ten_count : Fintype.card Ten=10 := by simp [Ten]

theorem book_covered (i : Fin 6) (x : ℝ) (h : x∈Set.Icc
    (![0,1/8,3/8,crossing,11/16,13/16] i)
    (![1/8,3/8,crossing,11/16,13/16,1] i)) : bookPrice i x≤sixCost := by
  fin_cases i
  · exact price_interval endpoint_low.le check_weak h
  · exact price_interval check_quarter check_early h
  · exact price_interval check_entry gate_low.le h
  · exact price_interval gate_high.le check_exit h
  · exact price_interval check_later check_late h
  exact price_interval check_strong endpoint_high.le h

end TenDevice

section BookGate

def selectSix (t x : ℝ) : Fin 6 :=
  if x<1/8 then 0 else
  if x<3/8 then 1 else
  if x<t then 2 else
  if x<11/16 then 3 else
  if x<13/16 then 4 else 5

theorem gate_shift {x : ℝ} (hx : unitPt x) (hc : x≤crossing) :
    bookPrice 3 x≤sixCost+24*(crossing-x) := by
  change pairedPrice x crossing crossing strong≤_
  have he : pairedPrice x crossing crossing strong=
      sixCost+(scaleAt x^2-scaleAt crossing^2)+
        2*(middle+strong)*(scaleAt crossing/middle)*(crossing-x) := by
    rw [←gate_high]
    unfold pairedPrice lanePrice alignment
    rw [crossing_value,scale_line,scale_line]
    ring
  have hp := (intensity_pos crossing).trans_eq crossing_value
  have hh : scaleAt crossing/middle≤1 :=
    (div_le_one hp).mpr (by linarith only [gate_sharp,middle_range])
  have hf : 2*(middle+strong)*(scaleAt crossing/middle)≤24 := by
    refine (mul_le_of_le_one_right (by linarith only [middle_range,strong_range]) hh).trans ?_
    linarith only [middle_range,strong_range]
  have ht : scaleAt x≤scaleAt crossing := by rw [scale_line,scale_line];linarith only [hc]
  have hu := pow_le_pow_left₀ (by linarith only [scale_range hx]) ht 2
  rw [he]
  linarith only [hu,mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hc)]

theorem select_six {x t : ℝ} (hx : unitPt x) (ht : t≤crossing) :
    bookPrice (selectSix t x) x≤sixCost+24*(crossing-t) := by
  have hp : sixCost≤sixCost+24*(crossing-t) :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))
  unfold selectSix
  by_cases h : x<1/8
  · rw [ite_eq_left h]
    exact (book_covered 0 x ⟨hx.1,h.le⟩).trans hp
  rw [ite_eq_right h]
  by_cases h₁ : x<3/8
  · rw [ite_eq_left h₁]
    exact (book_covered 1 x ⟨le_of_not_gt h,h₁.le⟩).trans hp
  rw [ite_eq_right h₁]
  by_cases h₂ : x<t
  · rw [ite_eq_left h₂]
    exact (book_covered 2 x ⟨le_of_not_gt h₁,h₂.le.trans ht⟩).trans hp
  rw [ite_eq_right h₂]
  by_cases h₃ : x<11/16
  · rw [ite_eq_left h₃]
    rcases le_total x crossing with he|he
    · exact (gate_shift hx he).trans (by linarith only [h₂])
    exact (book_covered 3 x ⟨he,h₃.le⟩).trans hp
  rw [ite_eq_right h₃]
  by_cases h₄ : x<13/16
  · rw [ite_eq_left h₄]
    exact (book_covered 4 x ⟨le_of_not_gt h₃,h₄.le⟩).trans hp
  rw [ite_eq_right h₄]
  exact (book_covered 5 x ⟨le_of_not_gt h₄,hx.2⟩).trans hp

theorem select_terminal (x : ℝ) (hx : unitPt x) :
    bookPrice (selectSix crossing x) x≤sixCost := by
  simpa using select_six hx (le_refl crossing)

theorem end_six (s : Bool) :
    affordable false s (copies s 6) (copies s 10) 6 sixCost := by
  let f : Word → Fin 6 := fun w => selectSix crossing (coord w)
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,sixDesign s (id : Fin 6 → Fin 6),
    ?_,?_,?_,tagged s f,?_,fun h => (Bool.false_ne_true h).elim⟩
  · rw [copied_size,Fintype.card_fin]
  · rw [copied_size,ten_count]
  · decide
  intro w
  exact (design_gap ⟨_,word_valid s w⟩ id (f w) _).trans_le
    (select_terminal _ (coord_in w))

end BookGate

section DigitOrbit

def roundedGate (x : ℝ) (n : ℕ) : ℝ := ⌊(2:ℝ)^n*x⌋/(2:ℝ)^n
def cutOrbit (x : ℝ) (n : ℕ) :=
  ((Finset.range n).image (stripDigit (roundedGate x n))).erase 0

theorem rounded_distance (x : ℝ) (n : ℕ) :
    0≤x-roundedGate x n ∧ x-roundedGate x n≤pix n := by
  have hu : x-roundedGate x n=stripDigit x n*pix n := by
    rw [roundedGate,stripDigit,sub_mul,mul_right_comm,pix_mul,one_mul,pix,mul_one_div]
  rw [hu]
  exact ⟨mul_nonneg (digit_bounds _ _).1 (pix_pos _).le,
    mul_le_of_le_one_left (pix_pos _).le (digit_bounds _ _).2.le⟩

theorem rounded_done (x : ℝ) (n : ℕ) : stripDigit (roundedGate x n) n=0 := by
  rw [stripDigit,roundedGate,mul_div_cancel₀ _ (by positivity),Int.floor_intCast,sub_self]

theorem orbit_capacity (x : ℝ) (n : ℕ) : (cutOrbit x n).card≤n := by
  exact Finset.card_erase_le.trans (Finset.card_image_le.trans_eq
    (Finset.card_range _))

theorem orbit_inside (x : ℝ) (n : ℕ) : CutsIn (cutOrbit x n) := by
  intro c hc
  obtain ⟨hz,hh⟩ := Finset.mem_erase.mp hc
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
  exact ⟨lt_of_le_of_ne (digit_bounds _ _).1 (Ne.symm hz),(digit_bounds _ _).2⟩

theorem orbit_included (x : ℝ) {n j : ℕ} (hj : j≤n) :
    stripDigit (roundedGate x n) j∈(insert 0 (cutOrbit x n) : Finset ℝ) := by
  by_cases h : stripDigit (roundedGate x n) j=0
  · rw [h]
    exact Finset.mem_insert_self _ _
  have hh : j<n := lt_of_le_of_ne hj (by rintro rfl;exact h (rounded_done x j))
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨h,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hh)⟩)

theorem rounded_included {x : ℝ} (hx : 0≤x) (hu : x<1) (n : ℕ) :
    roundedGate x n∈(insert 0 (cutOrbit x n) : Finset ℝ) := by
  have hv : 0≤roundedGate x n := by
    apply div_nonneg _ (by positivity)
    have hh : 0≤⌊(2:ℝ)^n*x⌋ := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast hh
  have he : roundedGate x n<1 := by linarith only [rounded_distance x n,hu]
  have hh := orbit_included x (Nat.zero_le n)
  rwa [digit_zero hv he] at hh

theorem orbit_forward (x : ℝ) (n : ℕ) : Forward (cutOrbit x n) := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hc).2
  rw [strip_twice]
  exact Finset.mem_insert.mp (orbit_included x (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

end DigitOrbit

section TableCuts

def tableCuts : Finset ℝ := {1/8,1/4,3/8,1/2,5/8,11/16,3/4,13/16}

def runningCuts (n : ℕ) := tableCuts∪cutOrbit crossing n

theorem table_inside : CutsIn tableCuts := by
  intro c hc
  simp only [tableCuts,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem table_forward : Forward tableCuts := by
  intro c hc
  simp only [tableCuts,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [twice,tableCuts]

theorem table_size : tableCuts.card≤8 := by
  unfold tableCuts
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  refine Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ ?_)
  simp

theorem running_in (n : ℕ) : CutsIn (runningCuts n) :=
  cuts_in_union table_inside (orbit_inside _ _)

theorem running_forward (n : ℕ) : Forward (runningCuts n) :=
  forward_union table_forward (orbit_forward _ _)

theorem running_size (n : ℕ) : Fintype.card (Cell (runningCuts n))≤n+9 := by
  rw [cell_count (running_in _)]
  have hh := Finset.card_union_le tableCuts (cutOrbit crossing n)
  unfold runningCuts
  have he := table_size
  have hu := orbit_capacity crossing n
  omega

theorem threshold_exact {x t : ℝ} {E : Finset ℝ} (hx : 0≤x)
    (ht : t∈(insert 0 E : Finset ℝ)) :
    (leftCell E hx).val<t ↔ x<t := by
  constructor
  · intro hh
    exact lt_of_not_ge (fun h => not_le.mpr hh (cell_greatest hx ht h))
  exact fun h => (cell_lower _ _).trans_lt h

theorem selected_exact (n : ℕ) {x : ℝ} (hx : 0≤x) :
    selectSix (roundedGate crossing n) (leftCell (runningCuts n) hx).val=
      selectSix (roundedGate crossing n) x := by
  have hh {t : ℝ} (ht : t∈tableCuts) :=
    threshold_exact (E:=runningCuts n) hx
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))
  have hu : roundedGate crossing n∈(insert 0 (runningCuts n) : Finset ℝ) := by
    have he := rounded_included crossing_unit.1 (by linarith only [crossing_range]) n
    rcases Finset.mem_insert.mp he with h|h
    · rw [h]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  simp only [selectSix,hh (t:=1/8) (by simp [tableCuts]),
    hh (t:=3/8) (by simp [tableCuts]),threshold_exact hx hu,
    hh (t:=11/16) (by simp [tableCuts]),hh (t:=13/16) (by simp [tableCuts])]

end TableCuts

section SixSharp

def runningRow (n : ℕ) (j : Cell (runningCuts n)) := selectSix (roundedGate crossing n) j.val
def sixRoof (n : ℕ) := sixCost+24*pix n

theorem six_running (s : Bool) (n : ℕ) :
    affordable true s (copies s (n+9)) (copies s 10) 6 (sixRoof n) := by
  let f := rankRun (running_in n)
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,sixDesign s (runningRow n),
    ?_,?_,?_,tagged s f.run,?_,fun _ => ⟨_,context_updates _ _⟩⟩
  · rw [copied_size]
    have hh := running_size n
    unfold copies
    split <;> omega
  · rw [copied_size,ten_count]
  · decide
  intro w
  refine (design_gap ⟨_,word_valid s w⟩ (runningRow n) (f.run w) _).trans_le ?_
  rw [runningRow,show f.run w=leftCell (runningCuts n) (coord_in w).1 from
    rank_exact (running_in n) (running_forward n) w,selected_exact]
  have hh := rounded_distance crossing n
  have ht : roundedGate crossing n≤crossing := by linarith only [hh]
  exact (select_six (coord_in w) ht).trans (by unfold sixRoof;linarith only [hh])

theorem six_terminal_iff {m k l : ℕ} {s : Bool} {C : ℝ} (hl : l≤6) (hc : C≤fineCost) :
    affordable false s m k l C ↔
      copies s 6≤m ∧ copies s 10≤k ∧ l=6 ∧ sixCost≤C := by
  constructor
  · intro h
    obtain ⟨hm,hk,he⟩ := six_budget hl hc h
    exact ⟨hm,hk,he,six_floor hl h⟩
  rintro ⟨hm,hk,rfl,hC⟩
  exact lift_cost (end_six s) hm hk le_rfl hC

theorem six_converges {δ : ℝ} (hd : 0<δ) (s : Bool) :
    ∃ m,affordable true s m (copies s 10) 6 (sixCost+δ) := by
  obtain ⟨n,hn⟩ := pick_depth (show 0<δ/24 by positivity)
  exact ⟨_,lift_cost (six_running s n) le_rfl le_rfl le_rfl
    (by unfold sixRoof;linarith only [hn])⟩

theorem six_upper_bits (n : ℕ) (s : Bool) :
    affordable true s (copies s (n+14)) (copies s 10) 6 (sixCost+pix n) := by
  have he : pix (n+5)=pix n/32 := by unfold pix;rw [pow_add];ring
  exact lift_cost (six_running s (n+5)) le_rfl le_rfl le_rfl
    (by unfold sixRoof;linarith only [he,pix_pos n])

theorem six_lower_bits {m k l a : ℕ} {s : Bool} (hl : l≤6)
    (h : affordable true s a k l (sixCost+pix (16*m+48))) :
    copies s (m+2)≤a :=
  six_necessary hl h (six_tolerance m).symm.le

end SixSharp

end Feedback

#print axioms Feedback.alignment_exact
#print axioms Feedback.paid_lane
#print axioms Feedback.alignment_self
#print axioms Feedback.lane_self
#print axioms Feedback.paired_self
#print axioms Feedback.endpoint_low
#print axioms Feedback.endpoint_high
#print axioms Feedback.gate_low
#print axioms Feedback.gate_high
#print axioms Feedback.lane_blend
#print axioms Feedback.price_interval
#print axioms Feedback.quarter_intensity
#print axioms Feedback.later_intensity
#print axioms Feedback.lane_ceiling
#print axioms Feedback.low_ceiling
#print axioms Feedback.high_ceiling
#print axioms Feedback.check_weak
#print axioms Feedback.check_quarter
#print axioms Feedback.check_early
#print axioms Feedback.check_entry
#print axioms Feedback.check_exit
#print axioms Feedback.check_later
#print axioms Feedback.check_late
#print axioms Feedback.check_strong
#print axioms Feedback.tag_rule
#print axioms Feedback.singleton_amount
#print axioms Feedback.design_charge
#print axioms Feedback.design_gap
#print axioms Feedback.ten_count
#print axioms Feedback.book_covered
#print axioms Feedback.gate_shift
#print axioms Feedback.select_six
#print axioms Feedback.select_terminal
#print axioms Feedback.end_six
#print axioms Feedback.rounded_distance
#print axioms Feedback.rounded_done
#print axioms Feedback.orbit_capacity
#print axioms Feedback.orbit_inside
#print axioms Feedback.orbit_included
#print axioms Feedback.rounded_included
#print axioms Feedback.orbit_forward
#print axioms Feedback.table_inside
#print axioms Feedback.table_forward
#print axioms Feedback.table_size
#print axioms Feedback.running_in
#print axioms Feedback.running_forward
#print axioms Feedback.running_size
#print axioms Feedback.threshold_exact
#print axioms Feedback.selected_exact
#print axioms Feedback.six_running
#print axioms Feedback.six_terminal_iff
#print axioms Feedback.six_converges
#print axioms Feedback.six_upper_bits
#print axioms Feedback.six_lower_bits
