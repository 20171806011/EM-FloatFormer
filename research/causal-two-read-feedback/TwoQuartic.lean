import TwoRawIntervals

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section IntegerQuartic

theorem even_of_square {z t : ℤ} (h : z^2=2*t) : ∃ a : ℤ,z=2*a := by
  let q := z/2
  have hh : z=2*q ∨ z=2*q+1 := by unfold q;omega
  rcases hh with he|he
  · exact ⟨q,he⟩
  rw [he] at h
  have ht : 2*(2*q*q+2*q)+1=2*t := by linarith only [h]
  omega

theorem ten_nonsquare (n : ℕ) (hn : 0<n) (z : ℤ) : z^2≠10*(n:ℤ)^2 := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    intro h
    obtain ⟨a,ha⟩ := even_of_square (show z^2=2*(5*(n:ℤ)^2) by linarith only [h])
    rw [ha] at h
    have hh : (n:ℤ)^2=2*(a^2-2*(n:ℤ)^2) := by linarith only [h]
    obtain ⟨b,hb⟩ := even_of_square hh
    have he : (n:ℤ)=2*((n/2:ℕ):ℤ) := by omega
    rw [he] at h
    exact ih (n/2) (by omega) (by omega) a (by linarith only [h])

def integerQuartic (n : ℕ) (j : ℤ) :=
  (((2*(n:ℤ)+2*j)^2+3*(n:ℤ)^2)^2-160*(n:ℤ)^4)

theorem integer_quartic {n : ℕ} (hn : 0<n) (j : ℤ) : integerQuartic n j≠0 := by
  intro h
  apply ten_nonsquare (4*n^2) (by positivity) ((2*(n:ℤ)+2*j)^2+3*(n:ℤ)^2)
  push_cast
  unfold integerQuartic at h
  linarith only [h]

theorem quartic_ratio {n : ℕ} (hn : 0<n) (j : ℤ) :
    quartic ((j:ℝ)/n)*(n:ℝ)^4=(integerQuartic n j:ℝ) := by
  rw [quartic,scale_line,integerQuartic]
  push_cast
  field_simp

theorem quartic_nonzero {n : ℕ} (hn : 0<n) (j : ℤ) :
    1≤ |quartic ((j:ℝ)/n)| *(n:ℝ)^4 := by
  have he : (1:ℝ)≤ |(integerQuartic n j:ℝ)| := by
    exact_mod_cast Int.one_le_abs (integer_quartic hn j)
  rwa [←quartic_ratio hn,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)^4)] at he

end IntegerQuartic

section QuarticSep

theorem quartic_motion {x : ℝ} (hx : unitPt x) : |quartic x|≤608*|crossing-x| := by
  have hi := scale_range hx
  have hj := scale_range crossing_unit
  have he : quartic x=
      (x-crossing)*(2*(scaleAt x+scaleAt crossing)*
        (scaleAt x^2+scaleAt crossing^2+6)) := by
    calc
      _ = quartic x-quartic crossing := by rw [crossing_zero,sub_zero]
      _ = _ := by simp only [quartic,scale_line];ring
  rw [he,abs_mul,abs_sub_comm crossing x,mul_comm (608:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ha : 0≤2*(scaleAt x+scaleAt crossing) := by linarith only [hi,hj]
  have hb : 2*(scaleAt x+scaleAt crossing)≤16 := by linarith only [hi,hj]
  have hd : scaleAt x^2+scaleAt crossing^2+6≤38 := by nlinarith only [hi,hj]
  rw [abs_of_nonneg (mul_nonneg ha (by positivity))]
  exact (mul_le_mul hb hd (by positivity) (by norm_num)).trans_eq (by norm_num)

theorem quartic_separation {n : ℕ} (hn : 0<n) (j : ℤ) :
    1≤608*|(n:ℝ)*crossing-j| *(n:ℝ)^3 := by
  have hp : (1:ℝ)≤n := by exact_mod_cast hn
  have hy : 0<(n:ℝ) := by positivity
  by_cases h : |(n:ℝ)*crossing-j|<1/4
  · have hx : unitPt ((j:ℝ)/n) := by
      unfold unitPt
      rw [le_div_iff₀ hy,div_le_iff₀ hy]
      have hl := mul_le_mul_of_nonneg_left crossing_range.1.le hy.le
      have hu := mul_le_mul_of_nonneg_left crossing_range.2.le hy.le
      constructor <;> linarith only [hl,hu,hp,abs_lt.mp h]
    have he := mul_le_mul_of_nonneg_right (quartic_motion hx) (pow_nonneg hy.le 4)
    have ht : |(n:ℝ)*crossing-j|=(n:ℝ)*|crossing-(j:ℝ)/n| := by
      calc
        _ = |(n:ℝ)*(crossing-(j:ℝ)/n)| := by rw [mul_sub,mul_div_cancel₀ _ hy.ne']
        _ = _ := by rw [abs_mul,abs_of_pos hy]
    rw [ht]
    linarith only [he,quartic_nonzero hn j]
  have hj := pow_le_pow_left₀ zero_le_one hp 3
  linarith only [mul_le_mul (le_of_not_gt h) hj (by norm_num) (abs_nonneg _)]

def clearance (m : ℕ) := pix (3*m+10)

theorem clearance_pos (m : ℕ) : 0<clearance m := pix_pos _

theorem digit_clear {n m : ℕ} (hn : 0<n) (hm : n≤2^m) (j : ℤ) :
    clearance m≤ |(n:ℝ)*crossing-j| := by
  have he : (n:ℝ)≤(2:ℝ)^m := by exact_mod_cast hm
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
    (show 0≤608*|(n:ℝ)*crossing-j| by positivity)
  rw [clearance,pix,div_le_iff₀ (by positivity),pow_add,Nat.mul_comm 3 m,pow_mul]
  linarith only [quartic_separation hn j,ht,
    mul_nonneg (abs_nonneg ((n:ℝ)*crossing-j)) (pow_nonneg (by positivity : 0≤(2:ℝ)^m) 3)]

end QuarticSep

section CenterOrbit

variable {i j m : ℕ}

theorem gap_from_edge (hi : i≤m) :
    clearance m≤stripDigit crossing i ∧ stripDigit crossing i≤1-clearance m := by
  let f := ⌊(2:ℝ)^i*crossing⌋
  have ha := digit_clear (show 0<2^i by positivity)
    (pow_le_pow_right₀ (by norm_num) hi) f
  have hb := digit_clear (show 0<2^i by positivity)
    (pow_le_pow_right₀ (by norm_num) hi) (f+1)
  have hl := digit_bounds crossing i
  push_cast at ha hb
  change clearance m≤ |stripDigit crossing i| at ha
  rw [abs_of_nonneg hl.1] at ha
  rw [←sub_sub] at hb
  change clearance m≤ |stripDigit crossing i-1| at hb
  rw [abs_of_neg (sub_neg.mpr hl.2)] at hb
  exact ⟨ha,by linarith only [hb]⟩

theorem gap_between (h : j< i) (hi : i≤m) :
    clearance m≤ |stripDigit crossing i-stripDigit crossing j| := by
  have hf : 2^j<(2:ℕ)^i := pow_lt_pow_right₀ (by norm_num) h
  have he : 2^i-2^j≤(2:ℕ)^m :=
    (Nat.sub_le _ _).trans (pow_le_pow_right₀ (by norm_num) hi)
  have hh := digit_clear (Nat.sub_pos_of_lt hf) he
    (⌊(2:ℝ)^i*crossing⌋-⌊(2:ℝ)^j*crossing⌋)
  rw [Nat.cast_sub hf.le,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub] at hh
  have hz : stripDigit crossing i-stripDigit crossing j=
      ((2:ℝ)^i-2^j)*crossing-(↑⌊(2:ℝ)^i*crossing⌋-↑⌊(2:ℝ)^j*crossing⌋) := by
    unfold stripDigit
    ring
  rwa [hz]

theorem separated_orbit (hi : i≤m) (hj : j≤m) (hn : i≠j) :
    clearance m≤ |stripDigit crossing i-stripDigit crossing j| := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_sub_comm]
    exact gap_between h hj
  exact gap_between h hi

def guardWidth (m : ℕ) := pix (4*m+12)

theorem guard_positive (m : ℕ) : 0<guardWidth m := pix_pos _

theorem guard_small (m : ℕ) : guardWidth m≤1/4 :=
  (pix_le (show 2≤4*m+12 by omega)).trans (by norm_num [pix])

theorem orbit_width (hi : i≤m) : (2:ℝ)^i*guardWidth m≤clearance m/4 := by
  have hh : (2:ℝ)^m*guardWidth m=clearance m/4 := by
    rw [guardWidth,show 4*m+12=m+(3*m+10+2) by omega,pix_shift,clearance,pix,pix,
      pow_add]
    ring
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
    (guard_positive m).le).trans_eq hh

end CenterOrbit

section SixLower

variable {M K L : Type} [Fintype M] [Fintype L] {D : SDevice M K L}
    {I : Panel M} {s e : Bool} {m k l a : ℕ} {C : ℝ}

def tightSix (m : ℕ) := sixSlack (guardWidth m)

theorem guarded_six (m : ℕ) : sixCost<tightSix m ∧ tightSix m<1/2 :=
  ⟨lt_add_of_pos_right _ (pow_pos (guard_positive _) _),
    six_near (guard_positive _).le (guard_small _)⟩

theorem crossing_payment (h : spans I s)
    (hb : blocked I e crossing (guardWidth m)) (he : enabled s e) (hs : stable I s)
    (i : Fin (m+1)) :
    ∃ y∈ends I e, y≠1 ∧ |y-stripDigit crossing i.val|≤clearance m/4 := by
  have hi : i.val≤m := Nat.le_of_lt_succ i.isLt
  have hh := blocked_self hs he hb crossing_unit.1 (by linarith only [crossing_range]) i.val
  have hz := digit_bounds crossing i.val
  have hf := gap_from_edge hi
  have hu := orbit_width hi
  have hp' := clearance_pos m
  have hx : 0<(2:ℝ)^i.val*guardWidth m := mul_pos (by positivity) (guard_positive _)
  obtain ⟨y,hy,ht⟩ := pays_cut h he hh (by linarith only [hf,hu,hp'])
    (by linarith only [hz,hx])
  refine ⟨y,hy,?_,ht.trans hu⟩
  intro he'
  subst y
  linarith only [hf,hu,abs_le.mp ht,hp']

theorem crossing_count (h : spans I s)
    (hb : blocked I e crossing (guardWidth m)) (hw : 1∈ends I e) (he : enabled s e) (hs : stable I s) :
    m+2≤(rows I e).card := by
  choose y hy hu ht using crossing_payment h hb he hs
  let g : Fin (m+1) → ↥((ends I e).erase 1) := fun i =>
    ⟨y i,Finset.mem_erase.mpr ⟨hu i,hy i⟩⟩
  have hi : Function.Injective g := by
    intro i j hij
    have he' : y i=y j := congrArg Subtype.val hij
    have hh := ht i
    rw [he'] at hh
    apply Fin.ext
    by_contra hn
    have hg := separated_orbit (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hn
    have hh' := abs_sub_le (stripDigit crossing i.val) (y j) (stripDigit crossing j.val)
    rw [abs_sub_comm _ (y j)] at hh'
    linarith only [clearance_pos m,hh,ht j,hg,hh']
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Finset.card_erase_of_mem hw,Fintype.card_fin] at hh
  have hc := ends_cap I e
  omega

theorem six_count (hl : Fintype.card L≤6) (h : spans I s)
    (hp : rawPriced I D (tightSix m)) (he : enabled s e) (hs : stable I s) :
    m+2≤(rows I e).card := by
  exact crossing_count h (cross_blocked hl h hp he (guard_positive m).le (guard_small m))
    (last_cut h (raw_chart hp (by linarith only [guarded_six m])) he) he hs

theorem six_necessary (hl : l≤6) (h : affordable true s a k l C)
    (hc : C≤tightSix m) : copies s (m+2)≤a := by
  obtain ⟨M,K,L,_,_,_,D,ha,_,hl',hd⟩ := lift_cost h le_rfl le_rfl le_rfl hc
  obtain ⟨I,hi,hs,hp⟩ := raw_envelope hd
  have hu := six_count (hl'.trans hl) hi hp (e:=true) (Or.inr rfl) (hs rfl)
  cases s
  · exact hu.trans ((Finset.card_le_univ _).trans ha)
  have hv := six_count (hl'.trans hl) hi hp (e:=false) (Or.inl rfl) (hs rfl)
  have he := (rows_exclusive (raw_chart hp (by linarith only [guarded_six m]))).trans ha
  simp only [copies,ite_true]
  omega

theorem six_impossible (s : Bool) (a k l : ℕ) (hl : l≤6) :
    ¬affordable true s a k l sixCost := by
  intro h
  have he := six_necessary hl h (guarded_six a).1.le
  unfold copies at he
  split at he <;> omega

theorem six_tolerance (m : ℕ) : tightSix m=sixCost+pix (16*m+48) := by
  rw [tightSix,sixSlack,guardWidth,pix,pix,one_div_pow,←pow_mul]
  rw [show (4*m+12)*4=16*m+48 by omega]

end SixLower

section AngleDebt

def tilt (b : Direction) := |b.y|
def radialDot (x : ℝ) (b : Direction) := 4*|b.x|+scaleAt x*tilt b
def deficit (x : ℝ) (b : Direction) := intensity x-radialDot x b

theorem tilt_unit (b : Direction) : |b.x|^2+tilt b^2=1 := by
  rw [tilt,sq_abs,sq_abs,b.norm]

theorem angle_debt (x : ℝ) (b : Direction) :
    (intensity x*|b.x|-4)^2+(intensity x*tilt b-scaleAt x)^2=
      2*intensity x*deficit x b := by
  unfold deficit radialDot
  have hh := congrArg (fun z : ℝ => intensity x^2*z) (tilt_unit b)
  linarith only [hh,intensity_sq x]

theorem deficit_nonneg (x : ℝ) (b : Direction) : 0≤deficit x b := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ)<2) (intensity_pos x))
  rw [←angle_debt]
  positivity

theorem angle_cost {x : ℝ} (hx : unitPt x) (e : Bool)
    (a : Direction) (z : Bool) (b : Direction) (f : Bool → Report) :
    (|amplitude f|-intensity x)^2+(((f true).2+(f false).2)/2)^2+
      2*|amplitude f| *deficit x b≤chargeZ x e a z b f := by
  rw [receipt_cost]
  have he := (sq_nonneg _).trans
    (term_base (level f) (show (0:ℝ)≤8 by norm_num) (level_bound a z))
  have ht := term_base (biasY b f) (by linarith only [scale_range hx] : 0≤scaleAt x)
    (side_bound a e z)
  have hm : |biasX b f|=|amplitude f| *|b.x| := abs_mul _ _
  have hn : |biasY b f|=|amplitude f| *tilt b := abs_mul _ _
  have hh : (|biasX b f|-4)^2≤(biasX b f-4)^2 := by
    rw [sub_sq,sub_sq,sq_abs]
    linarith only [le_abs_self (biasX b f)]
  have hu := vector_norm b f
  rw [←sq_abs (biasX b f),←sq_abs (biasY b f),hm,hn] at hu
  rw [hm] at hh
  rw [hn] at ht
  unfold deficit radialDot surplus
  rw [sub_sq |amplitude f|,sq_abs]
  linarith only [hu,he,ht,hh,intensity_sq x,sq_nonneg (((f true).1-(f false).1)/2)]

variable {M K L : Type} {D : SDevice M K L} {m : M}

theorem chosen_loud (hm : properly D m) (r y : Bool) :
    let f := reported D (alignedSlot D m r)
    loud D (readCode D m (r,y))=sg y*(((f true).2+(f false).2)/2)+|amplitude f| := by
  let f := reported D (alignedSlot D m r)
  have he : positiveTag (f (chooseY f y)).2=y := congrArg Prod.snd (hm (r,y))
  change |(f (chooseY f y)).2|=sg y*(((f true).2+(f false).2)/2)+|amplitude f|
  rw [←orient_left,he,chosen_value,mul_add,←mul_assoc,←pow_two,sg_sq,one_mul]

end AngleDebt

section RowAngle

variable {M K L : Type} {D : SDevice M K L} {m : M} {x c : ℝ}

def laneBeam (D : SDevice M K L) (m : M) (r : Bool) := D.next (alignedSlot D m r)
def angleFee (D : SDevice M K L) (m : M) (x : ℝ) :=
  deficit x (laneBeam D m false)+deficit x (laneBeam D m true)

theorem fee_one (D : SDevice M K L) (m : M) (x : ℝ) (r : Bool) :
    deficit x (laneBeam D m r)≤angleFee D m x := by
  cases r
  · exact le_add_of_nonneg_right (deficit_nonneg _ _)
  exact le_add_of_nonneg_left (deficit_nonneg _ _)

theorem angle_fee_nonneg (D : SDevice M K L) (m : M) (x : ℝ) : 0≤angleFee D m x :=
  add_nonneg (deficit_nonneg _ _) (deficit_nonneg _ _)

def loudFloor (D : SDevice M K L) (m : M) (c : ℝ) :=
  ∀ p,c≤loud D (readCode D m p)

theorem amplitude_floor (hm : properly D m) (hc : loudFloor D m c) (r : Bool) :
    c≤ |amplitude (reported D (alignedSlot D m r))| := by
  have h₀ := hc (r,false)
  have h₁ := hc (r,true)
  simp only [chosen_loud hm,show sg false= -1 by rfl,show sg true=1 by rfl] at h₀ h₁
  linarith only [h₀,h₁]

theorem branch_bill (hm : properly D m) (hc : loudFloor D m c) (hx : unitPt x)
    (e r : Bool) :
    (∑ y : Bool,(loud D (readCode D m (r,y))-intensity x)^2)+
      4*c*deficit x (laneBeam D m r)≤2*branchRate D m x e r := by
  have hh := angle_cost hx e (D.first m) (side (D.first m) r)
    (laneBeam D m r) (reported D (alignedSlot D m r))
  have he := mul_le_mul_of_nonneg_right (amplitude_floor hm hc r)
    (deficit_nonneg x (laneBeam D m r))
  simp only [Fintype.sum_bool,chosen_loud hm,show sg false= -1 by rfl,show sg true=1 by rfl]
  unfold laneBeam at hh he ⊢
  unfold branchRate
  dsimp only
  linarith only [he,hh]

theorem collective_bill (hm : properly D m) (hc : loudFloor D m c) (hx : unitPt x) (e : Bool) :
    billAt D m (intensity x)/4+c*angleFee D m x≤gap x e (testRow D m) := by
  rw [billAt,Fintype.sum_prod_type,Fintype.sum_bool,both_rates,fair,angleFee]
  linarith only [branch_bill hm hc hx e false,branch_bill hm hc hx e true]

def balance (D : SDevice M K L) (m : M) :=
  (∑ p,(middle-loud D (readCode D m p)))/2

theorem charge_moved (D : SDevice M K L) (m : M) (u : ℝ) :
    billAt D m u/4=billAt D m middle/4+(u-middle)^2+balance D m*(u-middle) := by
  simp only [billAt,balance,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem balance_same {n : M} (h : ∀ r,alignedSlot D m r=alignedSlot D n r) :
    balance D m=balance D n := by
  simp only [balance,readCode,h]

end RowAngle

section RadBounds

def nearLeft := (13:ℝ)/50
def nearRight := (153:ℝ)/200
def tickGuard := (1:ℝ)/10^10
def deltaGuard := (1:ℝ)/10^8
def fineCost := sixSlack tickGuard

theorem tick_range : 0<tickGuard ∧ tickGuard<1/4 := by norm_num [tickGuard]

theorem fine_range : sixCost<fineCost ∧ fineCost<1/2 :=
  ⟨lt_add_of_pos_right _ (pow_pos tick_range.1 4),six_near tick_range.1.le tick_range.2.le⟩

theorem near_left : unitPt nearLeft ∧ scaleAt nearLeft=252/100 := by
  norm_num [unitPt,nearLeft,scale_line]

theorem near_right : unitPt nearRight ∧ scaleAt nearRight=353/100 := by
  norm_num [unitPt,nearRight,scale_line]

theorem weak_sharp : 447213595/10^8≤weak ∧ weak≤447213596/10^8 := by
  constructor <;> nlinarith only [weak_range,weak_sq]

theorem strong_sharp : 565685424/10^8≤strong ∧ strong≤565685425/10^8 := by
  constructor <;> nlinarith only [strong_range,strong_sq]

theorem middle_sharp : 506449509/10^8≤middle ∧ middle≤506449511/10^8 := by
  unfold middle
  constructor <;> linarith only [weak_sharp,strong_sharp]

theorem span_sharp : 59235913/10^8≤halfSpan ∧ halfSpan≤59235916/10^8 := by
  unfold halfSpan
  constructor <;> linarith only [weak_sharp,strong_sharp]

theorem six_sharp : 1754446/10^7≤sixCost ∧ sixCost≤1754448/10^7 := by
  unfold sixCost
  constructor <;> nlinarith only [span_sharp]

theorem gate_sharp :
    31063017/10^7≤scaleAt crossing ∧ scaleAt crossing≤31063019/10^7 := by
  have hh := intensity_sq crossing
  rw [crossing_value] at hh
  constructor <;> nlinarith only [scale_range crossing_unit,middle_sharp,hh]

theorem left_sharp :
    472762096/10^8≤ intensity nearLeft ∧ intensity nearLeft≤472762097/10^8 := by
  have hh := intensity_sq nearLeft
  rw [near_left.2] at hh
  constructor <;> nlinarith only [intensity_pos nearLeft,hh]

theorem right_sharp :
    533487581/10^8≤ intensity nearRight ∧ intensity nearRight≤533487582/10^8 := by
  have hh := intensity_sq nearRight
  rw [near_right.2] at hh
  constructor <;> nlinarith only [intensity_pos nearRight,hh]

end RadBounds

section KeyEstimate

variable {M K L : Type} [Fintype L] {D : SDevice M K L} {u v m : M}

def keyAllowance (D : SDevice M K L) (u v : M) (p : Key) :=
  3*tickGuard^2+(if p∈changed D u v then halfSpan else 0)

theorem two_changes (hl : Fintype.card L≤6) (h : atCorners D u v fineCost) :
    (changed D u v).card=2 := six_changes hl h tick_range.1.le tick_range.2.le

theorem key_tight (hl : Fintype.card L≤6) (h : atCorners D u v fineCost) (p : Key) :
    endpointTax D u v p≤8*tickGuard^4 := by
  have he := corner_each h p
  rw [two_changes hl h,fineCost,sixSlack,sixCost] at he
  push_cast at he
  linarith only [he]

theorem tight_radius {x t : ℝ} (h : (x-t)^2≤8*tickGuard^4) :
    |x-t|≤3*tickGuard^2 := by
  rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  linarith only [h,pow_nonneg (sq_nonneg tickGuard) 2]

theorem key_enclosure (hl : Fintype.card L≤6) (h : atCorners D u v fineCost)
    (hm : properly D m) (p : Key) :
    |middle-loud D (readCode D m p)|≤keyAllowance D u v p := by
  have ht := key_tight hl h p
  have hc := two_changes hl h
  have he := palette_exhausted h.1 h.2.1 (by omega) hm p
  rw [abs_sub_comm]
  by_cases hp : p∈changed D u v
  · rw [changed_tax hp] at ht
    rw [keyAllowance,ite_eq_left hp]
    rcases he with ha|hb
    · rw [ha]
      have hh := tight_radius ((le_add_of_nonneg_right (sq_nonneg _)).trans ht)
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp hh,radial_values,span_range]
    rw [hb]
    have hh := tight_radius ((le_add_of_nonneg_left (sq_nonneg _)).trans ht)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,radial_values,span_range]
  rw [same_tax hp] at ht
  have hh : readCode D u p=readCode D v p :=
    not_not.mp (fun h => hp (changed_iff.mpr h))
  rw [←hh,or_self] at he
  rw [he,keyAllowance,ite_eq_right hp,add_zero]
  apply tight_radius
  linarith only [ht,sq_nonneg (loud D (readCode D u p)-middle)]

theorem big_loud (hl : Fintype.card L≤6) (h : atCorners D u v fineCost)
    (hm : properly D m) : loudFloor D m (22/5) := by
  intro p
  have hh := abs_le.mp (key_enclosure hl h hm p)
  unfold keyAllowance tickGuard at hh
  split at hh <;> linarith only [hh,span_sharp,middle_sharp]

theorem balance_bound (hl : Fintype.card L≤6) (h : atCorners D u v fineCost)
    (hm : properly D m) : |balance D m|≤3/5 := by
  have hh := (Finset.abs_sum_le_sum_abs (fun p : Key => middle-loud D (readCode D m p))
    Finset.univ).trans (Finset.sum_le_sum (fun p _ => key_enclosure hl h hm p))
  unfold keyAllowance at hh
  rw [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,key_card,two_changes hl h,nsmul_eq_mul,nsmul_eq_mul] at hh
  push_cast at hh
  unfold tickGuard at hh
  rw [balance,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh,span_sharp]

end KeyEstimate

end Feedback

#print axioms Feedback.even_of_square
#print axioms Feedback.ten_nonsquare
#print axioms Feedback.integer_quartic
#print axioms Feedback.quartic_ratio
#print axioms Feedback.quartic_nonzero
#print axioms Feedback.quartic_motion
#print axioms Feedback.quartic_separation
#print axioms Feedback.clearance_pos
#print axioms Feedback.digit_clear
#print axioms Feedback.gap_from_edge
#print axioms Feedback.gap_between
#print axioms Feedback.separated_orbit
#print axioms Feedback.guard_positive
#print axioms Feedback.guard_small
#print axioms Feedback.orbit_width
#print axioms Feedback.guarded_six
#print axioms Feedback.crossing_payment
#print axioms Feedback.crossing_count
#print axioms Feedback.six_count
#print axioms Feedback.six_necessary
#print axioms Feedback.six_impossible
#print axioms Feedback.six_tolerance
#print axioms Feedback.tilt_unit
#print axioms Feedback.angle_debt
#print axioms Feedback.deficit_nonneg
#print axioms Feedback.angle_cost
#print axioms Feedback.chosen_loud
#print axioms Feedback.fee_one
#print axioms Feedback.angle_fee_nonneg
#print axioms Feedback.amplitude_floor
#print axioms Feedback.branch_bill
#print axioms Feedback.collective_bill
#print axioms Feedback.charge_moved
#print axioms Feedback.balance_same
#print axioms Feedback.tick_range
#print axioms Feedback.fine_range
#print axioms Feedback.near_left
#print axioms Feedback.near_right
#print axioms Feedback.weak_sharp
#print axioms Feedback.strong_sharp
#print axioms Feedback.middle_sharp
#print axioms Feedback.span_sharp
#print axioms Feedback.six_sharp
#print axioms Feedback.gate_sharp
#print axioms Feedback.left_sharp
#print axioms Feedback.right_sharp
#print axioms Feedback.two_changes
#print axioms Feedback.key_tight
#print axioms Feedback.tight_radius
#print axioms Feedback.key_enclosure
#print axioms Feedback.big_loud
#print axioms Feedback.balance_bound
