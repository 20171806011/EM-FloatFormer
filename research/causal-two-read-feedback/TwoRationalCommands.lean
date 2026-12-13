import TwoWheel

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section CircleGrid

def chartDir (e f : Bool) (t : ℝ) : Direction :=
  ⟨sg e*((1-t^2)/(1+t^2)),sg f*((2*t)/(1+t^2)),by
    rw [mul_pow,mul_pow,sg_sq,sg_sq,one_mul,one_mul,div_pow,div_pow,←add_div]
    apply (div_eq_iff (by positivity)).mpr
    ring⟩

def ratSlope (a : Direction) := |a.y|/(1+|a.x|)

def signedChart (a : Direction) (t : ℝ) := chartDir (positiveTag a.x) (positiveTag a.y) t

def chordSq (a b : Direction) := (a.x-b.x)^2+(a.y-b.y)^2

theorem slope_inside (a : Direction) : unitPt (ratSlope a) := by
  unfold ratSlope
  have hy : |a.y|≤1 := abs_le.mpr (direction_bound a).2
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (by linarith only [hy,abs_nonneg a.x])⟩

theorem chart_sign (t : ℝ) : sg (positiveTag t)*|t|=t := by
  rw [←orient_left,←mul_assoc,←sq,sg_sq,one_mul]

theorem slope_recovers (a : Direction) : signedChart a (ratSlope a)=a := by
  have hn : |a.x|^2+|a.y|^2=1 := by rw [sq_abs,sq_abs,a.norm]
  have hd : 0<1+|a.x| := by positivity
  have hp : 0<1+ratSlope a^2 := by positivity
  have hx : (1-ratSlope a^2)/(1+ratSlope a^2)=|a.x| := by
    apply (div_eq_iff hp.ne').mpr
    unfold ratSlope
    field_simp
    linear_combination -(1+|a.x|)*hn
  have hy : 2*ratSlope a/(1+ratSlope a^2)=|a.y| := by
    apply (div_eq_iff hp.ne').mpr
    unfold ratSlope
    field_simp
    linear_combination -|a.y| *hn
  have h₀ : (signedChart a (ratSlope a)).x=a.x := by
    simp only [signedChart,chartDir,hx,chart_sign]
  have h₁ : (signedChart a (ratSlope a)).y=a.y := by
    simp only [signedChart,chartDir,hy,chart_sign]
  generalize signedChart a (ratSlope a)=b at *
  cases b
  cases a
  congr

theorem chord_identity (a : Direction) (u t : ℝ) :
    chordSq (signedChart a u) (signedChart a t)=4*(u-t)^2/((1+u^2)*(1+t^2)) := by
  simp only [chordSq,signedChart,chartDir,←mul_sub,mul_pow,sg_sq,one_mul]
  field_simp
  ring

theorem chart_close (a : Direction) (u : ℝ) :
    chordSq a (signedChart a u)≤4*(ratSlope a-u)^2 := by
  calc
    _ = chordSq (signedChart a (ratSlope a)) (signedChart a u) := by
      rw [slope_recovers]
    _ ≤ _ := by
      rw [chord_identity]
      exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _)))

end CircleGrid

section CodeGrid

abbrev Bearing (k : ℕ) := Bool × Bool × Fin (2^k+1)

def gridVal {k : ℕ} (j : Fin (2^k+1)) := (j.val:ℝ)/2^k

def encodeDir (k : ℕ) (a : Direction) : Bearing k :=
  (positiveTag a.x,positiveTag a.y,⟨⌊(2:ℝ)^k*ratSlope a⌋₊,by
    have hr := (slope_inside a).1
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_of_le (by
      push_cast
      exact mul_le_of_le_one_right (by positivity) (slope_inside a).2)⟩)

def decodeDir {k : ℕ} (c : Bearing k) := chartDir c.1 c.2.1 (gridVal c.2.2)

def roundDir (k : ℕ) (a : Direction) := decodeDir (encodeDir k a)

theorem grid_error (a : Direction) (k : ℕ) :
    0≤ratSlope a-gridVal (encodeDir k a).2.2 ∧
      ratSlope a-gridVal (encodeDir k a).2.2≤pix k := by
  let r := ratSlope a
  have hr : 0≤r := (slope_inside a).1
  change 0≤r-↑⌊(2:ℝ)^k*r⌋₊/2^k ∧ r-↑⌊(2:ℝ)^k*r⌋₊/2^k≤1/2^k
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
    linarith only [Nat.lt_floor_add_one ((2:ℝ)^k*r)]

theorem rounded_direction (a : Direction) (k : ℕ) :
    chordSq a (roundDir k a)≤(2*pix k)^2 := by
  have h := grid_error a k
  apply (chart_close a (gridVal (encodeDir k a).2.2)).trans
  linarith only [(sq_le_sq₀ h.1 (pix_pos k).le).mpr h.2]

theorem direction_rational {k : ℕ} (c : Bearing k) :
    ∃ x y : ℚ,(decodeDir c).x=(x:ℝ) ∧ (decodeDir c).y=(y:ℝ) := by
  let u : ℚ := c.2.2.val/2^k
  let e : ℚ := if c.1 then 1 else -1
  let f : ℚ := if c.2.1 then 1 else -1
  refine ⟨e*((1-u^2)/(1+u^2)),f*((2*u)/(1+u^2)),?_⟩
  have hx : sg c.1=(e:ℝ) := by simp [sg,e,apply_ite Rat.cast]
  have hy : sg c.2.1=(f:ℝ) := by simp [sg,f,apply_ite Rat.cast]
  simp only [decodeDir,chartDir,gridVal,hx,hy,u]
  push_cast
  exact ⟨rfl,rfl⟩

end CodeGrid

section AimRound

def turned (W : Frame) (k : ℕ) : Frame :=
  { W with v := roundDir k W.v }

def nextAim (c : V3) (k : ℕ) : V3 :=
  let b := roundDir k (face c)
  !₂[c 0,‖lastPair c‖*b.x,‖lastPair c‖*b.y]

theorem front_angle (W : Frame) (k : ℕ) :
    dist (front W) (front (turned W k))^2=‖W.d‖^2*chordSq W.v (roundDir k W.v) := by
  rw [front,front,tensor_sq]
  let a := roundDir k W.v
  change ‖W.g-W.g‖^2+‖W.d‖^2+‖W.d‖^2-2*cosAt a W.v*⟪W.d,W.d⟫_ℝ=‖W.d‖^2*chordSq W.v a
  rw [sub_self,norm_zero,real_inner_self_eq_norm_sq]
  unfold chordSq cosAt
  linear_combination -‖W.d‖^2*W.v.norm-‖W.d‖^2*a.norm

theorem turn_precision (W : Frame) (k : ℕ) :
    dist (front W) (front (turned W k))≤‖W.d‖*(2*pix k) := by
  have h := pix_pos k
  rw [←sq_le_sq₀ dist_nonneg (by positivity),front_angle,mul_pow]
  exact mul_le_mul_of_nonneg_left (rounded_direction _ _) (sq_nonneg _)

theorem aim_size (c : V3) (k : ℕ) : ‖lastPair (nextAim c k)‖=‖lastPair c‖ := by
  let b := roundDir k (face c)
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),plane_energy]
  change (‖lastPair c‖*b.x)^2+(‖lastPair c‖*b.y)^2=‖lastPair c‖^2
  linear_combination ‖lastPair c‖^2*b.norm

theorem aim_reply (c : V3) (k : ℕ) (y : Bool) :
    projectionAt (nextAim c k) y=projectionAt c y := by
  rw [projectionAt,projectionAt,aim_size]
  rfl

theorem aim_precision (c : V3) (k : ℕ) :
    dist c (nextAim c k)≤‖lastPair c‖*(2*pix k) := by
  have h := pix_pos k
  let a := face c
  let b := roundDir k a
  rw [←sq_le_sq₀ dist_nonneg (by positivity),dist_three,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rounded_direction a k) (sq_nonneg ‖lastPair c‖))
  change (c 0-c 0)^2+(c 1-‖lastPair c‖*b.x)^2+(c 2-‖lastPair c‖*b.y)^2≤
    ‖lastPair c‖^2*chordSq a b
  rw [←face_left c,←face_right c]
  change (c 0-c 0)^2+(‖lastPair c‖*a.x-‖lastPair c‖*b.x)^2+
    (‖lastPair c‖*a.y-‖lastPair c‖*b.y)^2≤_
  unfold chordSq
  exact le_of_eq (by ring)

theorem round_axis (k : ℕ) : roundDir k axis=axis := by
  have he : (roundDir k axis).x=axis.x ∧ (roundDir k axis).y=axis.y := by
    simp [roundDir,decodeDir,encodeDir,chartDir,gridVal,positiveTag,sg,ratSlope,axis]
  generalize roundDir k axis=b at *
  cases b
  unfold axis at *
  simp only at he
  congr <;> first | exact he.1 | exact he.2

theorem aim_command (c : V3) (k : ℕ) : face (nextAim c k)=roundDir k (face c) := by
  by_cases h : 0<‖lastPair c‖
  · let b := roundDir k (face c)
    have hx : (face (nextAim c k)).x=b.x := by
      apply mul_left_cancel₀ h.ne'
      rw [←aim_size c k,face_left,aim_size]
      rfl
    have hy : (face (nextAim c k)).y=b.y := by
      apply mul_left_cancel₀ h.ne'
      rw [←aim_size c k,face_right,aim_size]
      rfl
    change face (nextAim c k)=b
    generalize face (nextAim c k)=u at *
    cases u
    generalize b=v at *
    cases v
    congr
  · have h₀ : face c=axis := by simp only [face,dite_eq_right h]
    rw [h₀,round_axis]
    simp only [face,aim_size,dite_eq_right h]

end AimRound

section RoundCommit

theorem rounded_commit {W : Frame} {T : Test} {k : ℕ} {c : Bool → V3}
    {a b A : ℝ} (ha : 0≤a) (hb : 0≤b) (hA : 0≤A)
    (hv : T.a=roundDir k W.v) (hf : ∀ z,T.b z=roundDir k (face (c z)))
    (hs : ∀ z,‖lastPair (c z)‖≤A)
    (hk : ∀ z,dist (focus W z) (c z)≤a)
    (hl : ∀ z y,dist (projectionAt (c z) y) (asAnswer (T.output z y))≤b) :
    mismatchFee W T≤(‖W.d‖*(2*pix k)+(a+A*(2*pix k)+b))^2 := by
  have hp := pix_pos k
  apply transferred_fee (by positivity) (turn_precision W k)
  apply committed_fee (c:=fun z => nextAim (c z) k) hb hv
  · intro z
    rw [hf,aim_command]
  · intro z
    apply (dist_triangle _ (c z) _).trans
    apply add_le_add (hk z)
    exact (aim_precision _ _).trans (mul_le_mul_of_nonneg_right (hs z) (by positivity))
  · intro z y
    rw [aim_reply]
    exact hl z y

def roundProbes {M K L : Type} (D : SDevice M K L) (k : ℕ) : SDevice M K L :=
  { D with first := fun m => roundDir k (D.first m),next := fun j => roundDir k (D.next j) }

def finiteTables {M K L : Type} (D : SDevice M K L) (k : ℕ) :=
  (∃ a : M → Bearing k,∀ m,D.first m=decodeDir (a m)) ∧
  (∃ b : K → Bearing k,∀ j,D.next j=decodeDir (b j)) ∧
  (∀ l,∃ x y : ℚ,D.answer l=((x:ℝ),(y:ℝ)))

theorem round_probes_finite {M K L : Type} {D : SDevice M K L}
    (h : ∀ l,∃ x y : ℚ,D.answer l=((x:ℝ),(y:ℝ))) (k : ℕ) :
    finiteTables (roundProbes D k) k :=
  ⟨⟨fun m => encodeDir k (D.first m),fun _ => rfl⟩,
    ⟨fun j => encodeDir k (D.next j),fun _ => rfl⟩,h⟩

end RoundCommit

section RationalWheel

variable {r k : ℕ} {s online : Bool}

theorem fine_front_precision {x : Delay r} {m : FirstCells r s online k}
    (h : registered x m) : dist (front (exposed x)) (front (exposed (sampled m)))≤
      13*pix k/4 := by
  obtain ⟨he,hp,hu,hw⟩ := h
  have hh := pix_pos k
  rw [dist_comm,←sq_le_sq₀ dist_nonneg (by positivity)]
  apply (exposed_upper (sampled m) x he).trans
  have h₀ := bin_squared (hp 0)
  have ha : (pix (keep online k (0:Fin (r+1)).val)/2)^2=(pix k/2)^2 := by rw [Fin.val_zero,keep_now]
  have hi := h₀.trans_eq ha
  change ((binAim m.2.2.1).val-x.u.val)^2+((binAim m.2.2.2).val-x.w.val)^2+
    40*((binAim (m.2.1 0)).val-(x.p 0).val)^2≤_
  linarith only [hi,bin_squared hu,bin_squared hw,sq_nonneg (pix k)]


def rationalWheel (r : ℕ) (s online : Bool) (k : ℕ) :=
  roundProbes (wheelDevice r s online k) (k+8)

theorem rational_wheel_finite (r : ℕ) (s online : Bool) (k : ℕ) :
    finiteTables (rationalWheel r s online k) (k+8) := by
  apply round_probes_finite
  intro l
  let z : ℚ := if l.1 then 1 else -1
  let y : ℚ := if l.2.1 then 1 else -1
  let x : ℚ := (l.2.2.val+1/2:ℚ)/(2^k)
  refine ⟨8*z,y*(4+2*x),?_⟩
  have he : sg l.1=(z:ℝ) := by simp [sg,z,apply_ite Rat.cast]
  have hf : sg l.2.1=(y:ℝ) := by simp [sg,y,apply_ite Rat.cast]
  simp only [wheelDevice,wheelAnswer,binAim,he,hf,x]
  push_cast
  rfl

theorem wheel_d_limit (x : Delay r) : ‖(exposed x).d‖≤9 := by
  have hd : ‖(exposed x).d‖^2=64+(2+x.w.val)^2 :=
    (cube_spectrum (x.p 0) x.u x.w x.e).2.1
  nlinarith only [hd,action_range x.w]

theorem aim_limit (j : MidCells s k) : ‖lastPair (aimPoint j)‖≤6 := by
  rw [aimPoint,branch_norm]
  exact (amplitude_range _ _).2.le

theorem wheel_rational_row (m : FirstCells r s online k) :
    mismatchFee (exposed (sampled m)) (testRow (rationalWheel r s online k) m)≤
      (9*(2*pix (k+8))+(0+6*(2*pix (k+8))+pix k))^2 := by
  let c (z : Bool) := aimPoint (s:=s) (k:=k) (m.1,z,m.2.2)
  have hi (z) : dist (focus (exposed (sampled m)) z) (c z)≤0 := by
    rw [exposed,branch_identity]
    exact (dist_self _).le
  have hh : mismatchFee (exposed (sampled m)) (testRow (rationalWheel r s online k) m)≤
      (‖(exposed (sampled m)).d‖*(2*pix (k+8))+(0+6*(2*pix (k+8))+pix k))^2 :=
    rounded_commit (k:=k+8) le_rfl (pix_pos k).le (by norm_num) rfl (fun _ => rfl)
      (fun z => aim_limit (s:=s) (k:=k) (m.1,z,m.2.2)) hi
      (fun z y => answer_precision (s:=s) (k:=k) (m.1,z,m.2.2) y)
  have hp := pix_pos k
  have hq := pix_pos (k+8)
  apply hh.trans
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (wheel_d_limit _) (by positivity)) _

theorem rational_wheel_closed (r : ℕ) (s online : Bool) (k : ℕ) :
    achieves online (wheel r s) (wheelRoof k) (rationalWheel r s online k) := by
  obtain ⟨f,hf,hg⟩ := wheel_history r s online k
  refine ⟨f,hf,fun w => ?_⟩
  have h₁ := fine_front_precision (hg w)
  have hp := pix_pos k
  have hq := pix_pos (k+8)
  have h₂ := transferred_fee (by positivity) h₁ (wheel_rational_row (f w))
  refine (two_sided (by norm_num : (0:ℝ)≤1/8) (wheel_model s w).2 _).2.trans ?_
  have h₃ : pix (k+8)=pix k/256 := by unfold pix;rw [pow_add];ring
  rw [h₃] at h₂
  unfold wheel wheelRoof
  linarith only [h₂,sq_nonneg (pix k)]

end RationalWheel

section DyadicReply

def rationalAt (k : ℕ) (x : ℝ) : ℚ := (⌊(2:ℝ)^k*x⌋:ℚ)/(2:ℚ)^k

def rationalReply (k : ℕ) (p : Report) : Report := (rationalAt k p.1,rationalAt k p.2)

theorem rounded_real (k : ℕ) (x : ℝ) : |x-(rationalAt k x:ℝ)|≤pix k := by
  unfold rationalAt pix
  push_cast
  have h : 0≤x-↑⌊(2:ℝ)^k*x⌋/2^k := by
    rw [sub_nonneg,div_le_iff₀ (by positivity),mul_comm]
    exact Int.floor_le _
  rw [abs_of_nonneg h,sub_le_iff_le_add,←add_div,le_div_iff₀ (by positivity)]
  linarith only [Int.lt_floor_add_one ((2:ℝ)^k*x)]

theorem rounded_reply (k : ℕ) (p : Report) :
    dist (asAnswer p) (asAnswer (rationalReply k p))≤2*pix k := by
  have hp := pix_pos k
  rw [←sq_le_sq₀ dist_nonneg (by positivity),dist_two]
  have h (t) : (t-(rationalAt k t:ℝ))^2≤pix k^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (rounded_real _ _) 2
  change (p.1-(rationalAt k p.1:ℝ))^2+(p.2-(rationalAt k p.2:ℝ))^2≤_
  linarith only [h p.1,h p.2,sq_nonneg (pix k)]

theorem size_three (x : V3) : ‖x‖≤ |x 0|+|x 1|+|x 2| := by
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),norm_three]
  linarith only [sq_abs (x 0),sq_abs (x 1),sq_abs (x 2),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

theorem field_cap {W : Frame} (h : mild W) : ‖W.d‖≤20 := by
  linarith only [size_three W.d,h.1,h.2.2,abs_nonneg (W.g 1),abs_nonneg (W.g 2),
    abs_nonneg (W.h 1),abs_nonneg (W.h 2)]

theorem focus_cap {W : Frame} (h : mild W) (z : Bool) :
    ‖lastPair (focus W z)‖≤24 := by
  have he (i) : |focus W z i|≤ |W.g i|+|W.d i| := by
    rw [focus,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,sg_abs,one_mul]
  have hl : |focus W z 1|+|focus W z 2|≤24 := by
    linarith only [he 1,he 2,h.2.2,abs_nonneg (W.h 1),abs_nonneg (W.h 2),
      abs_nonneg (W.d 1),abs_nonneg (W.d 2)]
  rw [←sq_le_sq₀ (norm_nonneg _) (by norm_num),plane_energy]
  linarith only [sq_abs (focus W z 1),sq_abs (focus W z 2),
    mul_nonneg (abs_nonneg (focus W z 1)) (abs_nonneg (focus W z 2)),
    pow_le_pow_left₀ (by positivity) hl 2]

end DyadicReply

section FiniteFrame

variable {I M K L : Type} {online : Bool} {W : List I → Frame} {a b c κ : ℝ}

def precise (k : ℕ) (D : SDevice M K L) : SDevice M K L :=
  { roundProbes D k with answer := fun l => rationalReply k (D.answer l) }

theorem precise_finite (k : ℕ) (D : SDevice M K L) : finiteTables (precise k D) k :=
  ⟨⟨fun m => encodeDir k (D.first m),fun _ => rfl⟩,
    ⟨fun j => encodeDir k (D.next j),fun _ => rfl⟩,
    fun l => ⟨rationalAt k (D.answer l).1,rationalAt k (D.answer l).2,rfl⟩⟩

theorem rational_tables (hκ : 0≤κ) (hw : ∀ x,dominates (W x) κ)
    (hmild : ∀ x,mild (W x)) (hb : 0≤b) (hc : 0≤c)
    (hm : representable M online W a)
    (hk : innerNet K (middleImage W) b) (hl : innerNet L (finalImage W) c) (k : ℕ) :
    ∃ D : SDevice M K L,finiteTables D k ∧
      achieves online W ((1+κ)*(a+b+c+90*pix k)^2) D := by
  obtain ⟨rep,f,hf,hr⟩ := hm
  obtain ⟨item,hi⟩ := hk
  obtain ⟨result,hj⟩ := hl
  choose capture ht using hi
  choose finish hu using hj
  let D := lookup W rep item result capture finish
  refine ⟨precise k D,precise_finite k D,f,hf,?_⟩
  intro w
  let V := W (rep (f w))
  let c₀ := fun z => middleImage W (item (capture (rep (f w),z)))
  let T := testRow (precise k D) (f w)
  have hp := pix_pos k
  have h₀ : mismatchFee V T≤(‖V.d‖*(2*pix k)+(b+24*(2*pix k)+(c+2*pix k)))^2 := by
    apply rounded_commit (k:=k) (c:=c₀) hb (by positivity) (by norm_num) rfl (fun _ => rfl)
    · exact fun z => focus_cap (hmild _) _
    · exact fun z => ht (rep (f w),z)
    · intro z y
      let p := (testRow D (f w)).output z y
      have h₁ : dist (projectionAt (c₀ z) y) (asAnswer p)≤c :=
        hu (item (capture (rep (f w),z)),y)
      exact (dist_triangle _ _ _).trans (add_le_add h₁ (rounded_reply k p))
  have h₁ : mismatchFee V T≤(b+c+90*pix k)^2 := by
    apply h₀.trans
    apply pow_le_pow_left₀ (by positivity)
    have ht' : ‖V.d‖≤20 := field_cap (hmild _)
    linarith only [mul_le_mul_of_nonneg_right ht' hp.le]
  have h₂ := transferred_fee (by positivity) (hr w) h₁
  rw [show a+(b+c+90*pix k)=a+b+c+90*pix k by ring] at h₂
  exact (two_sided hκ (hw _) T).2.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

end FiniteFrame

section RealStorage

variable {I M K L : Type} {online : Bool} {W : List I → Frame} {δ κ : ℝ}
  {D : SDevice M K L}

theorem required_reps (hκ : 0≤κ) (hl : κ<1) (hw : ∀ x,dominates (W x) κ)
    (hδ : 0≤δ) (h : achieves online W ((1-κ)*δ^2) D) :
    representable M online W (2*δ) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg⟩ := fresh_rep f
  have he (w) := budget_fee hκ hl (hw w) (h w)
  refine ⟨g,f,hf,fun w => ?_⟩
  exact written_tests hf (fun m => devicePoint (testRow D m))
    (fun w => early_radius hδ (he w)) (hg w).symm [] (Or.inr rfl)

theorem finite_replacement (hκ : 0≤κ) (hl : κ<1) (hw : ∀ x,dominates (W x) κ)
    (hmild : ∀ x,mild (W x)) (hδ : 0≤δ)
    (h : achieves online W ((1-κ)*δ^2) D) (k : ℕ) :
    ∃ T : SDevice M K L,finiteTables T k ∧
      achieves online W ((1+κ)*(12*δ+90*pix k)^2) T := by
  have hm := required_reps hκ hl hw hδ h
  obtain ⟨_,hk,ht⟩ := three_necessary hκ hl hw hδ h
  rw [show 12*δ=2*δ+4*δ+6*δ by ring]
  exact rational_tables hκ hw hmild (by positivity) (by positivity) hm hk ht k

theorem storage_bound (hκ : 0≤κ) (hl : κ<1) (hw : ∀ x,dominates (W x) κ)
    (hmild : ∀ x,mild (W x)) (hδ : 0≤δ)
    (h : achieves online W ((1-κ)*δ^2) D) {k : ℕ} (hk : 90*pix k≤δ) :
    ∃ T : SDevice M K L,finiteTables T k ∧
      achieves online W ((1+κ)*(13*δ)^2) T := by
  obtain ⟨T,ht,hT⟩ := finite_replacement hκ hl hw hmild hδ h k
  have hh := pix_pos k
  exact ⟨T,ht,increase_budget hT (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hk]) _) (by positivity))⟩

end RealStorage

end Feedback

#print axioms Feedback.slope_inside
#print axioms Feedback.chart_sign
#print axioms Feedback.slope_recovers
#print axioms Feedback.chord_identity
#print axioms Feedback.chart_close
#print axioms Feedback.grid_error
#print axioms Feedback.rounded_direction
#print axioms Feedback.direction_rational
#print axioms Feedback.front_angle
#print axioms Feedback.turn_precision
#print axioms Feedback.aim_size
#print axioms Feedback.aim_reply
#print axioms Feedback.aim_precision
#print axioms Feedback.round_axis
#print axioms Feedback.aim_command
#print axioms Feedback.rounded_commit
#print axioms Feedback.round_probes_finite
#print axioms Feedback.fine_front_precision
#print axioms Feedback.rational_wheel_finite
#print axioms Feedback.wheel_d_limit
#print axioms Feedback.aim_limit
#print axioms Feedback.wheel_rational_row
#print axioms Feedback.rational_wheel_closed
#print axioms Feedback.rounded_real
#print axioms Feedback.rounded_reply
#print axioms Feedback.size_three
#print axioms Feedback.field_cap
#print axioms Feedback.focus_cap
#print axioms Feedback.precise_finite
#print axioms Feedback.rational_tables
#print axioms Feedback.required_reps
#print axioms Feedback.finite_replacement
#print axioms Feedback.storage_bound
