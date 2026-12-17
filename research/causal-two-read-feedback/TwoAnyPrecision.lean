import TwoTwins
import TwoRationalCommands

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section RoundColumn

variable {W : Frame} {a b : Direction} {k : ℕ} {u v x y : ℝ}

theorem beam_delta (p : V3) (b : Direction) (k : ℕ) :
    |beam p (roundDir k b)-beam p b|≤2*pix k*(|p 1|+|p 2|) := by
  have hh := rounded_direction b k
  have hp := pix_pos k
  unfold chordSq at hh
  have hx : |(roundDir k b).x-b.x|≤2*pix k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hh,sq_nonneg (b.y-(roundDir k b).y)]
  have hy : |(roundDir k b).y-b.y|≤2*pix k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hh,sq_nonneg (b.x-(roundDir k b).x)]
  rw [show beam p (roundDir k b)-beam p b=
    ((roundDir k b).x-b.x)*p 1+((roundDir k b).y-b.y)*p 2 by unfold beam;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

theorem rotated_chord (w a b : Direction) :
    (cosAt w a-cosAt w b)^2+(sinAt w a-sinAt w b)^2=chordSq b a := by
  calc
    _=chordSq b a*(w.x^2+w.y^2) := by unfold cosAt sinAt chordSq;ring
    _=_ := by rw [w.norm,mul_one]

theorem column_delta (W : Frame) (a : Direction) (k : ℕ) (i : Fin 3) :
    |column W (roundDir k a) i-column W a i|≤2*pix k*(|W.d i|+|W.h i|) := by
  have hh := (rotated_chord W.v (roundDir k a) a).trans_le (rounded_direction a k)
  have hp := pix_pos k
  let dx := cosAt W.v (roundDir k a)-cosAt W.v a
  let dy := sinAt W.v (roundDir k a)-sinAt W.v a
  have hx : |dx|≤2*pix k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_right (sq_nonneg dy)) hh
  have hy : |dy|≤2*pix k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg dx)) hh
  rw [show column W (roundDir k a) i-column W a i=dx*W.d i+dy*W.h i by
    simp only [column,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,dx,dy];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hy (abs_nonneg _))

theorem column_cap (W : Frame) (a : Direction) (i : Fin 3) :
    |column W a i|≤ |W.d i|+|W.h i| := by
  have hh := frame_unit W.v a
  have hx : |cosAt W.v a|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [hh,sq_nonneg (sinAt W.v a)]
  have hy : |sinAt W.v a|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [hh,sq_nonneg (cosAt W.v a)]
  simp only [column,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hx)
    (mul_le_of_le_one_left (abs_nonneg _) hy)

end RoundColumn

section RoundReturn

variable {W : Frame} {a b : Direction} {k : ℕ} {u v x y : ℝ}

theorem return_cap (W : Frame) (a : Direction) (z : Bool) (i : Fin 3) :
    |returnAt W a z i|≤ |W.g i|+|W.d i|+|W.h i| := by
  simp only [returnAt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,sg_abs,one_mul,add_assoc]
  exact add_le_add le_rfl (column_cap W a i)

theorem return_shift (W : Frame) (a b : Direction) (k : ℕ) (z : Bool) :
    |beam (returnAt W (roundDir k a) z) b-beam (returnAt W a z) b|≤
       2*pix k*(|W.d 1|+|W.d 2|+|W.h 1|+|W.h 2|) := by
  let p := column W (roundDir k a)-column W a
  have hh : beam (returnAt W (roundDir k a) z) b-beam (returnAt W a z) b=
      sg z*beam p b := by
    simp only [returnAt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,p,beam,PiLp.sub_apply]
    ring
  rw [hh,abs_mul,sg_abs,one_mul]
  refine (beam_bound p b).trans ?_
  simp only [p,PiLp.sub_apply]
  linarith only [column_delta W a k 1,column_delta W a k 2]

theorem answer_one (h : mild W) (a : Direction) (z : Bool) (k : ℕ) :
    |sg z*column W a 0|≤24 ∧
    |sg z*column W (roundDir k a) 0-sg z*column W a 0|≤20*pix k := by
  rw [←mul_sub,abs_mul,abs_mul,sg_abs,one_mul,one_mul]
  constructor
  · linarith only [column_cap W a 0,h.1,h.2.1]
  linarith only [column_delta W a k 0,
    mul_le_mul_of_nonneg_right h.1 (pix_pos k).le,
    mul_le_mul_of_nonneg_right h.2.1 (pix_pos k).le]

theorem answer_two (h : mild W) (a b : Direction) (z y : Bool) (k : ℕ) :
    |sg y*beam (returnAt W a z) b|≤24 ∧
    |sg y*beam (returnAt W (roundDir k a) z) (roundDir k b)-
      sg y*beam (returnAt W a z) b|≤48*pix k := by
  rw [←mul_sub,abs_mul,abs_mul,sg_abs,one_mul,one_mul]
  constructor
  · linarith only [beam_bound (returnAt W a z) b,return_cap W a z 1,return_cap W a z 2,
      h.2.2,abs_nonneg (W.d 1),abs_nonneg (W.d 2),abs_nonneg (W.h 1),abs_nonneg (W.h 2)]
  refine (abs_sub_le _ (beam (returnAt W (roundDir k a) z) b) _).trans ?_
  have h₁ := beam_delta (returnAt W (roundDir k a) z) b k
  have h₂ := return_shift W a b k z
  have he := (pix_pos k).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (return_cap W (roundDir k a) z 1) he,
    mul_le_mul_of_nonneg_right (return_cap W (roundDir k a) z 2) he,
    mul_le_mul_of_nonneg_right h.2.2 he]

end RoundReturn

section RoundAnswer

variable {W : Frame} {a b : Direction} {k : ℕ} {u v x y : ℝ}

def cropReply (x : ℝ) := min 24 (max (-24) x)

def gridReply (k : ℕ) (x : ℝ) := (rationalAt k (cropReply x):ℝ)

theorem crop_cap (x : ℝ) : |cropReply x|≤24 := by
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem crop_improves (x : ℝ) (hu : |u|≤24) :
    cropReply x^2-2*cropReply x*u ≤ x^2-2*x*u := by
  unfold cropReply
  by_cases hl : x≤ -24
  · rw [max_eq_left hl,min_eq_right (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (abs_le.mp hu).1),
      sq_nonneg (x+24)]
  rw [max_eq_right (le_of_not_ge hl)]
  rcases le_total x 24 with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (abs_le.mp hu).2),
      sq_nonneg (x-24)]

theorem grid_cap (k : ℕ) (x : ℝ) : |gridReply k x|≤25 := by
  have he : pix k≤1 := (pix_le (Nat.zero_le k)).trans (by norm_num [pix])
  have hf : |cropReply x-gridReply k x|≤1 := (rounded_real k _).trans he
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hf,abs_le.mp (crop_cap x)]

theorem grid_loss (k : ℕ) (x : ℝ) (hu : |u|≤24) (v : ℝ) :
    gridReply k x^2-2*gridReply k x*v ≤
      x^2-2*x*u+97*pix k+50*|v-u| := by
  let p := gridReply k x
  let q := cropReply x
  have h₁ : |p|≤25 := grid_cap k x
  have h₂ : |q|≤24 := crop_cap x
  have h₃ : |p-q|≤pix k := by rw [abs_sub_comm];exact rounded_real k _
  have h₄ : |p+q-2*u|≤97 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp hu]
  have h₅ : (p-q)*(p+q-2*u) ≤ pix k*97 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul h₃ h₄ (abs_nonneg _) (pix_pos k).le
  have h₆ : -(p*(v-u))≤25*|v-u| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have h₇ : q^2-2*q*u≤x^2-2*x*u := crop_improves x hu
  change p^2-2*p*v≤_
  linarith only [h₅,h₆,h₇]

def limitedReply (k : ℕ) (p : Report) : Report := (gridReply k p.1,gridReply k p.2)

theorem grid_fee (h : mild W) (a b : Direction) (z y : Bool) (p : Report) (k : ℕ) :
    expectationFee W (roundDir k a) z (roundDir k b) y (limitedReply k p)≤
    expectationFee W a z b y p+4096*pix k := by
  obtain ⟨h₁,h₂⟩ := answer_one h a z k
  obtain ⟨h₃,h₄⟩ := answer_two h a b z y k
  have hx := grid_loss k p.1 h₁ (sg z*column W (roundDir k a) 0)
  have hy := grid_loss k p.2 h₃
    (sg y*beam (returnAt W (roundDir k a) z) (roundDir k b))
  simp only [expectationFee,limitedReply]
  linarith only [hx,hy,h₂,h₄,pix_pos k]

end RoundAnswer

section Additive

variable {M K L I : Type} {D : SDevice M K L} {V : List I → Frame}
    {W : Frame} {C : ℝ} {online s : Bool}

def modest (D : SDevice M K L) (k : ℕ) : SDevice M K L :=
  {roundProbes D k with answer := fun l => limitedReply k (D.answer l)}

def shortGrid (k : ℕ) (r : ℝ) :=
  ∃ z : ℤ, |z|≤25*(2:ℤ)^k ∧ r=(z:ℝ)/2^k

def smallTables (D : SDevice M K L) (k : ℕ) :=
  finiteTables D k ∧ ∀ l,shortGrid k (D.answer l).1 ∧ shortGrid k (D.answer l).2

theorem grid_size (x : ℝ) (k : ℕ) : shortGrid k (gridReply k x) := by
  let z := ⌊(2:ℝ)^k*cropReply x⌋
  have he : gridReply k x=(z:ℝ)/2^k := by
    simp only [gridReply,rationalAt,z]
    push_cast
    rfl
  have hl := grid_cap k x
  rw [he,abs_div,abs_of_pos (show 0<(2:ℝ)^k by positivity),
    div_le_iff₀ (by positivity)] at hl
  exact ⟨z,by exact_mod_cast hl,he⟩

theorem modest_finite (D : SDevice M K L) (k : ℕ) : smallTables (modest D k) k := by
  refine ⟨⟨⟨fun m => encodeDir k (D.first m),fun _ => rfl⟩,
    ⟨fun j => encodeDir k (D.next j),fun _ => rfl⟩,
    fun l => ⟨rationalAt k (cropReply (D.answer l).1),
      rationalAt k (cropReply (D.answer l).2),rfl⟩⟩,
    fun l => ⟨grid_size _ _,grid_size _ _⟩⟩

theorem as_fee (W : Frame) (T : Test) :
    frameGap W T=fair (fun z => fair (fun y =>
      expectationFee W T.a z (T.b z) y (T.output z y))) := by
  conv_rhs => rw [fair]
  rw [expected_charge,expected_charge]
  simp only [frameGap,fair,show sg true=1 by rfl,show sg false= -1 by rfl]
  ring

theorem fair_margin {f g : Bool → ℝ} (h : ∀ i,f i≤g i+C) :
    fair f≤fair g+C := by
  unfold fair
  linarith only [h false,h true]

theorem modest_gap (h : mild W) (D : SDevice M K L) (m : M) (k : ℕ) :
    frameGap W (testRow (modest D k) m)≤frameGap W (testRow D m)+4096*pix k := by
  rw [as_fee,as_fee]
  refine fair_margin fun z => fair_margin fun y => ?_
  exact grid_fee h (D.first m) (D.next (D.write m z)) z y
    (D.answer (D.save (D.write m z) y)) k

theorem additive_precision (hw : ∀ w,mild (V w)) (h : achieves online V C D) (k : ℕ) :
    smallTables (modest D k) k ∧ achieves online V (C+4096*pix k) (modest D k) := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨modest_finite _ _,f,hf,fun w =>
    (modest_gap (hw w) D (f w) k).trans (add_le_add_left (hh w) _)⟩

end Additive

section LineFrame

variable {M K L I : Type} {D : SDevice M K L} {V : List I → Frame}
    {W : Frame} {C : ℝ} {online s : Bool}

def lineFrame (x : ℝ) (e : Bool) : Frame where
  v := axis
  g := !₂[0,4,0]
  d := !₂[8,0,sg e*scaleAt x]
  h := 0
  muted := rfl
  perp := inner_zero_right _

theorem line_mild {x : ℝ} (hx : unitPt x) (e : Bool) : mild (lineFrame x e) := by
  have hh := scale_range hx
  refine ⟨?_,?_,?_⟩
  · change |(8:ℝ)|≤8
    norm_num
  · change |(0:ℝ)|≤2
    norm_num
  change |(4:ℝ)|+|0|+2*(|0|+|sg e*scaleAt x|+|0|+|0|)≤24
  rw [abs_mul,sg_abs,abs_of_nonneg (show 0≤scaleAt x by linarith only [hh])]
  norm_num
  linarith only [hh]

theorem line_column (x : ℝ) (e : Bool) (a : Direction) :
    column (lineFrame x e) a=a.x • (lineFrame x e).d := by
  simp [column,lineFrame,cosAt,axis]

theorem line_fee (x : ℝ) (e : Bool) (a b : Direction) (z y : Bool) (p : Report) :
    expectationFee (lineFrame x e) a z b y p=squareFee x e a z b y p := by
  simp only [expectationFee,norm_three,returnAt,beam_add,beam_scale,line_column]
  rw [PiLp.smul_apply,smul_eq_mul]
  change 0^2+4^2+0^2+(8^2+0^2+(sg e*scaleAt x)^2)+p.1^2+p.2^2-2*p.1*sg z*(a.x*8)-
    2*p.2*sg y*(4*b.x+0*b.y+sg z*(a.x*(0*b.x+sg e*scaleAt x*b.y)))=_
  rw [mul_pow,sg_sq,squareFee,replyGain]
  ring

theorem line_gap (x : ℝ) (e : Bool) (T : Test) :
    frameGap (lineFrame x e) T=gap x e T := by
  simp only [as_fee,line_fee,gap,chargeZ]

theorem square_precision (h : squareServes online s C D) (k : ℕ) :
    smallTables (modest D k) k ∧ squareServes online s (C+4096*pix k) (modest D k) := by
  obtain ⟨f,hf,hh⟩ := h
  refine ⟨modest_finite _ _,f,fun w => ?_,hh⟩
  have ht := modest_gap (line_mild (coord_in w) (signAt s w)) D (f w) k
  rw [line_gap,line_gap] at ht
  exact ht.trans (add_le_add_left (hf w) _)

end LineFrame

section GridLate

variable {s online : Bool} {a b l k m n : ℕ} {C : ℝ}

def gridAffordable (online s : Bool) (m k l n : ℕ) (C : ℝ) :=
  ∃ (M K L : Type) (_ : Fintype M) (_ : Fintype K) (_ : Fintype L) (D : SDevice M K L),
    Fintype.card M≤m ∧ Fintype.card K≤k ∧ Fintype.card L≤l ∧
    smallTables D n ∧ squareServes online s C D

theorem grid_affordable (h : affordable online s a b l C) (n : ℕ) :
    gridAffordable online s a b l (n+12) (C+pix n) := by
  obtain ⟨M,K,L,_,_,_,D,ha,hb,hl,hd⟩ := h
  obtain ⟨hs,hp⟩ := square_precision hd (n+12)
  rw [show 4096*pix (n+12)=pix n by unfold pix;rw [pow_add];ring] at hp
  exact ⟨M,K,L,_,_,_,_,ha,hb,hl,hs,hp⟩

theorem grid_end (s : Bool) (k n : ℕ) :
    gridAffordable false s (sliceSize s k) (2*sliceSize s k) (k+4) (n+12)
      (leastLoud k+pix n) :=
  grid_affordable (late_end k s) n

theorem grid_stream (s : Bool) (k n : ℕ) :
    gridAffordable true s (copies s ((k+1)*16*(n+6)+1)) (2*sliceSize s k) (k+4)
      (n+13) (leastLoud k+pix n) := by
  have h := grid_affordable (late_sufficient s k (n+1)) (n+1)
  rw [show leastLoud k+pix (n+1)+pix (n+1)=leastLoud k+pix n by
        unfold pix;rw [pow_succ];ring] at h
  exact h

end GridLate

end Feedback

#print axioms Feedback.beam_delta
#print axioms Feedback.rotated_chord
#print axioms Feedback.column_delta
#print axioms Feedback.column_cap
#print axioms Feedback.return_cap
#print axioms Feedback.return_shift
#print axioms Feedback.answer_one
#print axioms Feedback.answer_two
#print axioms Feedback.crop_cap
#print axioms Feedback.crop_improves
#print axioms Feedback.grid_cap
#print axioms Feedback.grid_loss
#print axioms Feedback.grid_fee
#print axioms Feedback.grid_size
#print axioms Feedback.modest_finite
#print axioms Feedback.as_fee
#print axioms Feedback.fair_margin
#print axioms Feedback.modest_gap
#print axioms Feedback.additive_precision
#print axioms Feedback.line_mild
#print axioms Feedback.line_column
#print axioms Feedback.line_fee
#print axioms Feedback.line_gap
#print axioms Feedback.square_precision
#print axioms Feedback.grid_affordable
#print axioms Feedback.grid_end
#print axioms Feedback.grid_stream
