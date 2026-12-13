import TwoCube
import TwoSpectral

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Signature

abbrev Coeff := Fin 4 → ℝ

def crossAt (W : Frame) (a b : Direction) := beam (column W a) b

def crossTable (W : Frame) : Coeff :=
  ![crossAt W axis axis,crossAt W verticalAxis axis,
    crossAt W axis verticalAxis,crossAt W verticalAxis verticalAxis]

def contract (p : Coeff) (a b : Direction) : ℝ :=
  (a.x*p 0+a.y*p 1)*b.x+(a.x*p 2+a.y*p 3)*b.y

def margMatch (W U : Frame) :=
  (∀ a,column W a 0=column U a 0) ∧ ∀ b,beam W.g b=beam U.g b

def scoreAt (W : Frame) (a b : Direction) :=
  1-(column W a 0^2+beam W.g b^2+crossAt W a b^2)/2048

def indistinguishable (W U : Frame) := ∀ T,frameRisk W T=frameRisk U T

theorem contract_table (W : Frame) (a b : Direction) :
    contract (crossTable W) a b=crossAt W a b := by
  change (a.x*crossAt W axis axis+a.y*crossAt W verticalAxis axis)*b.x+
    (a.x*crossAt W axis verticalAxis+a.y*crossAt W verticalAxis verticalAxis)*b.y=_
  simp only [crossAt,column,beam,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,cosAt,sinAt,axis,verticalAxis]
  ring

theorem contract_ext {p q : Coeff} (h : ∀ a b,contract p a b=contract q a b) : p=q := by
  funext i
  have h₀ := h axis axis
  have h₁ := h verticalAxis axis
  have h₂ := h axis verticalAxis
  have h₃ := h verticalAxis verticalAxis
  simp only [contract,axis,verticalAxis,zero_mul,one_mul,mul_zero,mul_one,zero_add,add_zero]
    at h₀ h₁ h₂ h₃
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem contract_neg (p : Coeff) (a b : Direction) :
    contract (-p) a b= -contract p a b := by simp [contract];ring

theorem score_value (W : Frame) (a b : Direction) :
    scoreAt W a b=frameValue W+staticFee W a b/2048 := by
  unfold scoreAt frameValue staticFee crossAt
  ring

theorem score_min (W : Frame) (a b : Direction) (r : Bool → Bool → Report) :
    frameRisk W (staticPlan a b (staticBest W a b))=scoreAt W a b ∧
    scoreAt W a b≤frameRisk W (staticPlan a b r) := by
  rw [frame_normalize,static_ideal,score_value,frame_normalize]
  exact ⟨rfl,add_le_add_right (div_le_div_of_nonneg_right (static_le W a b r) (by norm_num)) _⟩

theorem score_test {W U : Frame} (hm : margMatch W U) (a b : Direction) :
    scoreAt W a b=scoreAt U a b ↔ crossAt W a b^2=crossAt U a b^2 := by
  unfold scoreAt
  rw [hm.1 a,hm.2 b]
  constructor <;> intro h <;> linarith only [h]

theorem signature_full {W U : Frame} (hm : margMatch W U)
    (h : crossTable W=crossTable U) : indistinguishable W U := by
  intro T
  have hb (a b) : crossAt W a b=crossAt U a b := by
    rw [←contract_table,h,contract_table]
  unfold frameRisk
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [square_linear]
  rw [frame_moment,frame_moment,hm.1,returnAt,returnAt,beam_add,beam_add,hm.2,beam_scale,
    beam_scale]
  rw [show beam (column W T.a) (T.b z)=beam (column U T.a) (T.b z) from hb _ _]

end Signature

section Auditor

def auditor (a b : Direction) (p q r : ℝ) :=
  staticPlan a b (fun z y => (sg z*p,sg y*(q+sg z*r)))

theorem audit_risk (W : Frame) (a b : Direction) (p q r : ℝ) :
    frameRisk W (auditor a b p q r)=
      1+(p^2+q^2+r^2-2*(p*column W a 0+q*beam W.g b+r*crossAt W a b))/2048 := by
  simp only [frameRisk,auditor,staticPlan,Fintype.sum_bool,frame_loss,
    expectationFee,frameValue,returnAt,beam_add,beam_scale,crossAt,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem signature_iff (W U : Frame) :
    indistinguishable W U ↔ margMatch W U ∧ crossTable W=crossTable U := by
  refine ⟨fun h => ?_,fun h => signature_full h.1 h.2⟩
  have eq (a b p q r) := h (auditor a b p q r)
  simp only [audit_risk] at eq
  refine ⟨⟨fun a => ?_,fun b => ?_⟩,contract_ext fun a b => ?_⟩
  · linarith only [eq a axis 1 0 0]
  · linarith only [eq axis b 0 1 0]
  · rw [contract_table,contract_table]
    linarith only [eq a b 0 0 1]

theorem reference_congr {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ≤1)
    (hw : dominates W κ) (hu : dominates U κ) (h : indistinguishable W U) :
    frameValue W=frameValue U := by
  apply le_antisymm
  · exact (frame_reference hκ hl hw (fullTest U)).2.trans_eq
      ((h _).trans (frame_reference hκ hl hu (fullTest U)).1)
  · exact (frame_reference hκ hl hu (fullTest W)).2.trans_eq
      ((h _).symm.trans (frame_reference hκ hl hw (fullTest W)).1)

theorem gap_congr {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ≤1)
    (hw : dominates W κ) (hu : dominates U κ) (h : indistinguishable W U)
    (T : Test) : frameGap W T=frameGap U T := by
  have he := h T
  rw [frame_normalize,frame_normalize,reference_congr hκ hl hw hu h] at he
  linarith only [he]

theorem front_congr {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ<1)
    (hw : dominates W κ) (hu : dominates U κ) (h : indistinguishable W U) :
    front W=front U :=
  (common_optimum hκ hl hw hu).mp ⟨fullTest W,full_gap _,
    (gap_congr hκ hl.le hw hu h _).symm.trans (full_gap _)⟩

end Auditor

section Cubic

def cubic (p : Coeff) (x : ℝ) := p 0+x*p 1+x^2*p 2+x^3*p 3

def divided (p : Coeff) (x y : ℝ) :=
  p 1+(x+y)*p 2+(x^2+x*y+y^2)*p 3

theorem cubic_pair {p : Coeff} {x y : ℝ} (hne : x≠y) (hx : cubic p x=0)
    (hy : cubic p y=0) : divided p x y=0 := by
  apply (mul_eq_zero.mp (show (x-y)*divided p x y=0 by
    unfold divided
    unfold cubic at hx hy
    linear_combination hx-hy)).resolve_left (sub_ne_zero.mpr hne)

theorem cubic_triple {p : Coeff} {x y z : ℝ} (hne : y≠z) (hy : divided p x y=0)
    (hz : divided p x z=0) : p 2+(x+y+z)*p 3=0 := by
  apply (mul_eq_zero.mp (show (y-z)*(p 2+(x+y+z)*p 3)=0 by
    unfold divided at hy hz
    linear_combination hy-hz)).resolve_left (sub_ne_zero.mpr hne)

theorem cubic_four {p : Coeff} {x y z w : ℝ} (hxy : x≠y) (hxz : x≠z) (hxw : x≠w)
    (hyz : y≠z) (hyw : y≠w) (hzw : z≠w)
    (hx : cubic p x=0) (hy : cubic p y=0) (hz : cubic p z=0) (hw : cubic p w=0) :
    p=0 := by
  have ha := cubic_pair hxy hx hy
  have hb := cubic_triple hyz ha (cubic_pair hxz hx hz)
  have hc := cubic_triple hyw ha (cubic_pair hxw hx hw)
  have hd : p 3=0 := (mul_eq_zero.mp (show (z-w)*p 3=0 by
    linear_combination hb-hc)).resolve_left (sub_ne_zero.mpr hzw)
  have he : p 2=0 := by simpa [hd] using hb
  have hf : p 1=0 := by simpa [divided,hd,he] using ha
  have hg : p 0=0 := by simpa [cubic,hd,he,hf] using hx
  funext i
  fin_cases i
  · exact hg
  · exact hf
  · exact he
  · exact hd

theorem four_hits {p : Coeff} {f : Fin 7 → ℝ} (hf : Function.Injective f)
    {S : Finset (Fin 7)} (hs : 4≤S.card) (h : ∀ i∈S,cubic p (f i)=0) : p=0 := by
  let u : Fin 4 → Fin 7 := fun i => S.orderEmbOfFin rfl (Fin.castLE hs i)
  have he : Function.Injective u := by
    intro i j hh
    exact Fin.ext (congrArg (fun a : Fin S.card => a.val) ((S.orderEmbOfFin rfl).injective hh))
  have hn {i j : Fin 4} (hij : i≠j) : f (u i)≠f (u j) := (hf.comp he).ne hij
  have hz (i : Fin 4) : cubic p (f (u i))=0 :=
    h _ (S.orderEmbOfFin_mem rfl _)
  exact cubic_four (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))
    (hn (by decide)) (hn (by decide)) (hz 0) (hz 1) (hz 2) (hz 3)

theorem seven_hits {p q : Coeff} {f : Fin 7 → ℝ} (hf : Function.Injective f)
    (h : ∀ i,cubic p (f i)^2=cubic q (f i)^2) : p=q ∨ p= -q := by
  let S := Finset.univ.filter fun i => cubic p (f i)=cubic q (f i)
  by_cases hs : 4≤S.card
  · left
    apply sub_eq_zero.mp
    apply four_hits hf hs
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    simp only [cubic,Pi.sub_apply] at he ⊢
    linear_combination he
  · right
    apply sub_eq_zero.mp
    have hl : 4≤Sᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]
      omega
    apply four_hits hf hl
    intro i hi
    have hne : cubic p (f i)≠cubic q (f i) := fun he =>
      Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (h i)).resolve_left hne
    simp only [cubic,Pi.sub_apply,Pi.neg_apply] at he ⊢
    linear_combination he

end Cubic

section Seven

def lengthAt (t : ℝ) := √(1+t^2)

theorem length_pos (t : ℝ) : 0<lengthAt t := by unfold lengthAt;positivity

theorem length_sq (t : ℝ) : lengthAt t^2=1+t^2 := Real.sq_sqrt (by positivity)

def slant (t : ℝ) : Direction :=
  ⟨1/lengthAt t,t/lengthAt t,by
    rw [div_pow,div_pow,←add_div,one_pow,length_sq,div_self (by positivity)]⟩

def displayAt (W : Frame) (t : ℝ) := scoreAt W (slant t) (slant (t^2))

def mixedAt (W : Frame) (t : ℝ) := crossAt W (slant t) (slant (t^2))

def unsigned (W U : Frame) := crossTable W=crossTable U ∨ crossTable W= -crossTable U

theorem cubic_sample (W : Frame) (t : ℝ) :
    cubic (crossTable W) t=lengthAt t*lengthAt (t^2)*mixedAt W t := by
  have hp := length_pos t
  have hq := length_pos (t^2)
  rw [mixedAt,←contract_table]
  simp only [cubic,contract,slant]
  field_simp
  ring

theorem seven_scores {W U : Frame} (hm : margMatch W U)
    {f : Fin 7 → ℝ} (hf : Function.Injective f) :
    (∀ i,displayAt W (f i)=displayAt U (f i)) ↔ unsigned W U := by
  constructor
  · intro h
    apply seven_hits hf
    intro i
    rw [cubic_sample,cubic_sample,mul_pow _ (mixedAt W _),mul_pow _ (mixedAt U _),
      mixedAt,mixedAt]
    rw [(score_test hm _ _).mp (h i)]
  · intro h i
    apply (score_test hm _ _).mpr
    rw [←contract_table,←contract_table U]
    rcases h with h|h
    · rw [h]
    · rw [h,contract_neg,neg_sq]

theorem all_scores {W U : Frame} (hm : margMatch W U) :
    (∀ a b,scoreAt W a b=scoreAt U a b) ↔ unsigned W U := by
  constructor
  · intro h
    exact (seven_scores hm (f:=fun i => (i.val:ℝ)) (by
      intro i j he
      apply Fin.ext
      exact Nat.cast_injective (R:=ℝ) he)).mp fun _ => h _ _
  · intro h a b
    apply (score_test hm _ _).mpr
    rw [←contract_table,←contract_table U]
    rcases h with h|h
    · rw [h]
    · rw [h,contract_neg,neg_sq]

end Seven

section OneSign

def anchor (W : Frame) (f : Fin 7 → ℝ) (j : Fin 7) :=
  ∀ i,mixedAt W (f i)^2≤mixedAt W (f j)^2

def phaseBit (W : Frame) (t : ℝ) := decide (0≤mixedAt W t)

theorem anchor_exists (W : Frame) (f : Fin 7 → ℝ) : ∃ j,anchor W f j := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun i => mixedAt W (f i)^2) Finset.univ_nonempty
  exact ⟨j,fun i => h i (Finset.mem_univ _)⟩

theorem anchor_shared {W U : Frame} (hm : margMatch W U)
    {f : Fin 7 → ℝ} (h : ∀ i,displayAt W (f i)=displayAt U (f i))
    (j : Fin 7) : anchor W f j ↔ anchor U f j := by
  have he (i) : mixedAt W (f i)^2=mixedAt U (f i)^2 := (score_test hm _ _).mp (h i)
  simp only [anchor,he]

theorem zero_anchor {W : Frame} {f : Fin 7 → ℝ} (hf : Function.Injective f)
    {j : Fin 7} (hj : anchor W f j) (h : mixedAt W (f j)=0) : crossTable W=0 := by
  apply four_hits hf (S:=Finset.univ) (by norm_num)
  intro i _
  have hz : mixedAt W (f i)=0 := by
    nlinarith only [hj i,h]
  rw [cubic_sample,hz,mul_zero]

theorem one_sign {W U : Frame} (hm : margMatch W U)
    {f : Fin 7 → ℝ} (hf : Function.Injective f)
    (h : ∀ i,displayAt W (f i)=displayAt U (f i))
    {j : Fin 7} (hj : anchor W f j) :
    indistinguishable W U ↔ phaseBit W (f j)=phaseBit U (f j) := by
  rw [signature_iff]
  refine ⟨fun he => ?_,fun hs => ⟨hm,?_⟩⟩
  · unfold phaseBit mixedAt
    rw [←contract_table,he.2,contract_table]
  · rcases (seven_scores hm hf).mp h with ht|ht
    · exact ht
    have hn : mixedAt W (f j)= -mixedAt U (f j) := by
      rw [mixedAt,mixedAt,←contract_table,ht,contract_neg,contract_table]
    have hz : mixedAt U (f j)=0 := by
      simp only [phaseBit,hn,decide_eq_decide] at hs
      rcases le_total 0 (mixedAt U (f j)) with hp|hp
      · linarith only [hp,hs.mpr hp]
      · linarith only [hp,hs.mp (neg_nonneg.mpr hp)]
    rw [ht,zero_anchor hf ((anchor_shared hm h j).mp hj) hz,neg_zero]

end OneSign

section NullTriple

def narrow (p : Coeff) := ∀ i, |p i|≤1/4

abbrev PairProbes := Direction × Direction

def tripleMap (v : Fin 3 → PairProbes) : Coeff →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p i := contract p (v i).1 (v i).2
  map_add' p q := by
    funext i
    simp only [contract,Pi.add_apply]
    ring
  map_smul' s p := by
    funext i
    simp only [contract,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem null_triple (v : Fin 3 → PairProbes) :
    ∃ p : Coeff,p≠0 ∧ (∀ i,|p i|≤1/8) ∧ ∀ i,contract p (v i).1 (v i).2=0 := by
  have hk : LinearMap.ker (tripleMap v)≠⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by norm_num [Coeff,Module.finrank_pi])
  obtain ⟨p,hp,hn⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |p i|)
    Finset.univ_nonempty
  let a := 1/(8*(1+|p j|))
  have ha : 0<a := by unfold a;positivity
  refine ⟨a • p,smul_ne_zero ha.ne' hn,fun i => ?_,fun i => ?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha]
    unfold a
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hm i (Finset.mem_univ _)]
  · have he : tripleMap v (a • p)=0 := by
      rw [map_smul,LinearMap.mem_ker.mp hp,smul_zero]
    exact congrFun he i

theorem six_blind (v w : Fin 3 → PairProbes) :
    ∃ p q : Coeff,narrow p ∧ narrow q ∧ p≠q ∧ p≠ -q ∧
      (∀ i,contract p (v i).1 (v i).2= -contract q (v i).1 (v i).2) ∧
      (∀ i,contract p (w i).1 (w i).2=contract q (w i).1 (w i).2) := by
  obtain ⟨p,hp,hu,hv⟩ := null_triple v
  obtain ⟨q,hq,ht,hw⟩ := null_triple w
  refine ⟨p+q,p-q,fun i => ?_,fun i => ?_,fun h => hq ?_,fun h => hp ?_,
    fun i => ?_,fun i => ?_⟩
  · rw [Pi.add_apply]
    linarith only [abs_add_le (p i) (q i),hu i,ht i]
  · rw [Pi.sub_apply]
    linarith only [abs_sub (p i) (q i),hu i,ht i]
  · funext i
    have hi := congrFun h i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at hi ⊢
    linarith only [hi]
  · funext i
    have hi := congrFun h i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Pi.neg_apply] at hi ⊢
    linarith only [hi]
  · have hi := hv i
    simp only [contract,Pi.add_apply,Pi.sub_apply] at hi ⊢
    linear_combination 2*hi
  · have hi := hw i
    simp only [contract,Pi.add_apply,Pi.sub_apply] at hi ⊢
    linear_combination 2*hi

end NullTriple

section TiltRoot

def balanceAt (p : Coeff) (t : ℝ) :=
  (p 0*p 1+p 2*p 3)*(1-t^2)+(p 1^2+p 3^2-(16+p 0^2+p 2^2))*t

def mainRow (p : Coeff) (v : Direction) : V3 :=
  !₂[4*v.x,v.x*p 0+v.y*p 1,v.x*p 2+v.y*p 3]

def otherRow (p : Coeff) (v : Direction) : V3 :=
  !₂[-4*v.y,v.x*p 1-v.y*p 0,v.x*p 3-v.y*p 2]

theorem narrow_balance {p : Coeff} (h : narrow p) :
    ∃ t : ℝ, t∈Set.Icc (-1/4:ℝ) (1/4) ∧ balanceAt p t=0 := by
  have h₀ : ∀ i, p i^2≤1/16 := by
    intro i
    rw [←sq_abs]
    nlinarith only [abs_nonneg (p i),h i]
  have h₁ (i j) : |p i*p j|≤1/16 := by
    rw [abs_mul]
    exact (mul_le_mul (h i) (h j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm : |p 0*p 1+p 2*p 3|≤1/8 := by
    linarith only [abs_add_le (p 0*p 1) (p 2*p 3),h₁ 0 1,h₁ 2 3]
  have hc : Continuous (balanceAt p) := by unfold balanceAt;fun_prop
  have hp : balanceAt p (1/4)≤0 ∧ 0≤balanceAt p (-1/4) := by
    unfold balanceAt
    constructor <;>
      linarith only [abs_le.mp hm,h₀ 1,h₀ 3,sq_nonneg (p 0),sq_nonneg (p 2)]
  exact intermediate_value_Icc' (by norm_num : (-1:ℝ)/4≤1/4) hc.continuousOn hp

theorem slant_relation (t : ℝ) : (slant t).y=t*(slant t).x := by
  simp only [slant]
  ring

theorem rows_perp {p : Coeff} {t : ℝ} (h : balanceAt p t=0) :
    ⟪mainRow p (slant t),otherRow p (slant t)⟫_ℝ=0 := by
  rw [inner_three]
  let v := slant t
  change 4*v.x*(-4*v.y)+(v.x*p 0+v.y*p 1)*(v.x*p 1-v.y*p 0)+
    (v.x*p 2+v.y*p 3)*(v.x*p 3-v.y*p 2)=0
  rw [show v.y=t*v.x from slant_relation t]
  unfold balanceAt at h
  linear_combination v.x^2*h

def tinyFrame (p : Coeff) (t : ℝ) (h : balanceAt p t=0) : Frame where
  v := slant t
  g := !₂[0,4,0]
  d := mainRow p (slant t)
  h := otherRow p (slant t)
  muted := rfl
  perp := rows_perp h

end TiltRoot

section TinyValid

variable {p : Coeff} {t : ℝ} {h : balanceAt p t=0}

theorem small_mixed {x y : ℝ} (hx : bounded x) (hy : bounded y)
    (hp : narrow p) (i j : Fin 4) :
    |x*p i+y*p j|≤1/2 ∧ |x*p i-y*p j|≤1/2 := by
  have h₁ : |x*p i|≤1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)).trans (hp i)
  have h₂ : |y*p j|≤1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hy)).trans (hp j)
  constructor
  · linarith only [abs_add_le (x*p i) (y*p j),h₁,h₂]
  · linarith only [abs_sub (x*p i) (y*p j),h₁,h₂]

theorem tilted_y (ht : t∈Set.Icc (-1/4:ℝ) (1/4)) :
    |(slant t).y|≤1/4 := by
  rw [slant_relation,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_le.mpr (direction_bound _).1)).trans (abs_le.mpr (by
      constructor <;> linarith only [ht.1,ht.2]))

theorem small_valid (hp : narrow p) (ht : t∈Set.Icc (-1/4:ℝ) (1/4)) :
    mild (tinyFrame p t h) ∧ dominates (tinyFrame p t h) (1/2) := by
  let v := slant t
  have hy : |v.y|≤1/4 := tilted_y ht
  have hx : |v.x|≤1 := abs_le.mpr (direction_bound _).1
  have hq : |(-4)*v.y|≤1 := by
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [hy]
  have hs (i j) := small_mixed (direction_bound v).1 (direction_bound v).2 hp i j
  constructor
  · change |4*v.x|≤8 ∧ |(-4)*v.y|≤2 ∧ |(4:ℝ)|+|0|+
      2*(|v.x*p 0+v.y*p 1|+|v.x*p 2+v.y*p 3|+
        |v.x*p 1-v.y*p 0|+|v.x*p 3-v.y*p 2|)≤24
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_zero]
    refine ⟨by linarith only [hx],by linarith only [hq],?_⟩
    linarith only [(hs 0 1).1,(hs 2 3).1,(hs 1 0).2,(hs 3 2).2]
  · unfold dominates
    rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_three,norm_three]
    change (-4*v.y)^2+(v.x*p 1-v.y*p 0)^2+(v.x*p 3-v.y*p 2)^2≤
      (1/2:ℝ)^2*((4*v.x)^2+(v.x*p 0+v.y*p 1)^2+(v.x*p 2+v.y*p 3)^2)
    have H {u : ℝ} (hu : |u|≤1/2) : u^2≤1/4 := by
      rw [←sq_abs]
      nlinarith only [hu,abs_nonneg u]
    have hc : v.y^2≤1/16 := by
      rw [←sq_abs]
      nlinarith only [hy,abs_nonneg v.y]
    linarith only [hc,v.norm,H (hs 1 0).2,H (hs 3 2).2,
      sq_nonneg (v.x*p 0+v.y*p 1),sq_nonneg (v.x*p 2+v.y*p 3)]

end TinyValid

section TinyReal

def calibrated (W : Frame) :=
  mild W ∧ dominates W (1/2) ∧ (∀ a,column W a 0=4*a.x) ∧
    ∀ b,beam W.g b=4*b.x

theorem tiny_readout (p : Coeff) (t : ℝ) (h : balanceAt p t=0) (a b : Direction) :
    column (tinyFrame p t h) a 0=4*a.x ∧
      crossAt (tinyFrame p t h) a b=contract p a b := by
  let v := slant t
  rw [crossAt,column,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,
    smul_eq_mul,beam_add,beam_scale,beam_scale]
  change cosAt v a*(4*v.x)+sinAt v a*(-4*v.y)=4*a.x ∧
    cosAt v a*((v.x*p 0+v.y*p 1)*b.x+(v.x*p 2+v.y*p 3)*b.y)+
    sinAt v a*((v.x*p 1-v.y*p 0)*b.x+(v.x*p 3-v.y*p 2)*b.y)=contract p a b
  unfold cosAt sinAt
  constructor
  · linear_combination 4*a.x*v.norm
  · unfold contract
    linear_combination ((a.x*p 0+a.y*p 1)*b.x+(a.x*p 2+a.y*p 3)*b.y)*v.norm

theorem physical_table {p : Coeff} (hp : narrow p) :
    ∃ W,calibrated W ∧ crossTable W=p := by
  obtain ⟨t,ht,h⟩ := narrow_balance hp
  have hv := small_valid (h:=h) hp ht
  refine ⟨tinyFrame p t h,⟨hv.1,hv.2,fun a => (tiny_readout p t h a axis).1,
    fun b => ?_⟩,contract_ext fun a b => ?_⟩
  · change 4*b.x+0*b.y=4*b.x
    ring
  · rw [contract_table]
    exact (tiny_readout p t h a b).2

theorem calibrated_match {W U : Frame} (hw : calibrated W) (hu : calibrated U) :
    margMatch W U :=
  ⟨fun a => (hw.2.2.1 a).trans (hu.2.2.1 a).symm,
    fun b => (hw.2.2.2 b).trans (hu.2.2.2 b).symm⟩

def sameProbe (W U : Frame) (a : PairProbes) := scoreAt W a.1 a.2=scoreAt U a.1 a.2

theorem six_insufficient (v w : Fin 3 → PairProbes) :
    ∃ W U,calibrated W ∧ calibrated U ∧ margMatch W U ∧
      (∀ i,sameProbe W U (v i)) ∧ (∀ i,sameProbe W U (w i)) ∧ ¬unsigned W U := by
  obtain ⟨p,q,hp,hq,h₁,h₂,hv,hw⟩ := six_blind v w
  obtain ⟨W,hW,he⟩ := physical_table hp
  obtain ⟨U,hU,hf⟩ := physical_table hq
  have hm := calibrated_match hW hU
  refine ⟨W,U,hW,hU,hm,fun i => ?_,fun i => ?_,?_⟩
  · unfold sameProbe
    rw [score_test hm,←contract_table,←contract_table U,he,hf,hv,neg_sq]
  · unfold sameProbe
    rw [score_test hm,←contract_table,←contract_table U,he,hf,hw]
  · rw [unsigned,he,hf]
    exact not_or.mpr ⟨h₁,h₂⟩

end TinyReal

end Feedback

#print axioms Feedback.contract_table
#print axioms Feedback.contract_ext
#print axioms Feedback.contract_neg
#print axioms Feedback.score_value
#print axioms Feedback.score_min
#print axioms Feedback.score_test
#print axioms Feedback.signature_full
#print axioms Feedback.audit_risk
#print axioms Feedback.signature_iff
#print axioms Feedback.reference_congr
#print axioms Feedback.gap_congr
#print axioms Feedback.front_congr
#print axioms Feedback.cubic_pair
#print axioms Feedback.cubic_triple
#print axioms Feedback.cubic_four
#print axioms Feedback.four_hits
#print axioms Feedback.seven_hits
#print axioms Feedback.length_pos
#print axioms Feedback.length_sq
#print axioms Feedback.cubic_sample
#print axioms Feedback.seven_scores
#print axioms Feedback.all_scores
#print axioms Feedback.anchor_exists
#print axioms Feedback.anchor_shared
#print axioms Feedback.zero_anchor
#print axioms Feedback.one_sign
#print axioms Feedback.null_triple
#print axioms Feedback.six_blind
#print axioms Feedback.narrow_balance
#print axioms Feedback.slant_relation
#print axioms Feedback.rows_perp
#print axioms Feedback.small_mixed
#print axioms Feedback.tilted_y
#print axioms Feedback.small_valid
#print axioms Feedback.tiny_readout
#print axioms Feedback.physical_table
#print axioms Feedback.calibrated_match
#print axioms Feedback.six_insufficient
