import TwoUniformRates

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TuningLaw

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

def tuneValue (t : ℝ) := 8*t/(9-t^2)
def tuneAmp (t : ℝ) := 4*(9+t^2)/(9-t^2)

theorem tune_range (ht : unitPt t) : 8≤9-t^2 ∧ 0<9-t^2 := by
  have hp := pow_le_one₀ ht.1 ht.2 (n:=2)
  exact ⟨by linarith only [hp],by linarith only [hp]⟩

theorem tune_diff (hx : unitPt x) (hy : unitPt y) :
    tuneValue x-tuneValue y=8*(9+x*y)/((9-x^2)*(9-y^2))*(x-y) := by
  have hp := (tune_range hx).2
  have hq := (tune_range hy).2
  unfold tuneValue
  field_simp
  ring

theorem tune_slope (hx : unitPt x) (hy : unitPt y) :
    0<8*(9+x*y)/((9-x^2)*(9-y^2)) ∧ 8*(9+x*y)/((9-x^2)*(9-y^2))≤2 := by
  have hp := (tune_range hx).2
  have hq := (tune_range hy).2
  have ha := hx.1
  have hb := hy.1
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [mul_le_mul hx.2 hy.2 hy.1 zero_le_one,
    mul_le_mul (tune_range hx).1 (tune_range hy).1 (by norm_num : (0:ℝ)≤8) hp.le]

theorem tune_dial : dial tuneValue := by
  refine ⟨fun x hx y hy h => sub_pos.mp ?_,?_,by norm_num [tuneValue],by norm_num [tuneValue]⟩
  · rw [tune_diff hy hx]
    exact mul_pos (tune_slope hy hx).1 (sub_pos.mpr h)
  exact (continuous_const.mul continuous_id).continuousOn.div
    (continuous_const.sub (continuous_id.pow 2)).continuousOn (fun _ h => (tune_range h).2.ne')

theorem tune_error (hx : unitPt x) (hy : unitPt y) :
    |tuneValue x-tuneValue y|≤2*|x-y| := by
  rw [tune_diff hx hy,abs_mul,abs_of_pos (tune_slope hx hy).1]
  exact mul_le_mul_of_nonneg_right (tune_slope hx hy).2 (abs_nonneg _)

theorem tune_norm (ht : unitPt t) :
    √(16+9*tuneValue t^2)=tuneAmp t := by
  have hp := (tune_range ht).2
  have hs : 0<tuneAmp t := by unfold tuneAmp;positivity
  rw [←Real.sqrt_sq hs.le]
  congr 1
  unfold tuneAmp tuneValue
  field_simp
  ring

theorem tune_center (a : Facing J) (ht : unitPt t) :
    √(16+9*‖tuneValue t • a.v‖^2)=tuneAmp t := by
  rw [norm_smul,Real.norm_eq_abs,a.norm,mul_one,sq_abs,tune_norm ht]

end TuningLaw

section TuneWords

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

abbrev TuneWord (l : ℕ) := Fin (2^l+1)
def tuneRead (l : ℕ) (i : TuneWord l) := (i.val:ℝ)*pix l

def finiteTune (l : ℕ) (x : ℝ) : TuneWord l :=
  if h : ⌊(2:ℝ)^l*x⌋₊<2^l+1 then ⟨_,h⟩ else ⟨0,Nat.zero_lt_succ _⟩

theorem tune_word_unit (i : TuneWord l) : unitPt (tuneRead l i) := by
  have hh : (i.val:ℝ)≤2^l := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (pix_pos _).le,
    (mul_le_mul_of_nonneg_right hh (pix_pos _).le).trans_eq (pix_mul l)⟩

theorem finite_tune (l : ℕ) (hx : unitPt x) :
    |tuneRead l (finiteTune l x)-x|≤pix l := by
  have hp : 0≤(2:ℝ)^l*x := mul_nonneg (by positivity) hx.1
  have hu := mul_le_of_le_one_right (by positivity : 0≤(2:ℝ)^l) hx.2
  have hi : ⌊(2:ℝ)^l*x⌋₊<2^l+1 := (Nat.floor_lt hp).mpr (by push_cast;linarith only [hu])
  have he : tuneRead l (finiteTune l x)=roundedGate x l := by
    rw [tuneRead,finiteTune,dite_eq_left hi]
    dsimp only
    rw [←Int.floor_toNat,←Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hp),
      pix,mul_one_div]
    rfl
  rw [he,abs_sub_comm,abs_of_nonneg (rounded_distance x l).1]
  exact (rounded_distance x l).2

def tuneIndex (l : ℕ) (q : ℝ) := finiteTune l (pullMark tuneValue (clipLine 0 1 q))

theorem tune_index (l : ℕ) (q : ℝ) :
    |tuneValue (tuneRead l (tuneIndex l q))-clipLine 0 1 q|≤2*pix l := by
  obtain ⟨hp,he⟩ := pullMark_in tune_dial (clip_line_in zero_le_one q)
  have hv := tune_error (tune_word_unit (finiteTune l (pullMark tuneValue (clipLine 0 1 q)))) hp
  rw [he] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (finite_tune l hp) (by norm_num))

theorem square_quiet (hx : unitPt x) (hy : unitPt y) (hq : unitPt q)
    (hr : unitPt r) (hh : |x-y|≤δ) (he : |q-r|≤t) :
    (x-q)^2≤(y-r)^2+2*(δ+t) := by
  let a := x-q
  let b := y-r
  have h₁ : |a-b|≤δ+t := by
    unfold a b
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp he]
  have h₂ : |a+b|≤2 := by
    unfold a b
    apply abs_le.mpr
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hq.1,hq.2,hr.1,hr.2]
  have hv := ((le_abs_self ((a+b)*(a-b))).trans_eq (abs_mul _ _)).trans
    (mul_le_mul h₂ h₁ (abs_nonneg _) (by norm_num))
  unfold a b at hv
  linarith only [hv]

end TuneWords

section FirmTable

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

structure FixedTable (I M K : Type) (l : ℕ) where
  writer : Writer I M
  hand : M → Bool → K
  sign : K → Bool
  level : K → TuneWord l

def integerPartners (a : Facing J) (D : FixedTable I M K l) : Partners J M K where
  point j := tuneValue (tuneRead l (D.level j)) • a.v
  mark := D.sign
  pick := D.hand

def integerTable (a : Facing J) (D : FixedTable I M K l) :=
  useBalls (separateEnds (integerPartners a D))

def chargedWord (W : List I → Fog J H) (a : Facing J) (D : FixedTable I M K l) (w : List I) :=
  fogCost (W w) (vectorRow (integerTable a D) (D.writer.atWord w))

def finiteFits (W : List I → Fog J H) (a : Facing J) (M K : Type) (l : ℕ) (E : ℝ) :=
  ∃ D : FixedTable I M K l,∀ w,chargedWord W a D w≤E

theorem finite_fits {W : List I → Fog J H} (h : finiteFits W a M K l E) :
    fogFits true W M K (K × Bool) E := by
  obtain ⟨D,hd⟩ := h
  exact ⟨D.writer.atWord,integerTable a D,fun _ => ⟨D.writer,rfl⟩,hd⟩

theorem integer_command (a : Facing J) (D : FixedTable I M K l) (j : K) :
    let t := tuneRead l (D.level j)
    let d := integerTable a D
    (d.second j).c=(9-t^2)/(9+t^2) ∧
    (d.second j).v=(sg (D.sign j)*6*t/(9+t^2)) • a.v ∧
    ∀ y,d.decode (j,y)=socketReply J (D.sign j) y (4*(9+t^2)/(9-t^2)) := by
  let t := tuneRead l (D.level j)
  have hx : unitPt t := tune_word_unit _
  have he := tune_center a (tune_word_unit (D.level j))
  have hp := (tune_range hx).2
  have hu : 0<9+t^2 := by positivity
  dsimp only
  simp only [integerTable,useBalls,separateEnds,integerPartners,centerSocket,socketCmd,
    radialMean,fair_const,he,smul_smul]
  change 4/tuneAmp t=(9-t^2)/(9+t^2) ∧ (3*sg (D.sign j)/tuneAmp t*tuneValue t) • a.v=
    (sg (D.sign j)*6*t/(9+t^2)) • a.v ∧ _
  refine ⟨?_,?_,fun y => rfl⟩
  · unfold tuneAmp
    field_simp
  have hh : 3*sg (D.sign j)/tuneAmp t*tuneValue t=sg (D.sign j)*6*t/(9+t^2) := by
    unfold tuneAmp tuneValue
    field_simp
    ring
  rw [hh]

end FirmTable

section FirmPrice

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

def projectedTune (a : Facing J) (p : Plane J) (l : ℕ) :=
  tuneIndex l ⟪a.v,p⟫_ℝ

def freezeTable (a : Facing J) (P : Partners J M K) (Z : Writer I M) (l : ℕ) :
    FixedTable I M K l := ⟨Z,P.pick,P.mark,fun j => projectedTune a (P.point j) l⟩

theorem tune_bill (a : Facing J) (p : Plane J) (l : ℕ)
    (hx : unitPt x) (hy : unitPt y) (h : |x-y|≤δ) :
    9*‖x • a.v-tuneValue (tuneRead l (projectedTune a p l)) • a.v‖^2≤
      9*‖y • a.v-p‖^2+18*(δ+2*pix l) := by
  let q := ⟪a.v,p⟫_ℝ
  have hp := rail_project a 0 p y
  rw [sub_zero,zero_add] at hp
  have hv := clip_line_bill hy q
  have he := square_quiet hx hy (dial_unit tune_dial (tune_word_unit (tuneIndex l q)))
    (clip_line_in zero_le_one q) h (tune_index l q)
  rw [←sub_smul,norm_smul,Real.norm_eq_abs,a.norm,mul_one,sq_abs]
  change (y-q)^2≤_ at hp
  change 9*(x-tuneValue (tuneRead l (tuneIndex l q)))^2≤_
  linarith only [hp,hv,he,sq_nonneg (q-clipLine 0 1 q)]

theorem firm_bill (a : Facing J) (P : Partners J M K) (Z : Writer I M)
    (l : ℕ) (F : Fog J H) (w : List I)
    (hp : ∀ r,P.mark (P.pick (Z.atWord w) r)=r)
    (hx : unitPt x) (hy : unitPt y) (hd : |x-y|≤δ) (hf : fogMean F=x • a.v)
    (he : fair (fun r => 9*‖y • a.v-P.point (P.pick (Z.atWord w) r)‖^2)≤E) :
    fogCost F (vectorRow (integerTable a (freezeTable a P Z l)) (Z.atWord w))≤
      E+18*(δ+2*pix l) := by
  let D := freezeTable a P Z l
  let B := separateEnds (integerPartners a D)
  have hh : ballWired B (Z.atWord w) := by
    intro r
    simp [B,D,integerPartners,freezeTable,laneSlot,separateEnds,centerSocket,hp r]
  change fogCost F (vectorRow (useBalls B) (Z.atWord w))≤_
  rw [fog_ball_exact _ _ hh,hf]
  simp only [B,D,integerPartners,freezeTable,laneSlot,separateEnds,star_center_cost,fair] at he ⊢
  have ht (r) := tune_bill a (P.point (P.pick (Z.atWord w) r)) l hx hy hd
  linarith only [ht true,ht false,he]

theorem firm_near [Fintype K] [Fintype L] {W : List I → Fog J H}
    (a : Facing J) (hk : 2≤Fintype.card K) (hl : 4≤Fintype.card L)
    (h : fogFits true W M K L E) (l : ℕ) :
    ∃ D : FixedTable I M K l,∀ (V : List I → Fog J H) (δ : ℝ),
      (∀ w,∃ x y,unitPt x ∧ unitPt y ∧ |x-y|≤δ ∧
        fogMean (V w)=x • a.v ∧ fogMean (W w)=y • a.v) →
      ∀ w,chargedWord V a D w≤E+18*(δ+2*pix l) := by
  obtain ⟨z,P,hz,he⟩ := paired_any hk hl h
  obtain ⟨Z,rfl⟩ := hz rfl
  refine ⟨freezeTable a P Z l,fun V δ h w => ?_⟩
  obtain ⟨x,y,hx,hy,hd,hf,hg⟩ := h w
  have hh := (he w).2
  rw [hg] at hh
  exact firm_bill a P Z l (V w) w (he w).1 hx hy hd hf hh

end FirmPrice

section SensorPack

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

abbrev SensorPack (n l : ℕ) := Fin (n-1) → TuneWord l

def recordPack (n l : ℕ) (u : Fin (n-1) → ℝ) : SensorPack n l :=
  fun i => finiteTune l (u i)

def readPack (n l : ℕ) (w : SensorPack n l) (i : Fin (n-1)) := tuneRead l (w i)

theorem pack_unit (n l : ℕ) (w : SensorPack n l) : inSettings (readPack n l w) :=
  fun _ => tune_word_unit _

theorem pack_sense (hn : 2≤n) (hu : inSettings u) (l : ℕ) (hx : unitPt x) :
    |light (perturbed n u) x-light (perturbed n (readPack n l (recordPack n l u))) x|≤pix l := by
  let v := readPack n l (recordPack n l u)
  have hh (i) : |(u-v) i|≤pix l := (abs_sub_comm (u i) (v i)).trans_le (finite_tune l (hu i))
  have he := poly_span hn (pix_pos l).le hh hx
  have hm := mu_scale hn
  have hp := mul_le_mul_of_nonneg_left he hm.1.le
  rw [←abs_of_pos hm.1,←abs_mul,abs_of_pos hm.1] at hp
  have ht : |seamMu n*seamPolynomial n (u-v) x|≤pix l/32 := by
    linarith only [hp,mul_le_mul_of_nonneg_right hm.2.2.1 (pix_pos l).le]
  rw [←poly_sub] at ht
  change |light (perturbed n u) x-light (perturbed n v) x|≤pix l
  unfold light perturbed
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ht,pix_pos l]

def litWorld (hn : 2≤n) (a : Facing J) (s : I → Bool) (hu : inSettings u) :=
  litFog (perturbed_dial hn hu) a ∘ axisAt s

def litBudget (n k : ℕ) :=
  9/64*(floorCost true n+traceWidth n k^2/(16*n*denom true n))

theorem lit_fit {hn : 2≤n} (hu : inSettings u) :
    settingFits hn a s M K L k u ↔
      fogFits true (litWorld hn a s hu) M K L (litBudget n k) := by
  have he : tubeCost (light (perturbed n u)) n (traceWidth n k^2/(16*n*denom true n))=
      litBudget n k := by
    rw [tubeCost,dialPrice,light_span (perturbed_dial hn hu),litBudget]
    ring
  constructor
  · rintro ⟨_,ht⟩
    rw [he] at ht
    exact ht
  intro ht
  exact ⟨hu,by rw [he];exact ht⟩

theorem light_unit {f : ℝ → ℝ} (hf : dial f) (hx : unitPt x) : unitPt (light f x) := by
  have hh := dial_unit hf hx
  unfold light
  constructor <;> linarith only [hh.1,hh.2]

theorem lit_near (hn : 2≤n) (a : Facing J) (s : I → Bool) (hu : inSettings u) (l : ℕ)
    (w : List I) : ∃ x y,unitPt x ∧ unitPt y ∧ |x-y|≤pix l ∧
        fogMean (litWorld hn a s hu w)=x • a.v ∧
        fogMean (litWorld hn a s (pack_unit n l (recordPack n l u)) w)=y • a.v := by
  have hx := (axisAt s w).property
  exact ⟨_,_,light_unit (perturbed_dial hn hu) hx,
    light_unit (perturbed_dial hn (pack_unit n l (recordPack n l u))) hx,
    pack_sense hn hu l hx,lit_mean (perturbed_dial hn hu) _ _,
    lit_mean (perturbed_dial hn (pack_unit n l (recordPack n l u))) _ _⟩

end SensorPack

section TuneDepth

variable {J H I M K L : Type} [Fintype J] [Fintype H]
variable {x y q t r E δ : ℝ} {k n l : ℕ} {a : Facing J} {s : I → Bool}
variable {u v : Fin (n-1) → ℝ}

def tuneDepth (n d : ℕ) :=
  pix d≤seamNu n^2/(8192*n*denom true n)

theorem tune_depth (hn : 2≤n) : ∃ d,tuneDepth n d := by
  have hv := (nu_scale hn).1
  have hp := denom_pos true (show 0<n by omega)
  have hh : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨d,hd⟩ := pick_depth (show 0<seamNu n^2/(8192*n*denom true n) by positivity)
  exact ⟨d,hd.le⟩

theorem tune_paid {d : ℕ} (hd : tuneDepth n d) (k : ℕ) :
    litBudget n (k+1)+18*(pix (2*k+d)+2*pix (2*k+d))≤litBudget n k := by
  have hp : pix 1=1/2 := by norm_num [pix]
  unfold tuneDepth at hd
  unfold litBudget traceWidth
  rw [pixel_product k 1,hp,pixel_product (2*k) d,two_mul k,pixel_product k k]
  have hv := mul_le_mul_of_nonneg_left hd (sq_nonneg (pix k))
  simp only [div_eq_mul_inv,mul_inv_rev] at hv ⊢
  linarith only [hv]

def packedPrice (hn : 2≤n) (a : Facing J) (s : I → Bool) (M K : Type) (d k : ℕ) :=
  ∃ Q : SensorPack n (2*k+d) → FixedTable I M K (2*k+d),
    ∀ (u : Fin (n-1) → ℝ) (hu : inSettings u) (w : List I),
      chargedWord (litWorld hn a s hu) a (Q (recordPack n (2*k+d) u)) w≤litBudget n k

theorem pack_to_any {hn : 2≤n} {d : ℕ} (h : packedPrice hn a s M K d k)
    (hu : inSettings u) :
    finiteFits (litWorld hn a s hu) a M K (2*k+d) (litBudget n k) := by
  obtain ⟨Q,hQ⟩ := h
  exact ⟨_,hQ u hu⟩

end TuneDepth

end Feedback

#print axioms Feedback.tune_range
#print axioms Feedback.tune_diff
#print axioms Feedback.tune_slope
#print axioms Feedback.tune_dial
#print axioms Feedback.tune_error
#print axioms Feedback.tune_norm
#print axioms Feedback.tune_center
#print axioms Feedback.tune_word_unit
#print axioms Feedback.finite_tune
#print axioms Feedback.tune_index
#print axioms Feedback.square_quiet
#print axioms Feedback.finite_fits
#print axioms Feedback.integer_command
#print axioms Feedback.tune_bill
#print axioms Feedback.firm_bill
#print axioms Feedback.firm_near
#print axioms Feedback.pack_unit
#print axioms Feedback.pack_sense
#print axioms Feedback.lit_fit
#print axioms Feedback.light_unit
#print axioms Feedback.lit_near
#print axioms Feedback.tune_depth
#print axioms Feedback.tune_paid
#print axioms Feedback.pack_to_any
