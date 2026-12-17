import TwoTriadWings

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section PoleChart

variable {J : Type} [Fintype J]

def sphereChart (x : Plane J) : Facing (Option J) where
  v := liftPlane ((1-‖x‖^2)/(1+‖x‖^2)) ((2/(1+‖x‖^2)) • x)
  norm := by
    rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,lift_sq,norm_smul,Real.norm_eq_abs,
      mul_pow (|_|),sq_abs]
    field_simp
    ring

theorem chart_chord (x y : Plane J) :
    ‖(sphereChart x).v-(sphereChart y).v‖^2=
    4*‖x-y‖^2/((1+‖x‖^2)*(1+‖y‖^2)) := by
  rw [norm_sub_sq_real,(sphereChart x).norm,(sphereChart y).norm,norm_sub_sq_real]
  simp only [sphereChart,lift_inner,real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

theorem chart_upper (x y : Plane J) :
    ‖(sphereChart x).v-(sphereChart y).v‖^2≤4*‖x-y‖^2 := by
  rw [chart_chord]
  apply div_le_self (by positivity)
  exact one_le_mul_of_one_le_of_one_le (by linarith only [sq_nonneg ‖x‖])
    (by linarith only [sq_nonneg ‖y‖])

theorem chart_lower {x y : Plane J} (hx : ‖x‖^2≤1) (hy : ‖y‖^2≤1) :
    ‖x-y‖^2≤‖(sphereChart x).v-(sphereChart y).v‖^2 := by
  rw [chart_chord,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (le_trans
    (mul_le_mul (show 1+‖x‖^2≤2 by linarith only [hx]) (show 1+‖y‖^2≤2 by
      linarith only [hy]) (by positivity) (by norm_num)) (by norm_num)) (sq_nonneg _)

def arcPole (x : ℝ) : Facing (Option Unit) :=
  sphereChart (WithLp.toLp 2 fun _ => x/8)

theorem arcPole_chord (x y : ℝ) :
    ‖(arcPole x).v-(arcPole y).v‖^2=256*(x-y)^2/((64+x^2)*(64+y^2)) := by
  rw [arcPole,arcPole,chart_chord]
  simp [EuclideanSpace.real_norm_sq_eq]
  field_simp
  ring

def arcPoles : Triad (Option Unit) where
  mid := arcPole 0
  edge r := arcPole (sg r)
  gap := 36/65
  pos := by norm_num
  small := by norm_num
  chord r := by cases r <;> norm_num [arcPole_chord,sg]
  ends := by norm_num [arcPole_chord,sg]

end PoleChart

section BandModel

theorem rational_wing {x : ℝ} (ha : 1/2≤x) (hb : x≤1) (r : Bool) :
    inWing arcPoles r (arcPole (sg r*x)) := by
  change 3*‖(arcPole (sg r*x)).v-(arcPole (sg r)).v‖^2+
    ‖(arcPole (sg r*x)).v-(arcPole 0).v‖^2≤‖(arcPole (sg r)).v-(arcPole 0).v‖^2
  have he : 0≤(1-x)*(2*x-1) := mul_nonneg (by linarith only [hb]) (by linarith only [ha])
  cases r <;> norm_num [arcPole_chord,sg] <;> field_simp <;> linarith only [he]

abbrev BandLetter := Option (Bool × Fin 5)

def bandStep (x : ℝ) : BandLetter → ℝ
  | none => 0
  | some (r,i) => sg r*((10+i.val+2*x)/16)

def bandAt : List BandLetter → ℝ
  | [] => 1
  | s::w => bandStep (bandAt w) s

def bands (w : List BandLetter) := arcPole (bandAt w)

def bandNote (s : BandLetter) : Option Bool := s.map Prod.fst

def bandWriter : Writer BandLetter (Option Bool) where
  start := some true
  move _ s := bandNote s

theorem band_shrink (x y : ℝ) (s : BandLetter) :
    |bandStep x s-bandStep y s|≤ |x-y|/8 := by
  rcases s with _|⟨r,i⟩
  · simp [bandStep]
    positivity
  rw [bandStep,bandStep,←mul_sub,abs_mul,sg_abs,one_mul,show (10+(i.val:ℝ)+2*x)/16-
    (10+(i.val:ℝ)+2*y)/16=(x-y)/8 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]

theorem band_range {x : ℝ} (hx : bounded x) (i : Fin 5) :
    1/2≤(10+(i.val:ℝ)+2*x)/16 ∧ (10+(i.val:ℝ)+2*x)/16≤1 := by
  have he : (i.val:ℝ)≤4 := by exact_mod_cast (show i.val≤4 by omega)
  constructor <;> linarith only [he,hx.1,hx.2,Nat.cast_nonneg (α:=ℝ) i.val]

theorem band_bound (w : List BandLetter) : bounded (bandAt w) := by
  induction w with
  | nil => norm_num [bandAt,bounded]
  | cons s w ih =>
    rcases s with _|⟨r,i⟩
    · norm_num [bandAt,bandStep,bounded]
    rw [bandAt,bandStep]
    apply abs_le.mp
    rw [abs_mul,sg_abs,one_mul,abs_of_nonneg]
    · exact (band_range ih i).2
    exact le_trans (by norm_num) (band_range ih i).1

theorem bands_on (online : Bool) : onWings online bands arcPoles := by
  refine ⟨bandWriter.atWord,fun _ => ⟨bandWriter,rfl⟩,?_⟩
  intro w
  cases w with
  | nil =>
    change inWing arcPoles true (arcPole 1)
    simpa [sg] using rational_wing (x:=1) (by norm_num) le_rfl true
  | cons s w =>
    rcases s with _|⟨r,i⟩
    · rfl
    exact rational_wing (band_range (band_bound w) i).1 (band_range (band_bound w) i).2 r

theorem bands_hit : containsTriad bands arcPoles := by
  rintro (_|r)
  · exact ⟨[none],rfl⟩
  refine ⟨[some (r,4)],?_⟩
  norm_num [bands,bandAt,bandStep,triPoint,arcPoles]

theorem bands_exact (online : Bool) (E : ℝ) :
    (bladeFits online bands (Option Bool) SignPair (SignPair × Bool) E ↔
      switchFloor (36/65)≤E) ∧
    (bladeFits online bands (Option Bool) SignPair SignPair E ↔ quoteFee (36/65)≤E) :=
  triad_frontiers bands_hit (bands_on online) E

end BandModel

section BandDensity

def outerBand (x : ℝ) := 1/2≤ |x| ∧ |x|≤1

theorem band_coverage {x : ℝ} (h : outerBand x) :
    ∃ i : Fin 5,outerBand ((16*|x|-10-i.val)/2) := by
  have hh : ∀ t : ℝ,(-1≤t ∧ t≤ -(1/2)) ∨ (1/2≤t ∧ t≤1) → outerBand t := by
    intro t ht
    rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [outerBand,abs_of_nonpos (by linarith only [hb] : t≤0)]
      constructor <;> linarith only [ha,hb]
    rw [outerBand,abs_of_nonneg (by linarith only [ha] : 0≤t)]
    exact ⟨ha,hb⟩
  have hu : 8≤16*|x| := by linarith only [h.1]
  rcases le_or_gt (16*|x|) 9 with he|ha
  · exact ⟨0,hh _ (Or.inl (by norm_num;constructor <;> linarith only [hu,he]))⟩
  rcases le_or_gt (16*|x|) 10 with he|hb
  · exact ⟨1,hh _ (Or.inl (by norm_num;constructor <;> linarith only [ha,he]))⟩
  rcases le_or_gt (16*|x|) 11 with he|hc
  · exact ⟨2,hh _ (Or.inl (by norm_num;constructor <;> linarith only [hb,he]))⟩
  rcases le_or_gt (16*|x|) 12 with he|hd
  · exact ⟨3,hh _ (Or.inl (by norm_num;constructor <;> linarith only [hc,he]))⟩
  rcases le_or_gt (16*|x|) 13 with he|hf
  · exact ⟨4,hh _ (Or.inl (by norm_num;constructor <;> linarith only [hd,he]))⟩
  rcases le_or_gt (16*|x|) 14 with he|hg
  · exact ⟨2,hh _ (Or.inr (by norm_num;constructor <;> linarith only [hf,he]))⟩
  rcases le_or_gt (16*|x|) 15 with he|hi
  · exact ⟨3,hh _ (Or.inr (by norm_num;constructor <;> linarith only [hg,he]))⟩
  exact ⟨4,hh _ (Or.inr (by norm_num;constructor <;> linarith only [hi,h.2]))⟩

theorem band_onto {x : ℝ} (h : outerBand x) :
    ∃ y s,outerBand y ∧ bandStep y s=x := by
  obtain ⟨i,hi⟩ := band_coverage h
  refine ⟨_,some (positiveTag x,i),hi,?_⟩
  rw [bandStep]
  linarith only [chart_sign x]

theorem band_dense {x : ℝ} (h : outerBand x) (n : ℕ) :
    ∃ w : List BandLetter,w.length=n ∧ |x-bandAt w|≤2/8^n := by
  induction n generalizing x with
  | zero =>
    refine ⟨[],rfl,?_⟩
    rw [bandAt,pow_zero,div_one,abs_le]
    constructor <;> linarith only [abs_le.mp h.2]
  | succ n ih =>
    obtain ⟨y,s,hy,rfl⟩ := band_onto h
    obtain ⟨w,hw,he⟩ := ih hy
    refine ⟨s::w,by rw [List.length_cons,hw],?_⟩
    rw [bandAt,pow_succ,show (2:ℝ)/(8^n*8)=2/8^n/8 by ring]
    exact (band_shrink _ _ _).trans (div_le_div_of_nonneg_right he (by norm_num))

end BandDensity

end Feedback

#print axioms Feedback.chart_chord
#print axioms Feedback.chart_upper
#print axioms Feedback.chart_lower
#print axioms Feedback.arcPole_chord
#print axioms Feedback.rational_wing
#print axioms Feedback.band_shrink
#print axioms Feedback.band_range
#print axioms Feedback.band_bound
#print axioms Feedback.bands_on
#print axioms Feedback.bands_hit
#print axioms Feedback.bands_exact
#print axioms Feedback.band_coverage
#print axioms Feedback.band_onto
#print axioms Feedback.band_dense
