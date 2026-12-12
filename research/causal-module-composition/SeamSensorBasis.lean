import SeamSensors
import SeamChord
import SeamKnots

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X M D : Type} [Fintype X] [Fintype M]

def sensorSlope (A : Kernel I (X × Bool) D) (F : Channel Bool M) (j : Panel I X) (m : M) :=
  lineA A j * F.p false m - lineB A j * F.p true m

theorem line_increment (A : Kernel I (X × Bool) D) (F : Channel Bool M) (j : Panel I X)
    (p q : M → ℝ) :
    bitLines A F p j - bitLines A F q j = ∑ m, sensorSlope A F j m*(p m-q m) := by
  simp only [bitLines,planar_line,massDot,miss,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold sensorSlope
  ring

def trialsAt (A : Kernel I (X × Bool) D) (F : Channel Bool M) (j k : Panel I X) :=
  splitTimes (sensorSlope A F j) (sensorSlope A F k)

def pairWeight (j k : Panel I X) (t : ℝ) (i : Panel I X) :=
  (if j = i then 1-t else 0) + (if k = i then t else 0)

omit [Fintype X] in
theorem pair_nonneg (j k : Panel I X) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∀ i, 0 ≤ pairWeight j k t i := by
  intro i
  unfold pairWeight
  split <;> split <;> linarith

variable [Fintype I]

theorem pair_integrates (j k : Panel I X) (t : ℝ) (f : Panel I X → ℝ) :
    ∑ i, pairWeight j k t i * f i = chord (f j) (f k) t := by
  simp [pairWeight,add_mul,sum_add_distrib,ite_mul,chord]

theorem pair_unit (j k : Panel I X) (t : ℝ) : ∑ i, pairWeight j k t i = 1 := by
  simp [pairWeight,sum_add_distrib]

def FiniteProbes (A : Kernel I (X × Bool) D) (F : Channel Bool M) (η g e : ℝ) : Prop :=
  ∀ j k : Panel I X, ∀ t ∈ trialsAt A F j k, 0 ≤ t → t ≤ 1 →
    ∃ G r, ProbeBound A F η g e (pairWeight j k t) G r

def PureProbes (A : Kernel I (X × Bool) D) (F : Channel Bool M) (η g e : ℝ) : Prop :=
  ∀ j k : Panel I X, ∀ t ∈ trialsAt A F j k, 0 ≤ t → t ≤ 1 →
    ∃ f : M → Bool, ProbeBound A F η g e (pairWeight j k t)
      (deterministic f) (fun _ _ => repeatBit)

theorem pair_limit (A : Kernel I (X × Bool) D) (F : Channel Bool M)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (e : ℝ)
    (j k : Panel I X) {t : ℝ} (l : 0 ≤ t) (u : t ≤ 1)
    (h : ∃ G r, ProbeBound A F η g e (pairWeight j k t) G r) :
    ∃ p, Between (floorBit A F) (roofBit A F) p ∧
      chord (bitLines A F p j) (bitLines A F p k) t ≤ e := by
  obtain ⟨G,r,b,a⟩ := h
  let w := pairWeight j k t
  have idok : Offered A (deterministic id) := by
    intro y z p i x p'
    have eq : y = z := (deterministic_pos _ _ _).mp p
    subst z
    exact ⟨p',fun _ => le_rfl⟩
  have c := (panel_minimum A F G pos hi r w (pair_nonneg j k l u)).trans
      (a _ idok (fun _ _ => repeatBit))
  have ref : redraw A (deterministic id) (deterministic id) = A.p := by
    funext i
    rw [full_sensor,row_wire,after_wire]
  rw [panel_follow,panel_follow,ref] at c
  have bound : ∑ i, w i * flagGap A F e G.p i ≤ 0 := by
    rw [flag_excess]
    apply le_of_mul_le_mul_left _ pos
    unfold w at *
    linarith only [c]
  refine ⟨_,(bit_box _ _ _).mp ((bid_safe _ _ _).mp b),?_⟩
  unfold w at bound
  rw [pair_integrates,flag_diff,flag_diff] at bound
  unfold chord at *
  linarith

variable [Nonempty I]

/-- At most (|M|+2)·(|I|·(|X|+1))² fixed physical questions. The writer is given.
Each question mixes at most two hidden alternatives and asks for a fresh fair bit. -/
theorem finite_probes (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i) (F : Channel Bool M)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (e : ℝ) :
    (ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔ FiniteProbes A F η g e) ∧
    (FiniteProbes A F η g e ↔ PureProbes A F η g e) := by
  have one : ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e →
      PureProbes A F η g e :=
    fun h j k _ _ lo up => probe_simple A ok F pos hi e h _ (pair_nonneg j k lo up)
  have two : PureProbes A F η g e → FiniteProbes A F η g e := by
    intro h j k t ht l u
    obtain ⟨_,r⟩ := h j k t ht l u
    exact ⟨_,_,r⟩
  have three : FiniteProbes A F η g e →
      ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e := by
    intro h
    apply (two_exact A ok F e).mpr
    intro j k t n u
    apply knots_control (floorBit A F) (roofBit A F) (sensorSlope A F j) (sensorSlope A F k)
      (fun p => bitLines A F p j) (fun p => bitLines A F p k)
      (line_increment A F j) (line_increment A F k) e _ t n u
    intro r hr l b
    exact pair_limit A F pos hi e j k l b (h j k r hr l b)
  exact ⟨⟨two ∘ one,three⟩,⟨one ∘ three,two⟩⟩

theorem binary_duality [LinearOrder M] [Nonempty M] (A : Kernel I (X × Bool) D)
    (ok : ∀ i, A.ok i) (F : Channel Bool M) (sorted : OrderedOdds (F.p false) (F.p true))
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (e : ℝ) :
    FinitePrice A F e ↔ PureProbes A F η g e := by
  obtain ⟨x,y⟩ := finite_probes A ok F pos hi e
  exact ((finite_binary A ok F sorted e).symm.trans x).trans y

end Seam

#print axioms Seam.line_increment
#print axioms Seam.pair_nonneg
#print axioms Seam.pair_integrates
#print axioms Seam.pair_unit
#print axioms Seam.pair_limit
#print axioms Seam.finite_probes
#print axioms Seam.binary_duality
