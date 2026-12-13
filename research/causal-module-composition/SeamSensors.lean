import SeamPanel
import SeamActive

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {I X M D : Type} [Fintype X] [Fintype M]

def crossover (A : Kernel I (X × Bool) D) (η g : ℝ) (j : Panel I X) (z : X × Bool) : ℝ :=
  η + if z ∈ badSet A j then g else 0

/-- One new independent fair target. A reader sees only the code, the selected sensor,
and its receipt. The hidden mixture index j is not disclosed. -/
def sensorLoss (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    (η g : ℝ) (r : M → Bool → Reader) (j : Panel I X) : ℝ :=
  ∑ z : X × Bool, ∑ m, grouped A F j.1 z.1 m * G.p m z.2 *
    bitLoss (crossover A η g j z) (r m z.2)

theorem sensor_follow (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    (η g : ℝ) (j : Panel I X) :
    sensorLoss A F G η g (fun _ _ => repeatBit) j =
      η + g * event (redraw A F G j.1) (badSet A j) := by
  have eq (z : X × Bool) :
      (∑ m, grouped A F j.1 z.1 m * G.p m z.2 *
        bitLoss (crossover A η g j z) repeatBit) =
      η * redraw A F G j.1 z + g * (if z ∈ badSet A j then redraw A F G j.1 z else 0) := by
    rw [bit_exact,← sum_mul]
    change delivered A F G.p j.1 z * _ = _
    rw [delivered_redraw,crossover]
    split <;> ring
  simp only [sensorLoss,eq,sum_add_distrib,← mul_sum,redraw_norm,mul_one,event,← sum_filter]
  simp

theorem sensor_minimum (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (r : M → Bool → Reader) (j : Panel I X) :
    sensorLoss A F G η g (fun _ _ => repeatBit) j ≤ sensorLoss A F G η g r j := by
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (grouped_nn _ _ _ _ _) (G.nn _ _))
  rw [bit_exact]
  apply bit_lower
  unfold crossover
  split <;> linarith

theorem full_sensor (A : Kernel I (X × Bool) D) (B : Channel Bool Bool) (i : I) :
    redraw A (deterministic id) B i = (A ⋄ rowOnly X D B).p i := by
  rw [← redraw_eq,← row_mix,row_wire,before_wire]

variable [Fintype I]

def panelRisk (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    (η g : ℝ) (r : M → Bool → Reader) (w : Panel I X → ℝ) :=
  ∑ j, w j * sensorLoss A F G η g r j

theorem panel_follow (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    (η g : ℝ) (w : Panel I X → ℝ) :
    panelRisk A F G η g (fun _ _ => repeatBit) w =
      (∑ j, w j)*η + g * weightedLoss (flagWeights A w) (redraw A F G) := by
  simp only [panelRisk,sensor_follow,flag_sum,mul_add,sum_add_distrib,mul_sum,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem panel_minimum (A : Kernel I (X × Bool) D) (F : Channel Bool M) (G : Channel M Bool)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (r : M → Bool → Reader)
    (w : Panel I X → ℝ) (nn : ∀ j, 0 ≤ w j) :
    panelRisk A F G η g (fun _ _ => repeatBit) w ≤ panelRisk A F G η g r w :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sensor_minimum _ _ _ pos hi _ _) (nn j)

def ProbeBound (A : Kernel I (X × Bool) D) (F : Channel Bool M) (η g e : ℝ)
    (w : Panel I X → ℝ) (G : Channel M Bool) (r : M → Bool → Reader) : Prop :=
  BidOK A F G ∧ ∀ B : Channel Bool Bool, Offered A B → ∀ d : Bool → Bool → Reader,
    panelRisk A F G η g r w ≤
      panelRisk A (deterministic id) B η g d w + g * ((∑ j, w j)*e)

def SensorTasks (A : Kernel I (X × Bool) D) (F : Channel Bool M) (η g e : ℝ) : Prop :=
  ∀ w : Panel I X → ℝ, (∀ j, 0 ≤ w j) → ∃ G r, ProbeBound A F η g e w G r

def SimpleTasks (A : Kernel I (X × Bool) D) (F : Channel Bool M) (η g e : ℝ) : Prop :=
  ∀ w : Panel I X → ℝ, (∀ j, 0 ≤ w j) → ∃ f : M → Bool,
    ProbeBound A F η g e w (deterministic f) (fun _ _ => repeatBit)

theorem probe_simple (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i) (F : Channel Bool M)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (e : ℝ)
    (h : ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e) :
    SimpleTasks A F η g e := by
  intro w nn
  obtain ⟨f,bid,z⟩ := (pure_bayes A ok F e).mp h _ (flag_nonneg A w nn)
  refine ⟨f,bid,?_⟩
  intro B hb d
  apply le_trans _ (add_le_add_left (panel_minimum A (deterministic id) B pos hi d w nn) _)
  rw [panel_follow,panel_follow,show redraw A (deterministic id) B =
    (A ⋄ rowOnly X D B).p from funext (full_sensor A B)]
  have m := z B hb
  rw [flag_total] at m
  linarith only [mul_le_mul_of_nonneg_left m pos.le]

theorem probe_random (A : Kernel I (X × Bool) D) (F : Channel Bool M) (η g e : ℝ)
    (h : SimpleTasks A F η g e) : SensorTasks A F η g e := by
  intro w nn
  obtain ⟨f,g⟩ := h w nn
  exact ⟨_,_,g⟩

theorem probe_complete (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i) (F : Channel Bool M)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (e : ℝ) (test : SensorTasks A F η g e) :
    ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e := by
  apply (panel_exact A ok F e).mpr
  intro w nn
  obtain ⟨G,r,hg,z⟩ := test w nn
  have idok : Offered A (deterministic id) := by
    intro t u p i x p'
    have eq : t = u := (deterministic_pos _ _ _).mp p
    subst u
    exact ⟨p',fun _ => le_rfl⟩
  have c := (panel_minimum A F G pos hi r w nn).trans (z _ idok (fun _ _ => repeatBit))
  have ref : redraw A (deterministic id) (deterministic id) = A.p := by
    funext i
    rw [full_sensor,row_wire,after_wire]
  rw [panel_follow,panel_follow,ref] at c
  refine ⟨G,(bid_safe _ _ _).mp hg,?_⟩
  rw [flag_excess]
  apply le_of_mul_le_mul_left _ pos
  linarith only [c]

/-- A fixed pair of noise levels and one binary choice per task suffice. Mixtures of the
hidden entry and threshold are known at design time, the realized pair is not observed. -/
theorem sensors_exact (A : Kernel I (X × Bool) D) (ok : ∀ i, A.ok i) (F : Channel Bool M)
    {η g : ℝ} (pos : 0 < g) (hi : η+g ≤ 1/2) (e : ℝ) :
    (ContextMargin (freeGate X Bool D) (decoded A F Set.univ) {A} e ↔ SensorTasks A F η g e) ∧
    (SensorTasks A F η g e ↔ SimpleTasks A F η g e) := by
  have a := probe_simple A ok F pos hi e
  have b := probe_random A F η g e
  have c := probe_complete A ok F pos hi e
  exact ⟨⟨b ∘ a,c⟩,⟨a ∘ c,b⟩⟩

end Seam

#print axioms Seam.sensor_follow
#print axioms Seam.sensor_minimum
#print axioms Seam.full_sensor
#print axioms Seam.panel_follow
#print axioms Seam.panel_minimum
#print axioms Seam.probe_simple
#print axioms Seam.probe_random
#print axioms Seam.probe_complete
#print axioms Seam.sensors_exact
