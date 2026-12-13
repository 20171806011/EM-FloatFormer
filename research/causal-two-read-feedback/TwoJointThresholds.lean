import TwoSeamTangent

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section ScalarBands

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}
variable {a y : ℕ → ℝ}

def stripTest (n : ℕ) (a y : ℕ → ℝ) (δ : ℝ) :=
  (∀ i,i≤n → |y i|≤a i*δ+δ^2) ∧
  (∀ i,i≤n → ∀ j,j≤n → |a j*y i-a i*y j|≤(a i+a j)*δ^2)

theorem strip_necessity (ha : ∀ i,i≤n → 0≤a i)
    (ht : |t|≤δ) (h : ∀ i,i≤n → |y i-a i*t|≤δ^2) :
    stripTest n a y δ := by
  constructor
  · intro i hi
    have hh := mul_le_mul_of_nonneg_left ht (ha i hi)
    conv_lhs at hh => rw [←abs_of_nonneg (ha i hi),←abs_mul]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp (h i hi)]
  intro i hi j hj
  have h₁ := mul_le_mul_of_nonneg_left (h i hi) (ha j hj)
  have h₂ := mul_le_mul_of_nonneg_left (h j hj) (ha i hi)
  conv_lhs at h₁ => rw [←abs_of_nonneg (ha j hj),←abs_mul]
  conv_lhs at h₂ => rw [←abs_of_nonneg (ha i hi),←abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

def lowerStrips (n : ℕ) (a y : ℕ → ℝ) (δ : ℝ) :=
  insert (-δ) (((Finset.range (n+1)).filter fun i => 0<a i).image fun i => (y i-δ^2)/a i)

theorem lower_strip_member {x : ℝ} :
    x∈lowerStrips n a y δ ↔ x= -δ ∨ ∃ i,i≤n ∧ 0<a i ∧ (y i-δ^2)/a i=x := by
  simp only [lowerStrips,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,
    Finset.mem_range,Nat.lt_succ_iff,and_assoc]

end ScalarBands

section BandSolve

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}
variable {a y : ℕ → ℝ}

theorem strip_solution (hd : 0≤δ) (ha : ∀ i,i≤n → 0≤a i)
    (h : stripTest n a y δ) :
    ∃ t,|t|≤δ ∧ ∀ i,i≤n → |y i-a i*t|≤δ^2 := by
  have h₀ : -δ∈lowerStrips n a y δ := lower_strip_member.mpr (Or.inl rfl)
  let t := (lowerStrips n a y δ).max' ⟨_,h₀⟩
  have ht : t∈lowerStrips n a y δ := Finset.max'_mem _ _
  have hl : -δ≤t := Finset.le_max' _ _ h₀
  refine ⟨t,abs_le.mpr ⟨hl,?_⟩,fun i hi => abs_le.mpr ⟨?_,?_⟩⟩
  · rcases lower_strip_member.mp ht with he|⟨j,hj,hp,he⟩
    · linarith only [he,hd]
    rw [←he,div_le_iff₀ hp]
    linarith only [(abs_le.mp (h.1 j hj)).2]
  · rcases lower_strip_member.mp ht with he|⟨j,hj,hp,he⟩
    · rw [he]
      linarith only [(abs_le.mp (h.1 i hi)).1]
    rw [←he]
    apply (mul_le_mul_iff_right₀ hp).mp
    field_simp
    linarith only [(abs_le.mp (h.2 i hi j hj)).1]
  rcases (ha i hi).eq_or_lt with he|he
  · have hh := (abs_le.mp (h.1 i hi)).2
    rw [←he] at hh ⊢
    linarith only [hh]
  have hf : (y i-δ^2)/a i≤t := Finset.le_max' _ _
    (lower_strip_member.mpr (Or.inr ⟨i,hi,he,rfl⟩))
  linarith only [(div_le_iff₀ he).mp hf]

def weightBand (n i : ℕ) := tension true n i/n
def invertWave (e : ℕ → ℝ) (i : ℕ) := -alternating (e i) i

theorem wave_strip (e : ℕ → ℝ) (n i : ℕ) (t : ℝ) :
    |e i-wallWave n t i|=|invertWave e i-weightBand n i*t| := by
  have hv : (-1:ℝ)^i*(-1:ℝ)^i=1 := by rw [←mul_pow];norm_num
  have he : invertWave e i-weightBand n i*t=
      -alternating (e i-wallWave n t i) i := by
    unfold invertWave weightBand wallWave alternating
    linarith only [congrArg (fun x : ℝ => x*(tension true n i/n)*t) hv]
  rw [he,abs_neg,alternating_size]

theorem strip_exact (hd : 0≤δ) :
    oddShape n e δ ↔ stripTest n (weightBand n) (invertWave e) δ := by
  have ha (i : ℕ) (hi : i≤n) : 0≤weightBand n i :=
    div_nonneg (tension_band true hi).1 (by positivity)
  constructor
  · rintro ⟨t,ht,he⟩
    exact strip_necessity ha ht fun i hi => (wave_strip _ _ _ _).symm.trans_le (he i hi)
  intro h
  obtain ⟨t,ht,hh⟩ := strip_solution hd ha h
  exact ⟨t,ht,fun i hi => (wave_strip _ _ _ _).trans_le (hh i hi)⟩

end BandSolve

section FiniteSchedule

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

def jointTest (n : ℕ) (e : ℕ → ℝ) (δ : ℝ) :=
  if n%2=0 then evenShape n e δ else stripTest n (weightBand n) (invertWave e) δ

theorem joint_test (hd : 0≤δ) : wallShape n e δ ↔ jointTest n e δ := by
  unfold wallShape jointTest
  split
  · rfl
  exact strip_exact hd

def scheduleCuts (z : ℕ → ℝ) (n : ℕ) :=
  ((((Finset.range (n+1)).image z).erase 0).erase 1)

theorem schedule_subset (h : orderWalls G z n) : scheduleCuts z n⊆G := by
  intro x hx
  obtain ⟨h₁,hy⟩ := Finset.mem_erase.mp hx
  obtain ⟨h₀,hz⟩ := Finset.mem_erase.mp hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact ((h.2.2.1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).resolve_left h₀).resolve_left h₁

theorem schedule_reuse {F : Finset ℝ} (h : orderWalls G z n) (hf : scheduleCuts z n⊆F) :
    orderWalls F z n := by
  refine ⟨h.1,h.2.1,fun i hi => ?_,h.2.2.2⟩
  by_cases h₀ : z i=0
  · exact Or.inl h₀
  by_cases h₁ : z i=1
  · exact Or.inr (Or.inl h₁)
  exact Or.inr (Or.inr (hf (Finset.mem_erase.mpr ⟨h₁,Finset.mem_erase.mpr ⟨h₀,
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩⟩⟩)))

def jointSchedule (f : ℝ → ℝ) (n m : ℕ) (δ : ℝ) :=
  ∃ z,orderWalls (wallGrid m) z n ∧ (partialOrbit (scheduleCuts z n) m).card+1≤m ∧
    jointTest n (wallShift (unitLine f) z n) δ

theorem joint_schedule {m : ℕ} (hd : 0≤δ) :
    seamCorridor true f n m δ ↔ jointSchedule f n m δ := by
  constructor
  · rintro ⟨G,hg,hr,z,hz,hs⟩
    have hh := schedule_subset hz
    exact ⟨z,schedule_reuse hz (hh.trans (wall_grid hg hr)),
      (Nat.add_le_add_right (Finset.card_le_card (partial_bound hg (hr.2 rfl) hh)) 1).trans hr.1,
      (joint_test hd).mp hs⟩
  rintro ⟨z,hz,hm,hs⟩
  have he := schedule_subset hz
  have hg : CutsIn (scheduleCuts z n) := fun x hx => wall_grid_in m x (he hx)
  exact ⟨_,partial_in m (scheduleCuts z n),⟨hm,fun _ => partial_closed hm⟩,
    z,schedule_reuse hz (partial_contains hg m),(joint_test hd).mpr hs⟩

end FiniteSchedule

section ScheduleLaw

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}
variable {J : Type} [Fintype J]
variable {H : Type} [Fintype H]
variable {I M K L : Type}

variable {W : Action → Fog J H} {b : I → Bool} {online : Bool} {m : ℕ}
variable [Fintype M] [Fintype K] [Fintype L]

def tubeCost (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :=
  dialPrice f (floorCost true n+a)

theorem schedule_needed (hw : linearAxis W f) (hb : Function.Surjective b)
    (hn : 2≤n) (hk : Fintype.card K=n+1) (hd : δ∈Set.Icc (0:ℝ) 1)
    (hs : δ≤stepSize n/25)
    (ht : fogFits true (W ∘ axisAt b) M K L
      (tubeCost f n (δ^2/(16*n*denom true n)))) :
    jointSchedule f n (Fintype.card M) δ := by
  have hh : localRange n (δ/4) :=
    ⟨hn,⟨by linarith only [hd.1],by linarith only [hd.2]⟩,by linarith only [hs]⟩
  have he : tubeCost f n (δ^2/(16*n*denom true n))=dialPrice f (nearFloor n (δ/4)) := by
    unfold tubeCost nearFloor
    congr 2
    ring
  rw [he] at ht
  have hv := corridor_required hw hb hh hk ht
  rw [show 4*(δ/4)=δ by ring] at hv
  exact (joint_schedule hd.1).mp hv

theorem schedule_suff (hw : linearAxis W f) (b : I → Bool)
    (hn : 0<n) (hk : n+1≤Fintype.card K) (hl : 2*(n+1)≤Fintype.card L)
    (hd : δ∈Set.Icc (0:ℝ) 1) (hs : jointSchedule f n (Fintype.card M) δ) :
    fogFits true (W ∘ axisAt b) M K L (tubeCost f n (11*δ^2)) :=
  corridor_compiler hw b hn hd hk hl ((joint_schedule hd.1).mpr hs)

end ScheduleLaw

section LowSchedule

variable {n i k : ℕ} {e u q z : ℕ → ℝ} {f : ℝ → ℝ} {t σ δ C : ℝ} {G : Finset ℝ}

theorem joint_two (h₀ : e 0=0) (h₂ : e 2=0) (hd : 0≤δ) :
    jointTest 2 e δ ↔ |e 1|≤δ := by
  rw [jointTest,ite_eq_left (by decide)]
  refine ⟨fun h => h.1 1 (by decide),fun he => ?_⟩
  refine ⟨fun i hi => ?_,fun i hi hz => ?_,fun i hi hz => ?_⟩
  · interval_cases i <;> simp [h₀,h₂,hd,he]
  · rcases show i=0 ∨ i=2 by omega with rfl|rfl <;> simp [h₀,h₂,sq_nonneg]
  omega

set_option maxHeartbeats 600000 in
theorem joint_three (h₀ : e 0=0) (h₃ : e 3=0) :
    jointTest 3 e δ ↔ |e 1|≤2/3*δ+δ^2 ∧ |e 2|≤2/3*δ+δ^2 ∧ |e 1+e 2|≤2*δ^2 := by
  rw [jointTest,ite_eq_right (by decide)]
  constructor
  · intro h
    have h₁ := h.1 1 (by decide)
    have h₂ := h.1 2 (by decide)
    have h₄ := h.2 1 (by decide) 2 (by decide)
    norm_num [weightBand,tension,invertWave,alternating] at h₁ h₂ h₄
    refine ⟨h₁,h₂,?_⟩
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h₄]
  rintro ⟨h₁,h₂,h₄⟩
  constructor
  · intro i hi
    interval_cases i <;> norm_num [weightBand,tension,invertWave,alternating,h₀,h₃] <;>
      linarith only [h₁,h₂,sq_nonneg δ]
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    norm_num [weightBand,tension,invertWave,alternating,h₀,h₃] <;>
    try (apply abs_le.mpr;constructor <;> linarith only [abs_le.mp h₄,sq_nonneg δ])
  all_goals linarith only [sq_nonneg δ]


def twinMove (a b : ℝ) (i : ℕ) := if i=1 then a else if i=2 then b else 0

theorem direction_gap (ht : 0<t) (hu : t<1/4) :
    jointTest 3 (twinMove t (-t)) (2*t) ∧ ¬jointTest 3 (twinMove t t) (2*t) ∧
    ∀ i,|twinMove t t i|=|twinMove t (-t) i| := by
  have hh (s : ℝ) := joint_three (e:=twinMove t s) (δ:=2*t) (by simp [twinMove])
    (by simp [twinMove])
  rw [hh,hh]
  constructor
  · norm_num [twinMove,abs_of_pos ht]
    constructor <;> nlinarith only [ht,sq_nonneg t]
  constructor
  · intro he
    have hv := (abs_le.mp he.2.2).2
    norm_num [twinMove] at hv
    nlinarith only [ht,hu,hv]
  intro i
  unfold twinMove
  split_ifs <;> simp

end LowSchedule

end Feedback

#print axioms Feedback.strip_necessity
#print axioms Feedback.lower_strip_member
#print axioms Feedback.strip_solution
#print axioms Feedback.wave_strip
#print axioms Feedback.strip_exact
#print axioms Feedback.joint_test
#print axioms Feedback.schedule_subset
#print axioms Feedback.schedule_reuse
#print axioms Feedback.joint_schedule
#print axioms Feedback.schedule_needed
#print axioms Feedback.schedule_suff
#print axioms Feedback.joint_two
#print axioms Feedback.joint_three
#print axioms Feedback.direction_gap
