import SeamContext

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I J K D : Type} [Fintype J] [Fintype K]

def variation (p q : J → ℝ) : ℝ := ∑ j, max (p j - q j) 0

def event (p : J → ℝ) (s : Finset J) : ℝ := ∑ j ∈ s, p j

def plusSet (p q : J → ℝ) : Finset J := univ.filter fun j => q j < p j

theorem variation_pos (p q : J → ℝ) : 0 ≤ variation p q :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem variation_same (p : J → ℝ) : variation p p = 0 := by simp [variation]

theorem variation_event (p q : J → ℝ) :
    variation p q = event p (plusSet p q) - event q (plusSet p q) := by
  unfold event plusSet
  rw [← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : q j < p j
  · rw [ite_eq_left h,max_eq_left (sub_nonneg.mpr h.le)]
  · rw [ite_eq_right h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem test_le_variation (p q f : J → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    ∑ j, p j * f j - ∑ j, q j * f j ≤ variation p q := by
  rw [← sum_sub_distrib]
  unfold variation
  apply sum_le_sum
  intro j _
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ 0) (hf j).1).trans
    (mul_le_of_le_one_right (le_max_right _ _) (hf j).2)

theorem event_le_variation (p q : J → ℝ) (s : Finset J) :
    event p s - event q s ≤ variation p q := by
  have h := test_le_variation p q (fun j => if j ∈ s then 1 else 0)
    (fun _ => by split <;> norm_num)
  simpa [mul_ite,← sum_filter,event] using h

theorem variation_triangle (p q r : J → ℝ) :
    variation p r ≤ variation p q + variation q r := by
  rw [variation_event p r]
  linarith [event_le_variation p q (plusSet p r),event_le_variation q r (plusSet p r)]

theorem event_serial (A : Kernel I J D) (C : Kernel J K D) (i : I) (s : Finset K) :
    event ((A ⋄ C).p i) s = ∑ j, A.p i j * event (C.p j) s := by
  simp only [event,serial,mul_sum]
  rw [sum_comm]

omit [Fintype J] in
theorem event_range (C : Kernel J K D) (j : J) (s : Finset K) :
    0 ≤ event (C.p j) s ∧ event (C.p j) s ≤ 1 := by
  constructor
  · exact sum_nonneg fun k _ => C.nn j k
  · rw [← C.norm j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => C.nn j k

theorem variation_contract (A B : Kernel I J D) (C : Kernel J K D) (i : I) :
    variation ((A ⋄ C).p i) ((B ⋄ C).p i) ≤ variation (A.p i) (B.p i) := by
  rw [variation_event,event_serial,event_serial]
  exact test_le_variation _ _ _ (fun j => event_range C j _)

def Margin (A B : Kernel I J D) (e : ℝ) : Prop :=
  ∀ i, B.ok i → A.ok i ∧ A.loss i + variation (A.p i) (B.p i) ≤ B.loss i + e ∧
    ∀ j, 0 < A.p i j → 0 < B.p i j ∧ ∀ d, A.peak i j d ≤ B.peak i j d

def NoLoss (C : Kernel J K D) : Prop := ∀ j, C.loss j = 0

theorem margin_refl (A : Kernel I J D) : Margin A A 0 := by
  intro i hi
  exact ⟨hi,by rw [variation_same],fun _ hj => ⟨hj,fun _ => le_rfl⟩⟩

theorem margin_trans {A B C : Kernel I J D} {e f : ℝ} (g : Margin A B e) (h : Margin B C f) :
    Margin A C (e+f) := by
  intro i hi
  obtain ⟨hb,hv,hs⟩ := h i hi
  obtain ⟨ha,gv,gs⟩ := g i hb
  refine ⟨ha,by linarith [variation_triangle (A.p i) (B.p i) (C.p i)],?_⟩
  intro j hj
  obtain ⟨h₁,c₁⟩ := gs j hj
  obtain ⟨h₂,c₂⟩ := hs j h₁
  exact ⟨h₂,fun d => (c₁ d).trans (c₂ d)⟩

theorem suffix_noloss (A : Kernel I J D) {C : Kernel J K D} (h : NoLoss C) (i : I) :
    (A ⋄ C).loss i = A.loss i := by
  simp [serial,h _]

theorem margin_serial {A B : Kernel I J D} {C : Kernel J K D} {e : ℝ}
    (g : Margin A B e) (h : NoLoss C) : Margin (A ⋄ C) (B ⋄ C) e := by
  rintro i ⟨hb,hc⟩
  obtain ⟨ha,gv,gs⟩ := g i hb
  refine ⟨⟨ha,fun j hj => hc j (gs j hj).1⟩,?_,?_⟩
  · rw [suffix_noloss A h,suffix_noloss B h]
    exact (add_le_add (le_refl _) (variation_contract A B C i)).trans gv
  · intro k hk
    obtain ⟨j,hj,h₀⟩ := (serial_pos _ _ _ _).mp hk
    refine ⟨(serial_pos _ _ _ _).mpr ⟨j,(gs j hj).1,h₀⟩,?_⟩
    intro d
    apply (peak_bound _ _ _ _ _ _).mpr
    intro l hl h₁
    exact (Nat.add_le_add_right ((gs l hl).2 d) _).trans (peak_via B C d (gs l hl).1 h₁)

structure Challenge (I J D : Type) where
  start : I → Prop
  valid : I → J → Prop
  budget : I → Finset J → ℝ
  tariff : I → J → D → ℕ
  cap : D → ℕ

def Under (A : Kernel I J D) (u : Challenge I J D) (e : ℝ) : Prop :=
  ∀ i, u.start i → A.ok i ∧
    (∀ s, A.loss i + event (A.p i) s ≤ u.budget i s + e) ∧
    ∀ j, 0 < A.p i j → u.valid i j ∧
      ∀ d, A.peak i j d + u.tariff i j d ≤ u.cap d

def Fits (S : Set (Kernel I J D)) (u : Challenge I J D) (e : ℝ) : Prop :=
  ∃ a ∈ S, Under a u e

theorem margin_sound {A B : Kernel I J D} {u : Challenge I J D} {e : ℝ}
    (g : Margin A B e) (h : Under B u 0) : Under A u e := by
  intro i hi
  obtain ⟨hb,hv,hs⟩ := h i hi
  obtain ⟨ha,gv,gs⟩ := g i hb
  refine ⟨ha,?_,?_⟩
  · intro s
    linarith [event_le_variation (A.p i) (B.p i) s,hv s]
  · intro j hj
    obtain ⟨h₁,h₂⟩ := gs j hj
    exact ⟨(hs j h₁).1,fun d => (Nat.add_le_add_right (h₂ d) _).trans ((hs j h₁).2 d)⟩

def Approx (H : Gate J D) (S T : Set (Kernel I J D)) (e : ℝ) : Prop :=
  ∀ t ∈ T, ∃ s ∈ S, ∃ h ∈ H.allow, Margin (s ⋄ h) t e

def ContextMargin (H : Gate J D) (S T : Set (Kernel I J D)) (e : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z] (U : Set (Kernel J Z D)), Accepts H U →
    (∀ u ∈ U, NoLoss u) → ∀ v : Challenge I Z D, Fits (splice T U) v 0 → Fits (splice S U) v e

theorem approx_sound {H : Gate J D} {S T : Set (Kernel I J D)} {e : ℝ}
    (h : Approx H S T e) : ContextMargin H S T e := by
  rintro _ _ U hu hz v ⟨_,⟨t,ht,u,h₀,rfl⟩,g⟩
  obtain ⟨s,hs,k,hk,h₁⟩ := h t ht
  refine ⟨_,⟨s,hs,_,hu k hk u h₀,rfl⟩,?_⟩
  rw [← serial_assoc]
  exact margin_sound (margin_serial h₁ (hz u h₀)) g

theorem approx_trans {H : Gate J D} (hz : ∀ u ∈ H.allow, NoLoss u)
    {S T U : Set (Kernel I J D)} {e f : ℝ} (h : Approx H S T e) (g : Approx H T U f) :
    Approx H S U (e+f) := by
  intro u hu
  obtain ⟨t,ht,b,hb,h₀⟩ := g u hu
  obtain ⟨s,hs,a,ha,h₁⟩ := h t ht
  refine ⟨s,hs,a ⋄ b,H.compose a ha b hb,?_⟩
  rw [← serial_assoc]
  exact margin_trans (margin_serial h₁ (hz b hb)) h₀

variable [Fintype I]

def challengeFor (B : Kernel I J D) : Challenge I J D where
  start := B.ok
  valid i j := 0 < B.p i j
  budget i s := B.loss i + event (B.p i) s
  tariff i j d := ceiling B d - B.peak i j d
  cap := ceiling B

theorem under_self (B : Kernel I J D) : Under B (challengeFor B) 0 := by
  intro i hi
  refine ⟨hi,fun s => by simp [challengeFor],?_⟩
  exact fun j hj => ⟨hj,fun d => (Nat.add_sub_cancel' (ceiling_leaves_room B i j d)).le⟩

theorem challenge_iff (A B : Kernel I J D) (e : ℝ) :
    Under A (challengeFor B) e ↔ Margin A B e := by
  constructor
  · intro g i hi
    obtain ⟨ha,hv,hs⟩ := g i hi
    refine ⟨ha,?_,?_⟩
    · rw [variation_event]
      have h := hv (plusSet (A.p i) (B.p i))
      simp only [challengeFor] at h
      linarith
    · intro j hj
      obtain ⟨p,c⟩ := hs j hj
      refine ⟨p,?_⟩
      intro d
      have hd : A.peak i j d + (ceiling B d - B.peak i j d) ≤ ceiling B d := c d
      have hle := ceiling_leaves_room B i j d
      omega
  · exact fun h => margin_sound h (under_self B)

/-- Quantitative completeness does not mix controllers. Every event has an upper
threshold, with the same additive tolerance. A hard condition is never relaxed. -/
theorem margin_iff (H : Gate J D) (hz : ∀ u ∈ H.allow, NoLoss u)
    (S T : Set (Kernel I J D)) (e : ℝ) : ContextMargin H S T e ↔ Approx H S T e := by
  refine ⟨?_,approx_sound⟩
  intro h t ht
  have h₀ : Fits (splice T H.allow) (challengeFor t) 0 :=
    ⟨t,⟨t,ht,_,H.unit,after_wire _⟩,under_self t⟩
  obtain ⟨_,⟨s,hs,k,hk,rfl⟩,g⟩ := h J H.allow (accepts_own H) hz _ h₀
  exact ⟨s,hs,k,hk,(challenge_iff _ _ _).mp g⟩

end Seam

#print axioms Seam.variation_pos
#print axioms Seam.variation_same
#print axioms Seam.variation_event
#print axioms Seam.test_le_variation
#print axioms Seam.event_le_variation
#print axioms Seam.variation_triangle
#print axioms Seam.event_serial
#print axioms Seam.event_range
#print axioms Seam.variation_contract
#print axioms Seam.margin_refl
#print axioms Seam.margin_trans
#print axioms Seam.suffix_noloss
#print axioms Seam.margin_serial
#print axioms Seam.margin_sound
#print axioms Seam.approx_sound
#print axioms Seam.approx_trans
#print axioms Seam.under_self
#print axioms Seam.challenge_iff
#print axioms Seam.margin_iff
