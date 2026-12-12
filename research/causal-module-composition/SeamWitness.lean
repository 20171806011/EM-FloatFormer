import SeamBridge
import SeamPath

open Finset
open scoped Classical
noncomputable section
namespace Seam


/-- One marked outcome cannot hide the matching of a marginal worst debit to an exit. -/
theorem single_exit_unique {I J D : Type} [Fintype J] {A B : Kernel I J D}
    (prob : ∀ i j, A.p i j = B.p i j)
    (legal : ∀ i, A.ok i ↔ B.ok i) (loss : ∀ i, A.loss i = B.loss i)
    (one : ∀ i j k, 0 < A.p i j → 0 < A.p i k → j = k)
    (same : ∀ i d n, (∀ j, A.peak i j d ≤ n) ↔ ∀ j, B.peak i j d ≤ n) :
    A = B := by
  apply kernel_ext prob legal loss
  intro i j d hj
  apply le_antisymm
  · apply (same i d (B.peak i j d)).mpr _ j
    intro k
    rcases (B.nn i k).eq_or_lt with hk | hk
    · rw [B.empty i k d hk.symm]
      exact Nat.zero_le _
    rw [← prob] at hk
    rw [one i j k hj hk]
  · apply (same i d (A.peak i j d)).mp _ j
    intro k
    rcases (A.nn i k).eq_or_lt with hk | hk
    · rw [A.empty i k d hk.symm]
      exact Nat.zero_le _
    rw [one i j k hj hk]

def bitCharge (b : Bool) : ℕ := if b then 1 else 0

def errBit (a b : Bool) : ℝ := if a = b then 0 else 1

/-- The public label is the external fair q. The private stage report cannot change q. -/
def launch (aligned : Bool) (report : Bool → Bool) : Paths Unit Bool Unit Bool where
  w _ _ := 1 / 2
  nn _ _ := by norm_num
  norm _ := by norm_num [Fintype.sum_bool]
  out _ q := q
  legal _ _ := True
  pay _ q := errBit (report q) q
  use _ q _ := bitCharge (if aligned then q else !q)

/-- For q=false the target is always false. For q=true it is an independent fair bit.
A paid read reveals the bit. A skipped read must use a q-dependent constant. -/
def finish (read guess : Bool → Bool) (decode : Bool → Bool → Bool) :
    Paths Bool Unit Unit Bool where
  w _ _ := 1 / 2
  nn _ _ := by norm_num
  norm _ := by norm_num [Fintype.sum_bool]
  out _ _ := ()
  legal _ _ := True
  pay q t := errBit (if read q then decode q t else guess q) (q && t)
  use q _ _ := bitCharge (read q)

def front (a : Bool) (r : Bool → Bool) := summarize (launch a r)
def back (p g : Bool → Bool) (d : Bool → Bool → Bool) := summarize (finish p g d)

theorem front_mass (a : Bool) (r : Bool → Bool) (q : Bool) :
    (front a r).p () q = 1 / 2 := by
  simp [front,summarize,marked,launch]

theorem front_bill (a : Bool) (r : Bool → Bool) (q : Bool) :
    (front a r).peak () q () = bitCharge (if a then q else !q) := by
  have h : 0 < (front a r).p () q := by rw [front_mass];norm_num
  obtain ⟨x,_,e,he⟩ := path_witness (launch a r) () h
  change x = q at e
  subst x
  exact he

theorem front_score_same (r : Bool → Bool) : (front true r).loss () = (front false r).loss () := rfl

theorem front_bill_law (r : Bool → Bool) (f : ℕ → ℝ) :
    ∑ q, (front true r).p () q * f ((front true r).peak () q ()) =
    ∑ q, (front false r).p () q * f ((front false r).peak () q ()) := by
  simp only [Fintype.sum_bool,front_mass,front_bill]
  simp
  ring

theorem back_mass (p g : Bool → Bool) (d : Bool → Bool → Bool) (q : Bool) :
    (back p g d).p q () = 1 := by
  simpa using (back p g d).norm q

theorem back_bill (p g : Bool → Bool) (d : Bool → Bool → Bool) (q : Bool) :
    (back p g d).peak q () () = bitCharge (p q) := by
  have h : 0 < (back p g d).p q () := by rw [back_mass];norm_num
  obtain ⟨x,_,_,he⟩ := path_witness (finish p g d) () h
  exact he

theorem back_nonneg (p g : Bool → Bool) (d : Bool → Bool → Bool) (q : Bool) :
    0 ≤ (back p g d).loss q := by
  dsimp only [back,summarize]
  apply sum_nonneg
  intro t _
  exact mul_nonneg ((finish p g d).nn _ _) (by simp only [finish,errBit]; split <;> split <;> norm_num)

theorem skip_fair {p : Bool → Bool} (g : Bool → Bool) (d : Bool → Bool → Bool)
    (hp : p true = false) : (back p g d).loss true = 1 / 2 := by
  cases h : g true <;> norm_num [back,summarize,finish,Fintype.sum_bool,hp,h,errBit]

theorem front_nonneg (a : Bool) (r : Bool → Bool) : 0 ≤ (front a r).loss () := by
  dsimp only [front,summarize]
  apply sum_nonneg
  intro q _
  exact mul_nonneg ((launch a r).nn _ _) (by simp only [launch,errBit]; split <;> norm_num)

theorem front_exact (a : Bool) : (front a id).loss () = 0 := by
  simp [front,launch,summarize,errBit]

def Solves (a : Bool) (b : ℕ) (e : ℝ) : Prop :=
  ∃ r p g : Bool → Bool, ∃ d : Bool → Bool → Bool,
    (front a r ⋄ back p g d).peak () () () ≤ b ∧ (front a r ⋄ back p g d).loss () ≤ e

theorem joined_cap (a : Bool) (r p g : Bool → Bool) (d : Bool → Bool → Bool) (b : ℕ) :
    (front a r ⋄ back p g d).peak () () () ≤ b ↔
      ∀ q, bitCharge (if a then q else !q) + bitCharge (p q) ≤ b := by
  rw [peak_bound]
  norm_num [front_mass,back_mass,front_bill,back_bill]

theorem joined_loss (a : Bool) (r p g : Bool → Bool) (d : Bool → Bool → Bool) :
    (front a r ⋄ back p g d).loss () = (front a r).loss () +
      (1 / 2) * (back p g d).loss true + (1 / 2) * (back p g d).loss false := by
  change (front a r).loss () + ∑ q, (front a r).p () q * (back p g d).loss q = _
  rw [Fintype.sum_bool,front_mass,front_mass,add_assoc]

def Alone (a : Bool) (b : ℕ) (e : ℝ) : Prop :=
  ∃ r : Bool → Bool, (∀ q, (front a r).peak () q () ≤ b) ∧ (front a r).loss () ≤ e

theorem isolated_region (a : Bool) (b : ℕ) (e : ℝ) :
    Alone a b e ↔ 1 ≤ b ∧ 0 ≤ e := by
  constructor
  · rintro ⟨r,h,g⟩
    have hx := h a
    rw [front_bill] at hx
    exact ⟨by cases a <;> simpa [bitCharge] using hx, (front_nonneg a r).trans g⟩
  · rintro ⟨h,g⟩
    refine ⟨id,?_,by rw [front_exact]; exact g⟩
    intro q
    rw [front_bill]
    cases a <;> cases q <;> simp [bitCharge,h]

theorem cap_forces_skip (r p g : Bool → Bool) (d : Bool → Bool → Bool)
    (h : (front true r ⋄ back p g d).peak () () () ≤ 1) :
    1 / 4 ≤ (front true r ⋄ back p g d).loss () := by
  have hb := (joined_cap _ _ _ _ _ _).mp h true
  have hp : p true = false := by
    cases e : p true
    · rfl
    · simp [bitCharge,e] at hb
  rw [joined_loss,skip_fair g d hp]
  linarith [front_nonneg true r,back_nonneg p g d false]

theorem coupled_region (a : Bool) (b : ℕ) (e : ℝ) :
    Solves a b e ↔ 1 ≤ b ∧ 0 ≤ e ∧ (a = true → b = 1 → 1 / 4 ≤ e) := by
  constructor
  · rintro ⟨r,p,g,d,h,h₀⟩
    have hb := (joined_cap _ _ _ _ _ _).mp h a
    have hx : 1 ≤ b := by
      have h₁ : bitCharge (if a then a else !a) = 1 := by cases a <;> rfl
      rw [h₁] at hb
      omega
    refine ⟨hx,?_,?_⟩
    · rw [joined_loss] at h₀
      linarith [front_nonneg a r,back_nonneg p g d true,back_nonneg p g d false]
    · intro ha he
      subst a
      subst b
      exact (cap_forces_skip _ _ _ _ h).trans h₀
  · rintro ⟨hb,he,h⟩
    by_cases hx : a = true ∧ b = 1
    · obtain ⟨rfl,rfl⟩ := hx
      refine ⟨id,fun _ => false,fun _ => false,fun _ t => t,?_,?_⟩
      · rw [joined_cap]
        intro q
        cases q <;> decide
      · rw [joined_loss,front_exact]
        have g := h rfl rfl
        norm_num [back,summarize,finish,Fintype.sum_bool,errBit]
        linarith
    · refine ⟨id,id,fun _ => false,fun _ t => t,?_,?_⟩
      · rw [joined_cap]
        intro q
        cases a <;> cases q <;> simp [bitCharge] at * <;> omega
      · rw [joined_loss,front_exact]
        simpa [back,summarize,finish,Fintype.sum_bool,errBit] using he

theorem same_alone_strict_after_join :
    (∀ b e, Alone true b e ↔ Alone false b e) ∧
    (∀ e, Solves true 1 e ↔ 1 / 4 ≤ e) ∧ (∀ e, Solves false 1 e ↔ 0 ≤ e) := by
  refine ⟨fun b e => by rw [isolated_region,isolated_region],?_,?_⟩
  · intro e
    simp only [coupled_region,le_refl,true_implies,true_and]
    exact ⟨And.right,fun h => ⟨by linarith,h⟩⟩
  · intro e
    simp [coupled_region]

end Seam

#print axioms Seam.single_exit_unique
#print axioms Seam.front_mass
#print axioms Seam.front_bill
#print axioms Seam.front_score_same
#print axioms Seam.front_bill_law
#print axioms Seam.back_mass
#print axioms Seam.back_bill
#print axioms Seam.back_nonneg
#print axioms Seam.skip_fair
#print axioms Seam.front_nonneg
#print axioms Seam.front_exact
#print axioms Seam.joined_cap
#print axioms Seam.joined_loss
#print axioms Seam.isolated_region
#print axioms Seam.cap_forces_skip
#print axioms Seam.coupled_region
#print axioms Seam.same_alone_strict_after_join
