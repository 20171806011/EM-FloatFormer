import CarryChannel

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

theorem test_ext {p q : Law I} (h : ∀ f, value p f = value q f) : p = q := by
  apply law_ext
  intro i
  simpa [value] using h (fun j => if j = i then (1:ℝ) else 0)

theorem val_support (p : Law I) {f g : I → ℝ} (h : ∀ i, 0 < p.p i → f i = g i) :
    value p f = value p g := by
  apply sum_congr rfl
  intro i _
  rcases (p.nn i).eq_or_lt with z|z
  · simp only [← z,zero_mul]
  · rw [h i z]

theorem val_on (p : Law I) {f : I → ℝ} (a : ℝ) (h : ∀ i, 0 < p.p i → f i = a) :
    value p f = a :=
  (val_support p (g := fun _ => a) h).trans (val_const p a)

theorem val_support_le (p : Law I) {f g : I → ℝ} (h : ∀ i, 0 < p.p i → f i ≤ g i) :
    value p f ≤ value p g := by
  apply sum_le_sum
  intro i _
  rcases (p.nn i).eq_or_lt with z|z
  · simp only [← z,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (h i z) z.le

theorem positive_member (p : Law I) : ∃ i, 0 < p.p i := by
  by_contra! h
  have q := sum_nonpos (s := univ) (fun i _ => h i)
  rw [p.total] at q
  linarith

/-- Each fixed hidden mark and each fixed high action separately gives
the same prescribed color frequencies. -/
structure Grid (p : Law J) (X : Type) [Fintype X] where
  draw : Law X
  col : X → X → J
  by_row : ∀ x, push draw (col x) = p
  by_column : ∀ y, push draw (fun x => col x y) = p

abbrev Signal (X J : Type) := Sum X J

variable {p : Law J}

theorem row_mass (G : Grid p X) (x : X) (j : J) :
    ∑ y, (if G.col x y = j then G.draw.p y else 0) = p.p j := by
  have k := congrArg (fun q => Law.p q j) (G.by_row x)
  simpa [push,mix,pureLaw,mul_ite] using k

theorem row_witness (G : Grid p X) (x y : X) (h : 0 < G.draw.p y) :
    0 < p.p (G.col x y) := by
  rw [← show (push G.draw (G.col x)).p (G.col x y) = p.p (G.col x y) from
    congrArg (fun q : Law J => q.p (G.col x y)) (G.by_row x)]
  exact (push_pos _ _ _).mpr ⟨y,h,rfl⟩

def bucket (G : Grid p X) (x : X) (j : J) (h : 0 < p.p j) : Law X where
  p y := (if G.col x y = j then G.draw.p y else 0) / p.p j
  nn y := div_nonneg (by split; exact G.draw.nn y; exact le_rfl) h.le
  total := by simp only [div_eq_mul_inv,← sum_mul,row_mass,mul_inv_cancel₀ h.ne']

def signalAt (G : Grid p X) (x : X) (j : J) : Law (Signal X J) :=
  if h : 0 < p.p j then push (bucket G x j h) Sum.inl else pureLaw (Sum.inr j)

def mark (G : Grid p X) (x : X) : Signal X J → J
  | .inl y => G.col x y
  | .inr j => j

theorem bucket_test (G : Grid p X) (x : X) (j : J) (f : Signal X J → ℝ) :
    p.p j * value (signalAt G x j) f =
      ∑ y, if G.col x y = j then G.draw.p y*f (.inl y) else 0 := by
  unfold signalAt
  split
  · rename_i h
    rw [push_test,value,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← mul_assoc]
    simp only [bucket,mul_div_cancel₀ _ h.ne',ite_mul,zero_mul]
  · rename_i h
    have z : p.p j = 0 := le_antisymm (le_of_not_gt h) (p.nn _)
    rw [z,zero_mul]
    symm
    apply sum_eq_zero
    intro y _
    split
    · rename_i e
      rcases (G.draw.nn y).eq_or_lt with k|k
      · rw [← k,zero_mul]
      exact False.elim (h (e ▸ row_witness G x y k))
    · rfl

theorem restore_flat (G : Grid p X) (x : X) (f : Signal X J → ℝ) :
    value p (fun j => value (signalAt G x j) f) = value G.draw (fun y => f (.inl y)) := by
  rw [value]
  simp only [bucket_test]
  rw [sum_comm]
  simp [value]

theorem mark_actual (G : Grid p X) {x : X} {j : J} {r : Signal X J}
    (h : 0 < (signalAt G x j).p r) : mark G x r = j := by
  unfold signalAt at h
  split at h
  · obtain ⟨y,u,rfl⟩ := (push_pos _ _ _).mp h
    change G.col x y = j
    by_contra g
    simp [bucket,g] at u
  · have v := (pure_pos _ _).mp h
    rw [← v]
    rfl

def calibrate (G : Grid p X) : Channel J (X × Signal X J) :=
  fun j => mix G.draw (fun x => push (signalAt G x j) (fun r => (x,r)))

def blank (G : Grid p X) : Law (Signal X J) := push G.draw Sum.inl

def erase (G : Grid p X) : Channel (X × Signal X J) (X × Signal X J) :=
  fun z => push (blank G) fun y => (z.1,y)

theorem hidden_draw (G : Grid p X) (q : Law J) (f : X → ℝ) :
    value (mix q (calibrate G)) (fun z => f z.1) = value G.draw f := by
  simp only [calibrate,mix_test,push_test,val_const]

theorem flat_law (G : Grid p X) (f : X × Signal X J → ℝ) :
    value (mix p (calibrate G)) f =
      value G.draw (fun x => value G.draw (fun y => f (x,.inl y))) := by
  simp only [calibrate,mix_test,push_test]
  rw [val_comm]
  exact congrArg (value _) (funext fun x => restore_flat G x (fun y => f (x,y)))

/-- Erasing to one name and privately drawing a fresh high signal realizes
exactly the left row through the same channel as the reference. -/
theorem true_erasure (G : Grid p X) (q : Law J) :
    mix (mix q (calibrate G)) (erase G) = mix p (calibrate G) := by
  apply test_ext
  intro f
  rw [mix_test,flat_law]
  simp only [erase,blank,push_test]
  exact hidden_draw G q (fun x => value G.draw fun y => f (x,.inl y))

theorem calibrated_class (G : Grid p X) (q : Law J) (f : J → ℝ) :
    value (mix q (calibrate G)) (fun z => f (mark G z.1 z.2)) = value q f := by
  simp only [calibrate,mix_test,push_test]
  apply val_support
  intro j _
  apply val_on
  intro x _
  exact val_on _ _ fun _ u => congrArg f (mark_actual G u)

end Carry

#print axioms Carry.test_ext
#print axioms Carry.val_support
#print axioms Carry.val_on
#print axioms Carry.val_support_le
#print axioms Carry.positive_member
#print axioms Carry.row_mass
#print axioms Carry.row_witness
#print axioms Carry.bucket_test
#print axioms Carry.restore_flat
#print axioms Carry.mark_actual
#print axioms Carry.hidden_draw
#print axioms Carry.flat_law
#print axioms Carry.true_erasure
#print axioms Carry.calibrated_class
