import CarryGrid

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J X : Type} [Fintype J] [Fintype X] {A : Pair J}

/-- The hidden bill is independent of what is actually retained.
A setting is chosen using the retained record. A low setting costs one. -/
def spent : Signal X J → ℝ
  | .inl _ => 1
  | .inr _ => 0

def fee : Signal X J → ℝ
  | .inl _ => 0
  | .inr _ => 1

abbrev Setting (X J : Type) [Fintype X] [Fintype J] :=
  Channel (Signal X J) (Signal X J)

def Legal (A : Pair J) (G : Grid A.left X) (K : Setting X J) :=
  ∀ x r s, 0 < (mix A.right (calibrate G)).p (x,r) →
    0 < (K r).p s → spent r + fee s ≤ 1

def Blind (K : Setting X J) : Prop := ∃ c, ∀ r, K r = c

def dispatch (G : Grid A.left X) (K : Setting X J) :
    Channel (X × Signal X J) J :=
  fun z => push (K z.2) (mark G z.1)

def through (G : Grid A.left X) (K : Setting X J) : Channel J J :=
  follow (calibrate G) (dispatch G K)

def output (A : Pair J) (G : Grid A.left X) (K : Setting X J) :=
  post A (through G K)

theorem fits_identity (G : Grid A.left X) : Legal A G pureLaw := by
  intro x r s _ h
  obtain rfl := (pure_pos _ _).mp h
  cases r <;> norm_num [spent,fee]

theorem fits_fresh (G : Grid A.left X) : Legal A G (fun _ => blank G) := by
  intro x r s _ h
  obtain ⟨_,_,rfl⟩ := (push_pos _ _ _).mp h
  cases r <;> norm_num [spent,fee]

theorem identity_through {p : Law J} (G : Grid p X) (q : Law J) :
    mix q (follow (calibrate G) (fun z => push (pureLaw z.2) (mark G z.1))) = q := by
  apply test_ext
  intro f
  rw [← mix_assoc,mix_test]
  simp only [push_test,pure_test]
  exact calibrated_class G q f

theorem faithful (G : Grid A.left X) : output A G pureLaw = A := by
  unfold output post through dispatch
  rw [identity_through,identity_through]

theorem full_support_high (a : Shared A) (G : Grid A.left X) (x y : X)
    (hx : 0 < G.draw.p x) (hy : 0 < G.draw.p y) :
    0 < (mix A.right (calibrate G)).p (x,.inl y) := by
  apply post_shared a (calibrate G)
  have h := true_erasure G A.right
  change 0 < (mix A.left (calibrate G)).p (x,.inl y)
  rw [← h]
  have m : 0 < (push (mix A.right (calibrate G)) Prod.fst).p x := by
    have e : push (mix A.right (calibrate G)) Prod.fst = G.draw := by
      apply test_ext
      intro f
      rw [push_test]
      exact hidden_draw G A.right f
    rwa [e]
  obtain ⟨⟨u,r⟩,p,k⟩ := (push_pos _ _ _).mp m
  change u = x at k
  subst u
  exact (mix_pos _ _ _).mpr ⟨(x,r),p,(push_pos _ _ _).mpr
    ⟨.inl y,(push_pos _ _ _).mpr ⟨y,hy,rfl⟩,rfl⟩⟩

theorem never_low (a : Shared A) {G : Grid A.left X} {K : Setting X J}
    (ok : Legal A G K) {y : X} (hy : 0 < G.draw.p y) {s : Signal X J}
    (h : 0 < (K (.inl y)).p s) : ∃ z, s = .inl z := by
  obtain ⟨x,hx⟩ := positive_member G.draw
  have k := ok x _ _ (full_support_high a G x y hx hy) h
  cases s with
  | inl z => exact ⟨z,rfl⟩
  | inr _ => norm_num [spent,fee] at k

theorem through_test (G : Grid A.left X) (K : Setting X J) (q : Law J) (f : J → ℝ) :
    value (mix q (through G K)) f =
      value (mix q (calibrate G)) (fun z => value (K z.2) (fun s => f (mark G z.1 s))) := by
  rw [through,← mix_assoc,mix_test]
  simp only [dispatch,push_test]

theorem setting_column (a : Shared A) {G : Grid A.left X} {K : Setting X J}
    (ok : Legal A G K) {y : X} (hy : 0 < G.draw.p y) (f : J → ℝ) :
    value G.draw (fun x => value (K (.inl y)) fun s => f (mark G x s)) =
      value A.left f := by
  rw [val_comm]
  apply val_on
  intro s h
  obtain ⟨z,rfl⟩ := never_low a ok hy h
  exact (push_test G.draw (fun x => G.col x z) f).symm.trans
    (congrArg (fun r => value r f) (G.by_column z))

/-- Applying any legal setting table to the independent simulated record
preserves the left row. -/
theorem fixed_repair (a : Shared A) {G : Grid A.left X} {K : Setting X J}
    (ok : Legal A G K) : (output A G K).left = A.left := by
  apply test_ext
  intro f
  change value (mix A.left (through G K)) f = _
  rw [through_test,flat_law,val_comm]
  exact val_on _ _ fun _ h => setting_column a ok h f

/-- With a one-name retained record, every legal randomized setting
produces the same output law under the real experiment. -/
theorem erased_law (a : Shared A) {G : Grid A.left X} {K : Setting X J}
    (ok : Legal A G K) (b : Blind K) : (output A G K).right = A.left := by
  obtain ⟨c,g⟩ := b
  obtain ⟨y,h⟩ := positive_member G.draw
  apply test_ext
  intro f
  change value (mix A.right (through G K)) f = _
  rw [through_test]
  simp only [g]
  refine (hidden_draw G _ fun x => value c fun s => f (mark G x s)).trans ?_
  rw [← g (.inl y)]
  exact setting_column a ok h f

theorem output_valid (a : Shared A) (G : Grid A.left X) (K : Setting X J) :
    Certified (output A G K) A := ⟨post_shared a _,post_weaker _ _⟩

end Carry

#print axioms Carry.fits_identity
#print axioms Carry.fits_fresh
#print axioms Carry.identity_through
#print axioms Carry.faithful
#print axioms Carry.full_support_high
#print axioms Carry.never_low
#print axioms Carry.through_test
#print axioms Carry.setting_column
#print axioms Carry.fixed_repair
#print axioms Carry.erased_law
#print axioms Carry.output_valid
