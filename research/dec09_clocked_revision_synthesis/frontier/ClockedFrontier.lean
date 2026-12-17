import Std
namespace ClockedFrontier

def sameRate (f F L f' F' L' : Int) : Prop :=
    (f-L)*F'=(f'-L')*F

theorem single_ref_alias : sameRate 100 1000 0 100 1200 (-20) ∧
    sameRate 200 1000 0 220 1200 (-20) ∧
    ¬sameRate 300 1000 0 300 1200 (-20) := by
  unfold sameRate
  decide

/-- Two distinct known reference frequencies, expressed on a common integer
denominator, determine a unique affine scale and offset. -/
theorem two_ref_affine_lock (a b den F L F' L' : Int) (hsep : a≠b) (hden : den≠0)
    (ha : a*F+den*L=a*F'+den*L') (hb : b*F+den*L=b*F'+den*L') :
    F=F' ∧ L=L' := by
  have hs : (a-b)*F=(a-b)*F' := by
    rw [Int.sub_mul,Int.sub_mul]
    omega
  have hz : (a-b)*(F-F')=0 := by rw [Int.mul_sub,hs]; omega
  have hz' := Int.mul_eq_zero.mp hz
  have hf : F=F' := by
    rcases hz' with d|d
    · exact False.elim (hsep (by omega))
    · omega
  rw [hf] at ha
  have z : den*(L-L')=0 := by rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp z with h|h
  · contradiction
  · exact ⟨hf,by omega⟩

/-- Moving only the lower calibration reference up decreases the normalized
interpolation ratio when the target remains between the references. -/
theorem lower_ref_increase (a a' b t : Int) (h : a≤a') (ht : t≤b) :
    (t-a')*(b-a) ≤ (t-a)*(b-a') := by
  have eq : (t-a)*(b-a')-(t-a')*(b-a) = (a'-a)*(b-t) := by
    simp only [Int.sub_mul,Int.mul_sub]
    rw [Int.mul_comm t a', Int.mul_comm t a, Int.mul_comm a a']
    omega
  have non : 0 ≤ (a'-a)*(b-t) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- The same decrease for moving just the upper reference up. -/
theorem upper_ref_increase (a b b' t : Int) (h : b≤b') (ht : a≤t) :
    (t-a)*(b-a) ≤ (t-a)*(b'-a) :=
  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

/-- Moving just the target reading up increases the normalized ratio. -/
theorem target_read_increase (a b t t' : Int) (h : t≤t') (hab : a≤b) :
    (t-a)*(b-a) ≤ (t'-a)*(b-a) :=
  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

#print axioms lower_ref_increase
#print axioms upper_ref_increase
#print axioms target_read_increase

def hz (b : Bool) : Int := if b then 220 else 200

theorem old_collision_changes_delta (a b : Bool) (hne : a≠b) :
    200-hz a ≠ 200-hz b := by
  cases a <;> cases b <;> simp_all [hz]

theorem fresh_collision_changes_delta (u : Bool) :
    hz true-hz u ≠ hz false-hz u := by cases u <;> decide

/-- Shared additive shift is an explicit support promise, not a property of
calibration or of a mere coincidence in the received carrier. -/
theorem labelled_remote_decodes (qa ua ub va vb : Bool)
    (shared : hz va-hz ua = hz vb-hz ub) :
    hz vb-hz ub = (if qa then hz va-hz ua else hz vb-hz ub) := by
  cases qa <;> simp [shared]

structure State where
  ua : Int
  ub : Int
  va : Int
  vb : Int

def deltaA (s : State) : Int := s.va-s.ua
def deltaB (s : State) : Int := s.vb-s.ub

/-- Same requested old A and same calibrated fresh B, with a true shared
shift in each world: the missing old dependency is B, not A. -/
theorem requested_cache_is_wrong_field :
    let x : State := ⟨200,200,220,220⟩
    let y : State := ⟨200,220,200,220⟩
    deltaA x=deltaB x ∧ deltaA y=deltaB y ∧
    x.ua=y.ua ∧ x.vb=y.vb ∧ deltaA x≠deltaA y := by
  simp [deltaA,deltaB]

/-- At the common fresh state (200,200), different old pairs must have
different labels to serve both late signed-difference questions. -/
theorem aligned_old_label_injective {C : Type} (f : Bool→Bool→C)
    (accurate : ∀ a b c d, f a b=f c d →
      (200-hz a=200-hz c) ∧ (200-hz b=200-hz d))
    (a b c d : Bool) (hf : f a b=f c d) : a=c ∧ b=d := by
  rcases accurate a b c d hf with ⟨ha,hb⟩
  constructor
  · by_cases he : a=c
    · exact he
    · exact False.elim ((old_collision_changes_delta a c he) ha)
  · by_cases he : b=d
    · exact he
    · exact False.elim ((old_collision_changes_delta b d he) hb)

theorem hz_tolerances_disjoint (a b e r : Int) (he : 2*e < b-a) :
    ¬ (a-e≤r ∧ r≤a+e ∧ b-e≤r ∧ r≤b+e) := by omega

/-- Positive-tolerance lower bound uses the real target interval, independent
of any received clock coordinates. -/
theorem twenty_hz_separation (e r : Int) (he : e<10) :
    ¬ (-e≤r ∧ r≤e ∧ 20-e≤r ∧ r≤20+e) := by omega

#print axioms single_ref_alias
#print axioms two_ref_affine_lock
#print axioms old_collision_changes_delta
#print axioms fresh_collision_changes_delta
#print axioms labelled_remote_decodes
#print axioms requested_cache_is_wrong_field
#print axioms aligned_old_label_injective
#print axioms hz_tolerances_disjoint
#print axioms twenty_hz_separation
end ClockedFrontier
