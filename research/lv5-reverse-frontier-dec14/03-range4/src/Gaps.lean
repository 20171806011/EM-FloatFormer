import Risk
import Timing

noncomputable section
namespace RF4
open Width

def gain (p : ℝ) (keep : Bool) (K L : Width) : ℝ :=
   optimum p keep K L false - optimum p keep K L true

def disc (p : ℝ) := (1-2*p)^2/8
def asym (p : ℝ) := p*(1-p)*(1-2*p)/8

theorem subMinimum (x y z : ℝ) : min x y - z = min (x-z) (y-z) := by
   rcases le_total x y with h | h
   · rw [min_eq_left h,min_eq_left (by linarith)]
   · rw [min_eq_right h,min_eq_right (by linarith)]

theorem noFeedback (p : ℝ) (keep : Bool) (K L : Width) (h : K=w1 ∨ L≠w4) :
    gain p keep K L = 0 := by
  rcases h with h | h
  · subst K
    cases L <;> simp [gain,optimum,candidate,bound,special,regular]
  · simp [gain,optimum,candidate,bound,h]

theorem twoGain (p : ℝ) {K : Width} (h : K≠w1) : gain p false K w4 = disc p := by
   cases K
   · contradiction
   all_goals simp [gain,optimum,candidate,bound,regular,special,forgot,specialForgot,ev,small,disc]
   all_goals ring

theorem narrowGain (p : ℝ) :
   gain p true w2 w4 = min (4*asym p) ((1-p)*disc p) := by
   simp [gain,optimum,candidate,bound,regular,narrow]
   rw [subMinimum]
   congr 1 <;> norm_num [asym,disc,ev,small] <;> ring

theorem wideGain (p : ℝ) {K : Width} (hk : K=w3 ∨ K=w4) :
   gain p true K w4 = min (2*asym p) (disc p) := by
   rcases hk with rfl|rfl <;>
     simp [gain,optimum,candidate,bound,regular,wide] <;>
     rw [subMinimum] <;>
     congr 1 <;> norm_num [asym,disc,ev,small] <;> ring

theorem activeStep (p : ℝ) :
    optimum p true w2 w4 true - optimum p true w3 w4 true = 2*asym p := by
  norm_num [optimum,candidate,bound,regular,narrow,wide,ev,small,asym]
  ring

theorem gainPositive {p : ℝ} (hp : 0 < p) (hq : 2*p < 1) (keep : Bool) (K L : Width) :
    0 < gain p keep K L ↔ K≠w1 ∧ L=w4 := by
  constructor
  · intro h
    by_cases hk : K=w1
    · rw [noFeedback p keep K L (Or.inl hk)] at h
      exact False.elim (lt_irrefl _ h)
    by_cases hl : L=w4
    · exact ⟨hk,hl⟩
    · rw [noFeedback p keep K L (Or.inr hl)] at h
      exact False.elim (lt_irrefl _ h)
  · rintro ⟨hk,rfl⟩
    have h1 : 0 < 1-p := by linarith
    have hd : 0 < 1-2*p := by linarith
    have hA : 0 < asym p := by unfold asym; positivity
    have hD : 0 < disc p := by unfold disc; positivity
    cases keep
    · rw [twoGain p hk]; exact hD
    · cases K
      · contradiction
      · rw [narrowGain]; exact lt_min (by positivity) (by positivity)
      · rw [wideGain p (Or.inl rfl)]; exact lt_min (by positivity) hD
      · rw [wideGain p (Or.inr rfl)]; exact lt_min (by positivity) hD

theorem crossings (p : ℝ) :
    (1-p)*disc p - 4*asym p = (1-p)*(1-2*p)*(1-6*p)/8 ∧
    disc p - 2*asym p = (1-2*p)*(1-4*p+2*p^2)/8 ∧
    disc p - asym p = (1-2*p)*(1-3*p+p^2)/8 := by
  unfold disc asym
  constructor
  · ring
  · constructor <;> ring

def firstOnlyCost (p : ℝ) : ℝ := min (ev p (small 0 9 35)) (ev p (small 1 10 34))

def optimalUnder (p : ℝ) (K : Width) (restrict : Tree → Prop) (target : ℝ) : Prop :=
  (∀ B T, fits true K w4 true B T → restrict T → target ≤ bayes p T) ∧
  ∃ B T, fits true K w4 true B T ∧ restrict T ∧ bayes p T = target

theorem firstOnlyMinimum {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1) :
   optimalUnder p w3 early (firstOnlyCost p) := by
   constructor
   · intro B T h he
     rw [←evScore]
     rcases earlyEither h he with h' | h'
     · exact le_trans (min_le_left _ _) (evMonotone hp hq h')
     · exact le_trans (min_le_right _ _) (evMonotone hp hq h')
   · unfold firstOnlyCost
     rcases le_total (ev p (small 0 9 35)) (ev p (small 1 10 34)) with h | h
     · have hw := earlyWitnesses.2.1
       refine ⟨_,_,hw.1,hw.2.1,?_⟩
       rw [min_eq_left h,←evScore,hw.2.2]; rfl
     · have hw := earlyWitnesses.2.2.1
       refine ⟨_,_,hw.1,hw.2.1,?_⟩
       rw [min_eq_right h,←evScore,hw.2.2]; rfl

theorem firstOnlyGap (p : ℝ) :
   firstOnlyCost p - optimum p true w3 w4 true = min (asym p) (disc p) := by
   simp [firstOnlyCost,optimum,candidate,bound,regular,wide]
   rw [subMinimum]
   congr 1 <;> norm_num [asym,disc,ev,small] <;> ring

theorem timingSeparation {p : ℝ} (hp : 0 < p) (hq : 2*p < 1) :
   (∀ B T, fits true w3 w4 true B T → early T → optimum p true w3 w4 true < bayes p T) ∧
   (∃ B T, fits true w3 w4 true B T ∧ late T ∧ bayes p T = optimum p true w3 w4 true) := by
  constructor
  · intro B T h he
    have h1 : 0 < 1-p := by linarith
    have hd : 0 < 1-2*p := by linarith
    apply lt_of_lt_of_le _ ((firstOnlyMinimum hp.le hq.le).1 B T h he)
    apply sub_pos.mp
    rw [firstOnlyGap]
    unfold asym disc
    exact lt_min (by positivity) (by positivity)
  · have hw := lateWitnesses.2.1
    refine ⟨_,_,hw.1,hw.2.1,?_⟩
    rw [←evScore,hw.2.2]
    simp [optimum,candidate,bound,regular,wide,ev,liftV,small]

theorem timingEquality {p : ℝ} (hp : 0 ≤ p) (hq : 2*p ≤ 1) {K : Width}
    (hk : K=w2 ∨ K=w4) :
    optimalUnder p K early (optimum p true K w4 true) ∧
    optimalUnder p K late (optimum p true K w4 true) := by
   constructor
   · refine ⟨fun _ _ h _ => allPolicies hp hq h,?_⟩
     rcases hk with rfl | rfl
     · have hw := earlyWitnesses.1
       refine ⟨_,_,hw.1,hw.2.1,?_⟩
       rw [←evScore,hw.2.2]
       simp [optimum,candidate,bound,regular,narrow,ev,liftV,small]
     · have hw := earlyWitnesses.2.2.2
       refine ⟨_,_,hw.1,hw.2.1,?_⟩
       rw [←evScore,hw.2.2]
       simp [optimum,candidate,bound,regular,wide,ev,liftV,small]
   · refine ⟨fun _ _ h _ => allPolicies hp hq h,?_⟩
     rcases hk with rfl | rfl
     · have hw := lateWitnesses.1
       refine ⟨_,_,hw.1,hw.2.1,?_⟩
       rw [←evScore,hw.2.2]
       simp [optimum,candidate,bound,regular,narrow,ev,liftV,small]
     · have hw := lateWitnesses.2.2
       refine ⟨_,_,hw.1,hw.2.1,?_⟩
       rw [←evScore,hw.2.2]
       simp [optimum,candidate,bound,regular,wide,ev,liftV,small]

theorem nominalTiming :
   optimum (1/8) true w3 w4 true = 262/2048 ∧
   firstOnlyCost (1/8) = 283/2048 ∧ optimum (1/8) true w3 w4 false = 304/2048 := by
   norm_num [firstOnlyCost,optimum,candidate,bound,regular,wide,ev,small,min_def]

end RF4
