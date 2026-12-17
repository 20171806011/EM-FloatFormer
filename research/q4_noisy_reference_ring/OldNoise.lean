import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace Q4OldNoise
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Best target-difference loss at a specified reduced probe sum. -/
def loss (P M Z s : R) : R :=
  max 0 (max ((P-M-Z)-s) (s-(P-M+Z)))

theorem slope_upper (P M Z s p m z : R)
    (hp : p ≤ P) (hm : -M ≤ m) (hz : -Z ≤ z ∧ z ≤ Z)
    (hs : p + m + z = s) : p - m ≤ P + M - loss P M Z s := by
  unfold loss
  have q0 : 0 ≤ P + M - (p - m) := by linarith
  have q1 : P-M-Z-s ≤ P + M - (p - m) := by linarith [hz.1]
  have q2 : s-(P-M+Z) ≤ P + M - (p - m) := by linarith [hz.2]
  have h := max_le q0 (max_le q1 q2)
  linarith

theorem slope_attained (P M Z s : R)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hs : -(P+M+Z) ≤ s ∧ s ≤ P+M+Z) :
    ∃ p m z : R, -P ≤ p ∧ p ≤ P ∧ -M ≤ m ∧ m ≤ M ∧ -Z ≤ z ∧ z ≤ Z ∧
      p + m + z = s ∧ p - m = P + M - loss P M Z s := by
  by_cases hL : s < P-M-Z
  · have h1 : s-(P-M+Z) ≤ P-M-Z-s := by linarith
    have h2 : 0 ≤ P-M-Z-s := by linarith
    refine ⟨s+M+Z,-M,-Z, ?_, ?_, le_rfl, ?_, le_rfl, ?_, ?_, ?_⟩
    all_goals try linarith [hs.1,hs.2]
    unfold loss
    rw [max_eq_left h1, max_eq_right h2]
    linarith
  · by_cases hH : P-M+Z < s
    · have h1 : P-M-Z-s ≤ s-(P-M+Z) := by linarith
      have h2 : 0 ≤ s-(P-M+Z) := by linarith
      refine ⟨P,s-P-Z,Z, ?_, le_rfl, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
      all_goals try linarith [hs.1,hs.2]
      unfold loss
      rw [max_eq_right h1, max_eq_right h2]
      linarith
    · have h1 : P-M-Z-s ≤ 0 := by linarith
      have h2 : s-(P-M+Z) ≤ 0 := by linarith
      refine ⟨P,-M,s-(P-M), ?_, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try linarith
      unfold loss
      rw [max_eq_left (max_le h1 h2)]
      linarith

/-- Distance from the allowed reduced probe band to the no-loss plateau. -/
def bandLoss (P M Z l h : R) : R :=
  max 0 (max ((P-M-Z)-h) (l-(P-M+Z)))

theorem band_loss_lower (P M Z l h s : R) (hl : l ≤ s) (hh : s ≤ h) :
    bandLoss P M Z l h ≤ loss P M Z s := by
  unfold bandLoss loss
  exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

theorem band_representative (P M Z l h : R)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hh : max l (-(P+M+Z)) ≤ min h (P+M+Z)) :
    ∃ s : R, l ≤ s ∧ s ≤ h ∧ -(P+M+Z) ≤ s ∧ s ≤ P+M+Z ∧
      loss P M Z s = bandLoss P M Z l h := by
  have ll : l ≤ h := le_trans (le_max_left _ _) (le_trans hh (min_le_left _ _))
  have hLo : -(P+M+Z) ≤ h := le_trans (le_max_right _ _) (le_trans hh (min_le_left _ _))
  have hHi : l ≤ P+M+Z := le_trans (le_max_left _ _) (le_trans hh (min_le_right _ _))
  by_cases hL : h < P-M-Z
  · refine ⟨h,ll,le_rfl,hLo,by linarith,?_⟩
    have h1 : h-(P-M+Z) ≤ P-M-Z-h := by linarith
    have h2 : l-(P-M+Z) ≤ P-M-Z-h := by linarith
    simp only [loss,bandLoss,max_eq_left h1,max_eq_left h2]
  · by_cases hH : P-M+Z < l
    · refine ⟨l,le_rfl,ll,by linarith,hHi,?_⟩
      have h1 : P-M-Z-l ≤ l-(P-M+Z) := by linarith
      have h2 : P-M-Z-h ≤ l-(P-M+Z) := by linarith
      simp only [loss,bandLoss,max_eq_right h1,max_eq_right h2]
    · have lo : P-M-Z ≤ max l (P-M-Z) := le_max_right _ _
      have hi : max l (P-M-Z) ≤ P-M+Z := max_le (by linarith) (by linarith)
      refine ⟨max l (P-M-Z),le_max_left _ _,max_le ll (by linarith),
        le_trans (by linarith) lo,le_trans hi (by linarith),?_⟩
      have h1 : P-M-Z - max l (P-M-Z) ≤ 0 := by linarith
      have h2 : max l (P-M-Z) - (P-M+Z) ≤ 0 := by linarith
      have h3 : P-M-Z-h ≤ 0 := by linarith
      have h4 : l-(P-M+Z) ≤ 0 := by linarith
      simp [loss,bandLoss,max_eq_left (max_le h1 h2),max_eq_left (max_le h3 h4)]

theorem closed_band_sharp (P M Z l h : R)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hh : max l (-(P+M+Z)) ≤ min h (P+M+Z)) :
    (∀ p m z : R, p ≤ P → -M ≤ m → (-Z ≤ z ∧ z ≤ Z) →
      l ≤ p+m+z → p+m+z ≤ h → p-m ≤ P+M-bandLoss P M Z l h) ∧
    (∃ p m z : R, -P ≤ p ∧ p ≤ P ∧ -M ≤ m ∧ m ≤ M ∧ -Z ≤ z ∧ z ≤ Z ∧
      l ≤ p+m+z ∧ p+m+z ≤ h ∧ p-m = P+M-bandLoss P M Z l h) := by
  constructor
  · intro p m z hp hm hz hl hh'
    have q := slope_upper P M Z (p+m+z) p m z hp hm hz rfl
    have b := band_loss_lower P M Z l h (p+m+z) hl hh'
    linarith
  · obtain ⟨s,sl,sh,sl',sh',seq⟩ := band_representative P M Z l h hP hM hZ hh
    obtain ⟨p,m,z,h1,h2,h3,h4,h5,h6,h7,h8⟩ := slope_attained P M Z s hP hM hZ ⟨sl',sh'⟩
    exact ⟨p,m,z,h1,h2,h3,h4,h5,h6,h7 ▸ sl,h7 ▸ sh,seq ▸ h8⟩

theorem infeasible_band (P M Z l h p m z : R)
    (hn : min h (P+M+Z) < max l (-(P+M+Z)))
    (hp : -P≤p ∧ p≤P) (hm : -M≤m ∧ m≤M) (hz : -Z≤z ∧ z≤Z)
    (hb : l ≤ p+m+z ∧ p+m+z≤h) : False := by
  have low : max l (-(P+M+Z)) ≤ p+m+z := max_le hb.1 (by linarith [hp.1, hm.1, hz.1])
  have high : p+m+z ≤ min h (P+M+Z) := le_min hb.2 (by linarith [hp.2, hm.2, hz.2])
  exact (not_le_of_gt hn) (le_trans low high)

/-- One honest closed-error reading may be the same in exactly these two worlds. -/
theorem common_report_iff (x y eta : R) :
    (∃ r : R, |x-r| ≤ eta ∧ |y-r| ≤ eta) ↔ |x-y| ≤ 2*eta := by
  constructor
  · rintro ⟨r,hx,hy⟩
    rcases abs_le.mp hx with ⟨hx1,hx2⟩
    rcases abs_le.mp hy with ⟨hy1,hy2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    rcases abs_le.mp h with ⟨h1,h2⟩
    exact ⟨(x+y)/2,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem midpoint_suffices (lo hi tau v : R)
    (h1 : lo ≤ v) (h2 : v ≤ hi) (h : hi-lo ≤ 2*tau) :
    |v-(lo+hi)/2| ≤ tau := abs_le.mpr ⟨by linarith,by linarith⟩

theorem wide_pair_impossible (x y answer tau : R)
    (h : 2*tau < |x-y|) (h1 : |x-answer| ≤ tau) (h2 : |y-answer| ≤ tau) : False :=
  (not_le_of_gt h) ((common_report_iff x y tau).mp ⟨answer,h1,h2⟩)

#print axioms slope_upper
#print axioms slope_attained
#print axioms band_loss_lower
#print axioms band_representative
#print axioms closed_band_sharp
#print axioms infeasible_band
#print axioms common_report_iff
#print axioms midpoint_suffices
#print axioms wide_pair_impossible
end Q4OldNoise
