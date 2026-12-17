import Scope

namespace Q18Loss
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def eDevice (l u d : R) : R := sqGap (d^2) (d^2) (bLo l u d) (bHi l u d)
def eTransfer (l u d : R) : R := sqGap (d^2) (d^2) (tLo l d) (tHi u d)
def deviceTransfer (l u d : R) : R := sqGap (bLo l u d) (bHi l u d) (tLo l d) (tHi u d)
def authGap (l u d : R) : R := min (eTransfer l u d) (deviceTransfer l u d)
def triGap (l u d : R) : R := min (eDevice l u d) (authGap l u d)

def lowGap (l u d : R) : R := max 0 (min (l*(l-2*d)) ((l+u)*(2*d+l-u)))
def highGap (l u d : R) : R := max 0 (min (l*(2*d-l)) (u*(2*d-u)))

omit [IsStrictOrderedRing R] in
theorem clipped_min (a b : R) (ha : 0≤a) :
    min a (max 0 b)=max 0 (min a b) := by
  by_cases hb : b≤0
  · rw [max_eq_left hb,min_eq_right ha,min_eq_right (hb.trans ha),max_eq_left hb]
  · have hp : 0≤b := le_of_not_ge hb
    rw [max_eq_right hp,max_eq_right (le_min ha hp)]

theorem low_branch_band (l u d : R) (hd : 0≤d) (h : l≤u) (hD : 2*d≤l) :
    bLo l u d=(l-d)^2 ∧ bHi l u d=(u-d)^2 ∧ d^2≤(l-d)^2 := by
  have ld : d≤l := by linarith
  have hd0 : (l-d)^2≤(u-d)^2 := by
    nlinarith [mul_nonneg (show 0≤u-l by linarith) (show 0≤u+l-2*d by linarith)]
  have hlow : d^2≤(l-d)^2 := by
    nlinarith [mul_nonneg (show 0≤l by linarith) (show 0≤l-2*d by linarith)]
  exact ⟨by simp [bLo,clamp,max_eq_left ld,min_eq_right h],
         by simp [bHi,max_eq_right hd0],hlow⟩

theorem tri_low_formula (l u d : R) (hd : 0≤d) (h : l≤u) (hD : 2*d≤l) :
    triGap l u d=lowGap l u d := by
  have hL : 0≤l := by linarith
  obtain ⟨lo,hi,ds⟩ := low_branch_band l u d hd h hD
  have DW := bandD_ordered l u d h
  rw [lo,hi] at DW
  have ET : eTransfer l u d=l^2+2*d*l := ordered_zero_transfer_gap l u d hL hd h
  have ED : eDevice l u d=l*(l-2*d) := by
    unfold eDevice sqGap
    rw [lo,hi,max_eq_left (show d^2-(u-d)^2≤(l-d)^2-d^2 by linarith),
      max_eq_right (by linarith)]
    ring
  have DT : deviceTransfer l u d=max 0 ((l+u)*(2*d+l-u)) := by
    unfold deviceTransfer
    rw [lo,hi,sqGap]
    have h1 := lower_device_at_most_low_transfer l u d hL hd h
    rw [lo] at h1
    have h2 := bandT_ordered l u d hL hd h
    have g : ((l-d)^2-tHi u d)≤0 := by linarith
    have eq : max 0 (max (tLo l d-(u-d)^2) ((l-d)^2-tHi u d)) =
        max 0 (tLo l d-(u-d)^2) := by
      apply le_antisymm
      · exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (g.trans (le_max_left _ _)))
      · exact max_le_max le_rfl (le_max_left _ _)
    rw [eq]
    unfold tLo
    congr 1
    ring
  have hlower : 0≤l*(l-2*d) := mul_nonneg hL (by linarith)
  have hlow : l*(l-2*d)≤l^2+2*d*l := by nlinarith [mul_nonneg hL hd]
  unfold triGap authGap lowGap
  rw [ED,ET,DT,←min_assoc,min_eq_left hlow,clipped_min _ _ hlower]

theorem tri_middle_formula (l u d : R) (_hl : 0≤l) (_hd : 0≤d) (_h : l≤u)
    (hlD : l≤2*d) (huD : 2*d≤u) : triGap l u d=0 := by
  have f := square_nearest l u d (2*d) hlD huD
  have g := convex_square_endpoint l u d (2*d) hlD huD
  have rf : (2*d-d)^2=d^2 := by ring
  rw [rf] at f g
  have ED : eDevice l u d=0 := by
    unfold eDevice sqGap
    exact max_eq_left (max_le (sub_nonpos.mpr f) (sub_nonpos.mpr g))
  have EP : 0≤eTransfer l u d := le_max_left _ _
  have DP : 0≤deviceTransfer l u d := le_max_left _ _
  unfold triGap authGap
  rw [ED,min_eq_left (le_min EP DP)]

theorem tri_high_formula (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) (hD : u≤2*d) :
    triGap l u d=highGap l u d := by
  have e1 : 0≤l*(2*d-l) := mul_nonneg hl (by linarith)
  have e2 : 0≤u*(2*d-u) := mul_nonneg (hl.trans h) (by linarith)
  have h0 : 0≤min (l*(2*d-l)) (u*(2*d-u)) := le_min e1 e2
  have G : d^2-bHi l u d = min (l*(2*d-l)) (u*(2*d-u)) := by
    unfold bHi
    rw [sub_max_to_min]
    congr 1 <;> ring
  have hB : bHi l u d≤d^2 := by linarith
  have hC := bandD_ordered l u d h
  have ED : eDevice l u d=d^2-bHi l u d := by
    unfold eDevice sqGap
    rw [max_eq_right (show bLo l u d-d^2≤d^2-bHi l u d by linarith),max_eq_right (by linarith)]
  have rT : 0≤tLo l d-d^2 := by unfold tLo; nlinarith [mul_nonneg hl hd]
  have hEDT : d^2-bHi l u d≤eTransfer l u d := by
    unfold eTransfer
    rw [ordered_zero_transfer_gap l u d hl hd h,G]
    apply le_trans (min_le_left _ _)
    nlinarith [sq_nonneg l]
  have hEDP : d^2-bHi l u d≤deviceTransfer l u d := by
    unfold deviceTransfer sqGap
    exact (show d^2-bHi l u d≤tLo l d-bHi l u d by linarith).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  unfold triGap authGap highGap
  rw [ED,min_eq_left (le_min hEDT hEDP),G,max_eq_right h0]

/-- Negating the shadow offset swaps the D and T score curves. For authorization
the positive offset is never worse because its T-to-zero gap is larger. -/
theorem eDevice_le_eTransfer (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    eDevice l u d≤eTransfer l u d := by
  have B := square_nearest l u d l le_rfl h
  have C := convex_square_endpoint l u d l le_rfl h
  change bLo l u d≤(l-d)^2 at B
  change (l-d)^2≤bHi l u d at C
  unfold eDevice eTransfer
  rw [ordered_zero_transfer_gap l u d hl hd h]
  unfold sqGap
  apply max_le
  · nlinarith [mul_nonneg hl hd,sq_nonneg l]
  · apply max_le
    · nlinarith [mul_nonneg hl hd]
    · nlinarith [sq_nonneg l]

theorem negative_sign_is_not_better (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    min (eDevice l u d) (deviceTransfer l u d)≤authGap l u d :=
  min_le_min (eDevice_le_eTransfer l u d hl hd h) le_rfl

omit [IsStrictOrderedRing R] in
theorem triple_sign_relabel (l u d : R) :
    min (eTransfer l u d) (min (eDevice l u d) (deviceTransfer l u d))=triGap l u d := by
  unfold triGap authGap
  rw [←min_assoc,←min_assoc,min_comm (eTransfer l u d) (eDevice l u d)]

theorem auth_formula (l u d : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) :
    authGap l u d=max 0 (min (l^2+2*d*l) (min (4*d*l) ((l+u)*(2*d+l-u)))) := by
  unfold authGap eTransfer deviceTransfer
  rw [ordered_zero_transfer_gap l u d hl hd h,transfer_device_gap l u d hl hd h]
  apply clipped_min
  nlinarith [sq_nonneg l,mul_nonneg hl hd]

theorem auth_monotone (l u d D : R) (hl : 0≤l) (hd : 0≤d) (h : l≤u) (hDD : d≤D) :
    authGap l u d≤authGap l u D := by
  rw [auth_formula l u d hl hd h,auth_formula l u D hl (hd.trans hDD) h]
  refine max_le_max le_rfl (min_le_min ?_ (min_le_min ?_ ?_))
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hDD)]
  · nlinarith [mul_nonneg hl (sub_nonneg.mpr hDD)]
  · apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem high_zero (l u d : R) (hu : 0≤u) (h : 2*d≤u) : highGap l u d=0 := by
  unfold highGap
  apply max_eq_left
  exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hu (by linarith))

theorem high_monotone (l u d D : R) (hl : 0≤l) (hu : 0≤u) (h : d≤D) :
    highGap l u d≤highGap l u D := by
  unfold highGap
  exact max_le_max le_rfl (min_le_min (mul_le_mul_of_nonneg_left (by linarith) hl)
    (mul_le_mul_of_nonneg_left (by linarith) hu))

def lowTurn (l u : R) : R := u^2/(2*(2*l+u))

theorem low_turn_equal (l u : R) (hl : 0<l) (hu : l≤u) :
    l*(l-2*lowTurn l u)=(l+u)*(2*lowTurn l u+l-u) := by
  have H : 2*(2*l+u)≠0 := ne_of_gt (by linarith)
  have e : 2*(2*l+u)*lowTurn l u=u^2 := by
    unfold lowTurn
    exact (mul_div_cancel₀ _ H)
  linear_combination -e

theorem low_turn_nonneg (l u : R) (hl : 0<l) (hu : l≤u) : 0≤lowTurn l u := by
  unfold lowTurn
  exact div_nonneg (sq_nonneg _) (by linarith)

def bestLow (l u D : R) : R := min (min D (l/2)) (lowTurn l u)

theorem low_max_at_clipped_turn (l u d D : R) (hl : 0<l) (hu : l≤u)
    (hd : d≤D) (hhalf : d≤l/2) :
    lowGap l u d≤lowGap l u (bestLow l u D) := by
  let c := min D (l/2)
  let t := lowTurn l u
  let x := bestLow l u D
  have x0 : x=min c t := rfl
  have equal := low_turn_equal l u hl hu
  change l*(l-2*t)=(l+u)*(2*t+l-u) at equal
  have dc : d≤c := le_min hd hhalf
  have hSum : 0≤l+u := by linarith
  have hdiff (a b : R) (h : a≤b) : l*(l-2*b)≤l*(l-2*a) :=
    mul_le_mul_of_nonneg_left (by linarith) hl.le
  have hrise (a b : R) (h : a≤b) : (l+u)*(2*a+l-u)≤(l+u)*(2*b+l-u) :=
    mul_le_mul_of_nonneg_left (by linarith) hSum
  change lowGap l u d≤lowGap l u x
  unfold lowGap
  apply max_le_max le_rfl
  by_cases hc : c≤t
  · have hx : x=c := x0.trans (min_eq_left hc)
    rw [hx]
    have hC := (hrise c t hc).trans (equal.symm.trans_le (hdiff c t hc))
    rw [min_eq_right hC]
    exact (min_le_right _ _).trans (hrise d c dc)
  · have hx : x=t := x0.trans (min_eq_right (le_of_not_ge hc))
    rw [hx]
    by_cases hdt : d≤t
    · rw [equal,min_self]
      exact (min_le_right _ _).trans (hrise d t hdt)
    · rw [←equal,min_self]
      exact (min_le_left _ _).trans (hdiff t d (le_of_not_ge hdt))

theorem optimal_triple_gap (l u D : R) (hl : 0<l) (hu : l≤u) (hD : 0≤D) :
    let target := max (lowGap l u (bestLow l u D)) (highGap l u D)
    (∀ d : R, 0≤d → d≤D → triGap l u d≤target) ∧
    (∃ d : R, 0≤d ∧ d≤D ∧ triGap l u d=target) := by
  dsimp only
  have hU : 0≤u := hl.le.trans hu
  constructor
  · intro d hd dD
    by_cases q : 2*d≤l
    · rw [tri_low_formula l u d hd hu q]
      exact (low_max_at_clipped_turn l u d D hl hu dD (by linarith)).trans (le_max_left _ _)
    · by_cases r : u≤2*d
      · rw [tri_high_formula l u d hl.le hd hu r]
        exact (high_monotone l u d D hl.le hU dD).trans (le_max_right _ _)
      · rw [tri_middle_formula l u d hl.le hd hu (by linarith) (by linarith)]
        exact (le_max_left 0 _).trans (le_max_right _ _)
  · have hX : 0≤bestLow l u D := by
      unfold bestLow
      exact le_min (le_min hD (by linarith)) (low_turn_nonneg l u hl hu)
    have xD : bestLow l u D≤D := (min_le_left _ _).trans (min_le_left _ _)
    have xL : bestLow l u D≤l/2 := (min_le_left _ _).trans (min_le_right _ _)
    by_cases hT : highGap l u D≤lowGap l u (bestLow l u D)
    · exact ⟨bestLow l u D,hX,xD,by
        rw [max_eq_left hT,tri_low_formula l u _ hX hu (by linarith)]⟩
    · have hhi : u≤2*D := by
        by_contra hn
        have e := high_zero l u D hU (by linarith)
        exact hT (e ▸ le_max_left 0 _)
      exact ⟨D,hD,le_rfl,by rw [max_eq_right (le_of_not_ge hT),tri_high_formula l u D hl.le hD hu hhi]⟩

#print axioms clipped_min
#print axioms low_branch_band
#print axioms tri_low_formula
#print axioms tri_middle_formula
#print axioms tri_high_formula
#print axioms eDevice_le_eTransfer
#print axioms negative_sign_is_not_better
#print axioms triple_sign_relabel
#print axioms auth_formula
#print axioms auth_monotone
#print axioms high_zero
#print axioms high_monotone
#print axioms low_turn_equal
#print axioms low_turn_nonneg
#print axioms low_max_at_clipped_turn
#print axioms optimal_triple_gap
end Q18Loss
