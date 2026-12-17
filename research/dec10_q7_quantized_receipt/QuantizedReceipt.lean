import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Q7: a cached sign, a possibly literal copied candidate, and a known-live
contemporaneous sign witness. The Bernoulli receiver signs are independent
conditional on the deterministic state/lineage choices with known first moments.
The two-point sign symmetry from a fair independent old physical sign is
required for equality of complete observed laws, not for the moment inversion.
-/

noncomputable section

namespace Q7

def sg (x : Bool) : ℝ := if x then 1 else -1

def signMass (r e : ℝ) : ℝ := (1 + r*e)/2

theorem signMass_pos (r : ℝ) (e : Bool) (hl : -1 < r) (hu : r < 1) :
    0 < signMass r (sg e) := by
  cases e <;> simp [signMass,sg] <;> linarith

theorem signMass_sum (r : ℝ) : signMass r 1 + signMass r (-1) = 1 := by
  unfold signMass
  ring

def liveCell (a b z : ℝ) (d x y w : Bool) : ℝ :=
  (signMass a (sg x) * signMass b (sg d*sg y) * signMass z (sg d*sg w) +
   signMass a (-sg x) * signMass b (-sg d*sg y) * signMass z (-sg d*sg w)) / 2

def copyCell (a z : ℝ) (d x y w : Bool) : ℝ :=
  if x=y then
   (signMass a (sg x) * signMass z (sg d*sg w) +
    signMass a (-sg x) * signMass z (-sg d*sg w)) / 2
  else 0

theorem live_full_support (a b z : ℝ) (d x y w : Bool)
    (hA : -1<a ∧ a<1) (hB : -1<b ∧ b<1) (hZ : -1<z ∧ z<1) :
    0<liveCell a b z d x y w := by
  have hp (r : ℝ) (hr : -1<r ∧ r<1) :
      0<signMass r 1 ∧ 0<signMass r (-1) := by
    exact ⟨signMass_pos r true hr.1 hr.2, signMass_pos r false hr.1 hr.2⟩
  obtain ⟨ha0,ha1⟩ := hp a hA
  obtain ⟨hb0,hb1⟩ := hp b hB
  obtain ⟨hz0,hz1⟩ := hp z hZ
  cases d <;> cases x <;> cases y <;> cases w <;>
    norm_num [liveCell,sg] <;> positivity

def obsCell (u v t : ℝ) (x y w : Bool) : ℝ :=
  (1+u*(sg x*sg y)+v*(sg x*sg w)+t*(sg y*sg w))/8

theorem live_expansion (a b z : ℝ) (d x y w : Bool) :
    liveCell a b z d x y w = obsCell (sg d*a*b) (sg d*a*z) (b*z) x y w := by
  cases d <;> cases x <;> cases y <;> cases w <;>
    norm_num [liveCell,obsCell,signMass,sg] <;> ring

theorem copy_expansion (a z : ℝ) (d x y w : Bool) :
    copyCell a z d x y w = obsCell 1 (sg d*a*z) (sg d*a*z) x y w := by
  cases d <;> cases x <;> cases y <;> cases w <;>
    norm_num [copyCell,obsCell,signMass,sg] <;> ring

structure Rates where
  cp : ℝ
  cm : ℝ
  lp : ℝ
  lm : ℝ

def total (r : Rates) : ℝ := r.cp+r.cm+r.lp+r.lm
def copyRate (r : Rates) : ℝ := r.cp+r.cm
def sigCopy (r : Rates) : ℝ := r.cp-r.cm
def sigLive (r : Rates) : ℝ := r.lp-r.lm
def sigState (r : Rates) : ℝ := sigCopy r + sigLive r

def mixed (a b z : ℝ) (r : Rates) (x y w : Bool) : ℝ :=
  r.cp*copyCell a z true x y w + r.cm*copyCell a z false x y w +
  r.lp*liveCell a b z true x y w + r.lm*liveCell a b z false x y w

def mXY (a b : ℝ) (r : Rates) : ℝ := copyRate r+a*b*sigLive r
def mXZ (a z : ℝ) (r : Rates) : ℝ := a*z*sigState r
def mYZ (a b z : ℝ) (r : Rates) : ℝ := a*z*sigCopy r+b*z*(r.lp+r.lm)

theorem mixed_expansion (a b z : ℝ) (r : Rates) (h : total r=1) (x y w : Bool) :
    mixed a b z r x y w = obsCell (mXY a b r) (mXZ a z r) (mYZ a b z r) x y w := by
  simp only [mixed,live_expansion,copy_expansion]
  have hs : sg true = 1 := rfl
  have ht : sg false = -1 := rfl
  simp only [obsCell,mXY,mXZ,mYZ,sigState,sigLive,sigCopy,copyRate,hs,ht]
  unfold total at h
  linear_combination h / 8

def momentXY (g : Bool → Bool → Bool → ℝ) : ℝ :=
  g true true true + g true true false - g true false true - g true false false -
  g false true true - g false true false + g false false true + g false false false

def momentXZ (g : Bool → Bool → Bool → ℝ) : ℝ :=
  g true true true - g true true false + g true false true - g true false false -
  g false true true + g false true false - g false false true + g false false false

def momentYZ (g : Bool → Bool → Bool → ℝ) : ℝ :=
  g true true true - g true true false - g true false true + g true false false +
  g false true true - g false true false - g false false true + g false false false

theorem obs_moments (u v t : ℝ) :
    momentXY (obsCell u v t) = u ∧
    momentXZ (obsCell u v t) = v ∧
    momentYZ (obsCell u v t) = t := by
  constructor
  · norm_num [momentXY,obsCell,sg]; ring
  constructor
  · norm_num [momentXZ,obsCell,sg]; ring
  · norm_num [momentYZ,obsCell,sg]; ring

theorem xy_pair (u v t : ℝ) (x y : Bool) :
    obsCell u v t x y true + obsCell u v t x y false = (1+u*sg x*sg y)/4 := by
  cases x <;> cases y <;> norm_num [obsCell,sg] <;> ring

theorem xz_pair (u v t : ℝ) (x w : Bool) :
    obsCell u v t x true w + obsCell u v t x false w = (1+v*sg x*sg w)/4 := by
  cases x <;> cases w <;> norm_num [obsCell,sg] <;> ring

theorem exact_population_inverse (a b z : ℝ) (r : Rates) (h : total r=1)
    (ha : a≠0) (hz : z≠0) (hb : 1-b^2≠0) :
    let u := mXY a b r
    let v := mXZ a z r
    let t := mYZ a b z r
    let c := (u-b^2+(b/z)*(t-v))/(1-b^2)
    c=copyRate r ∧ v/(a*z)=sigState r ∧ (t-b*z+b*z*c)/(a*z)=sigCopy r := by
  dsimp
  have hc : (mXY a b r-b^2+b/z*(mYZ a b z r-mXZ a z r))/(1-b^2)=copyRate r := by
    apply (div_eq_iff hb).2
    unfold total at h
    unfold mXY mYZ mXZ sigState sigLive sigCopy copyRate
    field_simp
    linear_combination (b^2)*h
  refine ⟨hc, ?_, ?_⟩
  · apply (div_eq_iff (mul_ne_zero ha hz)).2
    simp [mXZ,mul_comm]
  · rw [hc]
    apply (div_eq_iff (mul_ne_zero ha hz)).2
    unfold mYZ copyRate total at *
    linear_combination b*z*h

def invertCopy (b z u v t : ℝ) : ℝ :=
  (u-b^2+(b/z)*(t-v))/(1-b^2)

theorem copy_inverse_change (b z u v t u' v' t' : ℝ) :
    invertCopy b z u' v' t' - invertCopy b z u v t =
      ((u'-u) + (b/z)*((t'-t)-(v'-v)))/(1-b^2) := by
  unfold invertCopy
  rw [← sub_div]
  congr 1
  ring

theorem rates_from_three (r s : Rates) (hr : total r=1) (hs : total s=1)
    (hc : copyRate r=copyRate s) (hd : sigState r=sigState s) (he : sigCopy r=sigCopy s) :
    r=s := by
  cases r with
  | mk r0 r1 r2 r3 =>
    cases s with
    | mk s0 s1 s2 s3 =>
      simp [total,copyRate,sigState,sigCopy,sigLive] at *
      have h0 : r0=s0 := by linarith
      have h1 : r1=s1 := by linarith
      have h2 : r2=s2 := by linarith
      have h3 : r3=s3 := by linarith
      simp [h0,h1,h2,h3]

theorem no_witness_same_law (x y : Bool) :
    mixed (1/2) (1/2) (1/2) ⟨0,0,1,0⟩ x y true +
      mixed (1/2) (1/2) (1/2) ⟨0,0,1,0⟩ x y false =
    mixed (1/2) (1/2) (1/2) ⟨0,2/5,0,3/5⟩ x y true +
      mixed (1/2) (1/2) (1/2) ⟨0,2/5,0,3/5⟩ x y false := by
  cases x <;> cases y <;> norm_num [mixed,liveCell,copyCell,signMass,sg]

theorem same_old_pairs_but_new_product :
    let r : Rates := ⟨1/4,1/4,1/4,1/4⟩
    let s : Rates := ⟨13/32,5/32,3/32,11/32⟩
    mXY (1/2) (1/2) r=mXY (1/2) (1/2) s ∧
      mXZ (1/2) (1/2) r=mXZ (1/2) (1/2) s ∧
      mYZ (1/2) (1/2) (1/2) r≠mYZ (1/2) (1/2) (1/2) s := by
  norm_num [mXY,mXZ,mYZ,copyRate,sigState,sigCopy,sigLive]

theorem perfect_new_alias (a z : ℝ) (x y w : Bool) :
    let r : Rates := ⟨1/4,1/4,1/4,1/4⟩
    let s : Rates := ⟨1/4+(a+1)/16,1/4+(a-1)/16,1/4-(a+1)/16,1/4-(a-1)/16⟩
    mixed a 1 z r x y w = mixed a 1 z s x y w := by
  dsimp
  rw [mixed_expansion _ _ _ _ (by norm_num [total]), mixed_expansion _ _ _ _ (by unfold total; ring)]
  unfold obsCell mXY mXZ mYZ sigState sigCopy sigLive copyRate
  dsimp
  ring

theorem perfect_alias_valid (a : ℝ) (hl : 0≤a) (hu : a≤1) :
    let r : Rates := ⟨1/4,1/4,1/4,1/4⟩
    let s : Rates := ⟨1/4+(a+1)/16,1/4+(a-1)/16,1/4-(a+1)/16,1/4-(a-1)/16⟩
    r≠s ∧ 0<s.cp ∧ 0<s.cm ∧ 0<s.lp ∧ 0<s.lm ∧ total s=1 := by
  dsimp
  refine ⟨?_,by linarith,by linarith,by linarith,by linarith,?_⟩
  · intro h
    have h' := congrArg Rates.cp h
    dsimp at h'
    linarith
  · unfold total
    dsimp
    ring

theorem no_old_or_witness_sign_alias (a b z : ℝ) (hz : a*z=0) (x y w : Bool) :
    let r : Rates := ⟨1/2,0,1/4,1/4⟩
    let s : Rates := ⟨0,1/2,1/4,1/4⟩
    mixed a b z r x y w = mixed a b z s x y w := by
  dsimp
  rw [mixed_expansion _ _ _ _ (by norm_num [total]), mixed_expansion _ _ _ _ (by norm_num [total])]
  simp [mXY,mXZ,mYZ,copyRate,sigCopy,sigLive,sigState,hz]

theorem one_old_one_candidate_feasible (k c u : ℝ) (hk : 0≤k) (hc : c≤1) :
    (∃ d : ℝ, -(1-c)≤d ∧ d≤1-c ∧ u=c+k*d) ↔
       c-k*(1-c)≤u ∧ u≤c+k*(1-c) := by
  constructor
  · rintro ⟨d,hl,hu,rfl⟩
    have h1 := mul_le_mul_of_nonneg_left hl hk
    have h2 := mul_le_mul_of_nonneg_left hu hk
    constructor <;> linarith
  · intro ⟨hl,hu⟩
    by_cases h : k=0
    · subst k
      refine ⟨0,by linarith,by linarith,?_⟩
      linarith
    · have hp : 0<k := lt_of_le_of_ne hk (Ne.symm h)
      refine ⟨(u-c)/k,(le_div_iff₀ hp).2 ?_,(div_le_iff₀ hp).2 ?_,?_⟩
      · linarith
      · linarith
      · field_simp
        ring

theorem one_candidate_copy_interval (k c u : ℝ) (hk : 0≤k) (h1 : k<1) (hc : c≤1) :
    (∃ d : ℝ, -(1-c)≤d ∧ d≤1-c ∧ u=c+k*d) ↔
      (u-k)/(1-k) ≤ c ∧ c ≤ (u+k)/(1+k) := by
  rw [one_old_one_candidate_feasible k c u hk hc]
  have hk1 : 0<1-k := by linarith
  have hk2 : 0<1+k := by linarith
  rw [div_le_iff₀ hk1,le_div_iff₀ hk2]
  constructor <;> rintro ⟨hi,lo⟩ <;> constructor <;> linarith

theorem signed_live_mass_attained (c d : ℝ) (hl : -(1-c)≤d) (hu : d≤1-c) :
    ∃ p q : ℝ, 0≤p ∧ 0≤q ∧ p+q=1-c ∧ p-q=d := by
  exact ⟨(1-c+d)/2,(1-c-d)/2,by linarith,by linarith,by linarith,by linarith⟩

#print axioms signMass_pos
#print axioms signMass_sum
#print axioms live_full_support
#print axioms live_expansion
#print axioms copy_expansion
#print axioms mixed_expansion
#print axioms obs_moments
#print axioms xy_pair
#print axioms xz_pair
#print axioms exact_population_inverse
#print axioms copy_inverse_change
#print axioms rates_from_three
#print axioms no_witness_same_law
#print axioms same_old_pairs_but_new_product
#print axioms perfect_new_alias
#print axioms perfect_alias_valid
#print axioms no_old_or_witness_sign_alias
#print axioms one_old_one_candidate_feasible
#print axioms one_candidate_copy_interval
#print axioms signed_live_mass_attained
end Q7
