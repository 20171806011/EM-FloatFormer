import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace XCal
open Real Set Finset


section Latent

/- C = A R, D = B R; f = E[A B], g = E[C], h = E[D]. -/
def mass (f g h c d : ℝ) := (1+c*g+d*h+c*d*f)/4
def Ok (q f g h : ℝ) : Prop :=
  (g+h-q ≤ f ∧ -g-h-q ≤ f) ∧ (f ≤ q+g-h ∧ f ≤ q-g+h)

theorem mass_total (f g h : ℝ) :
    mass f g h 1 1 + mass f g h 1 (-1) +
    mass f g h (-1) 1 + mass f g h (-1) (-1) = 1 := by
  unfold mass; ring

theorem score_c (f g h : ℝ) :
    mass f g h 1 1 + mass f g h 1 (-1) -
    mass f g h (-1) 1 - mass f g h (-1) (-1) = g := by
  unfold mass; ring

theorem score_d (f g h : ℝ) :
    mass f g h 1 1 - mass f g h 1 (-1) +
    mass f g h (-1) 1 - mass f g h (-1) (-1) = h := by
  unfold mass; ring

theorem score_cd (f g h : ℝ) :
    mass f g h 1 1 - mass f g h 1 (-1) -
    mass f g h (-1) 1 + mass f g h (-1) (-1) = f := by
  unfold mass; ring

theorem cells_inverse (w x y z : ℝ) (hw : w+x+y+z=1) :
    let f := w-x-y+z
    let g := w+x-y-z
    let h := w-x+y-z
    mass f g h 1 1=w ∧ mass f g h 1 (-1)=x ∧
    mass f g h (-1) 1=y ∧ mass f g h (-1) (-1)=z := by
  dsimp [mass]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem mass_ok (q f g h : ℝ) :
    Ok q f g h ↔
    (1-q)/4 ≤ mass f g h 1 1 ∧ (1-q)/4 ≤ mass f g h 1 (-1) ∧
    (1-q)/4 ≤ mass f g h (-1) 1 ∧ (1-q)/4 ≤ mass f g h (-1) (-1) := by
  unfold Ok mass
  constructor
  · rintro ⟨⟨w,x⟩,y,z⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨w,x,y,z⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem lift_cell (f g h a b r : ℝ) (hr : r^2=1) :
    mass f g h (a*r) (b*r) / 2 = (1+a*b*f + b*r*h + a*r*g)/8 := by
  unfold mass
  linear_combination (a*b*f/8)*hr

theorem old_given_truth (f g h a b : ℝ) :
    mass f g h a b + mass f g h (-a) (-b) = (1+a*b*f)/2 := by
  unfold mass; ring

theorem comparator_gap {v w a f : ℝ} (ha : |a|=1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    ((1+a*f)*v+(1-a*f)*w)/2-(v+w)/2 ≤ |f|/2 := by
  have h : |v-w|≤1 := abs_le.mpr ⟨by linarith [hv.1,hw.2],by linarith [hv.2,hw.1]⟩
  have hh : a*f*(v-w)≤|f| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_mul,ha,one_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  linarith only [hh]

theorem sign_match {a s f : ℝ} (ha : a^2=1) (hs : s*f=|f|) :
    (1+a*(a*s)*f)/2-1/2=|f|/2 := by
  linear_combination (s*f/2)*ha+(1/2)*hs

def lo (q a b c d : ℝ) := max (-q) (max (a+c-q) (-b-d-q))
def hi (q a b c d : ℝ) := min q (min (q+b-c) (q-a+d))

theorem projection (q a b c d f : ℝ)
    (ha : -q≤a) (hb : b≤q) (hab : a≤b)
    (hc : -q≤c) (hd : d≤q) (hcd : c≤d) :
    f ∈ Icc (lo q a b c d) (hi q a b c d) ↔
    ∃ g ∈ Icc a b, ∃ h ∈ Icc c d, Ok q f g h := by
  simp only [lo,hi,Set.mem_Icc,max_le_iff,le_min_iff,Ok]
  constructor
  · rintro ⟨⟨hl,h1,h2⟩,hr,h3,h4⟩
    let g := max a (max (c-q+f) (-d-q-f))
    have hlow : a ≤ g ∧ c-q+f ≤ g ∧ -d-q-f ≤ g := by
      rw [←max_le_iff,←max_le_iff]
    have hhigh : g ≤ b ∧ g ≤ d+q-f ∧ g ≤ -c+q+f := by
      dsimp [g]
      simp only [max_le_iff]; repeat' first | apply And.intro | linarith
    rcases hlow with ⟨hag,hcg,hdg⟩
    rcases hhigh with ⟨hgb,hgd,hgc⟩
    let h := max c (max (-g-q-f) (g-q+f))
    have tl : c ≤ h ∧ -g-q-f ≤ h ∧ g-q+f ≤ h := by
      rw [←max_le_iff,←max_le_iff]
    have tu : h ≤ d ∧ h ≤ f+q-g ∧ h ≤ q+g-f := by
      dsimp [h]
      simp only [max_le_iff]; repeat' first | apply And.intro | linarith
    rcases tl with ⟨t1,t2,t3⟩
    rcases tu with ⟨t4,t5,t6⟩
    exact ⟨g,⟨hag,hgb⟩,h,⟨t1,t4⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨g,⟨ga,gb⟩,h,⟨hc',hd'⟩,⟨j,k⟩,l,m⟩
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩

theorem add_cap (l u f F : ℝ) :
    f ∈ Icc (max l (-F)) (min u F) ↔ f ∈ Icc l u ∧ |f| ≤ F := by
  simp only [Set.mem_Icc, max_le_iff, le_min_iff, abs_le]
  tauto

theorem abs_projection (l u z : ℝ) :
    z ∈ Icc (max 0 (max l (-u))) (max (-l) u) ↔
    ∃ f ∈ Icc l u, |f|=z := by
  simp only [Set.mem_Icc,max_le_iff,le_max_iff]
  constructor
  · rintro ⟨⟨hz,hl,hu⟩,hl'|hu'⟩
    · exact ⟨-z,⟨by linarith,by linarith⟩,by rw [abs_neg,abs_of_nonneg hz]⟩
    · exact ⟨z,⟨hl,hu'⟩,abs_of_nonneg hz⟩
  · rintro ⟨f,⟨hf,hf'⟩,rfl⟩
    by_cases h : 0 ≤ f
    · rw [abs_of_nonneg h]
      exact ⟨⟨h,hf,by linarith⟩,Or.inr hf'⟩
    · rw [abs_of_nonpos (by linarith : f≤0)]
      exact ⟨⟨by linarith,by linarith,by linarith⟩, Or.inl (by linarith)⟩

theorem linked_stratum {f g h c : ℝ} (hc : c^2=1) :
    let d := mass f g h c 1 - mass f g h c (-1)
    let p := mass f g h c 1 + mass f g h c (-1)
    2*p=1+c*g ∧ 2*d=h+c*f ∧ c*(2*d-h)=f := by
  dsimp [mass]
  exact ⟨by ring,by ring,by linear_combination f*hc⟩

theorem robust_link {f h c m h' m' x y : ℝ}
    (hh : |h-h'|≤x) (hm : |m-m'|≤y) (hc : |c|=1)
    (hz : f=c*(2*m-h)) : |f-c*(2*m'-h')|≤2*y+x := by
  rw [hz,←mul_sub,abs_mul,hc,one_mul]
  rcases abs_le.mp hh with ⟨a,b⟩
  rcases abs_le.mp hm with ⟨a',b'⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gate_variance (g h f : ℝ) :
    ((1+g)^2-(h+f)^2)-((1-g)^2-(h-f)^2)=4*(g-h*f) := by ring

theorem proxy_paradox (f : ℝ) :
    Ok (3/4) f 0 (1/2) ↔ f∈Icc (-(1/4:ℝ)) (1/4) := by
  simp only [Ok, Set.mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Latent


section Transport

def spend (y d : ℝ) := max (y-d) 0
def floorFree (l u d : ℝ) := min u (max l d)

theorem min_source {y d : ℝ} (hy : 0≤y) (hd : 0≤d) :
    spend y d ∈ Icc 0 y ∧ |spend y d-y|≤d := by
  unfold spend
  have h := le_max_left (y-d) (0:ℝ)
  have g := max_le (show y-d≤y by linarith) hy
  exact ⟨⟨le_max_right _ _,g⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem needed_source {y d x : ℝ} (hx : 0≤x) (hd : |x-y|≤d) : spend y d ≤ x := by
  rcases abs_le.mp hd with ⟨a,b⟩
  exact max_le (by linarith) hx

theorem spend_mono {l u : ℝ} (hle : l≤u) (d : ℝ) : spend l d ≤ spend u d :=
  max_le_max (sub_le_sub_right hle _) le_rfl

theorem spend_convex {x y d a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    spend (a*x+b*y) d ≤ a*spend x d+b*spend y d := by
  have L : x-d≤spend x d := le_max_left _ _
  have R : y-d≤spend y d := le_max_left _ _
  have L' : 0≤spend x d := le_max_right _ _
  have R' : 0≤spend y d := le_max_right _ _
  apply max_le
  · have t := add_le_add (mul_le_mul_of_nonneg_left L ha) (mul_le_mul_of_nonneg_left R hb)
    linarith only [t,congrArg (· * d) hab]
  · exact add_nonneg (mul_nonneg ha L') (mul_nonneg hb R')

theorem free_bounds {l u d : ℝ} (h : l≤u) :
    floorFree l u d ∈ Icc l u ∧ spend (floorFree l u d) d=spend l d := by
  unfold floorFree
  refine ⟨⟨le_min h (le_max_left _ _),min_le_left _ _⟩,?_⟩
  rcases le_total d l with dl|dl
  · rw [max_eq_left dl,min_eq_right h]
  · rw [max_eq_right dl]
    unfold spend
    rw [max_eq_right (sub_nonpos.mpr (min_le_right _ _)),max_eq_right (sub_nonpos.mpr dl)]

theorem free_extension {l u d r : ℝ} (h : l≤u) (hr : r ∈ Icc 0 (u-floorFree l u d)) :
    floorFree l u d + r ∈ Icc l u ∧
    spend (floorFree l u d+r) d = spend l d + r := by
  obtain ⟨⟨a,b⟩,c⟩ := free_bounds (d:=d) h
  obtain ⟨r0,rr⟩ := hr
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [←c]
  by_cases tg : d≤floorFree l u d
  · unfold spend
    rw [max_eq_left (sub_nonneg.mpr (by linarith : d ≤ floorFree l u d + r)),
        max_eq_left (sub_nonneg.mpr tg)]
    ring
  · have eq : floorFree l u d = u := by
      unfold floorFree at tg ⊢
      exact min_eq_left (le_trans (by by_contra! he; exact tg (le_min he.le (le_max_right _ _)) : u≤d)
        (le_max_right _ _))
    have e : r=0 := by linarith
    rw [e,add_zero,add_zero]

theorem free_reduction {l u y d : ℝ} (h : l≤u) (hy : y∈Icc l u) :
    let r := max (y-floorFree l u d) 0
    r∈Icc 0 (u-floorFree l u d) ∧ y≤floorFree l u d+r ∧
      spend y d=spend l d+r := by
  dsimp only
  obtain ⟨⟨a,b⟩,c⟩ := free_bounds (d:=d) h
  obtain ⟨hy0,hy1⟩ := hy
  have d0 := le_max_left (y-floorFree l u d) (0:ℝ)
  have r : max (y-floorFree l u d) 0 ∈ Icc 0 (u-floorFree l u d) :=
    ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
  refine ⟨r,by linarith,?_⟩
  rcases le_total (floorFree l u d) y with h1|h1
  · have e : floorFree l u d+max (y-floorFree l u d) 0 = y := by
      rw [max_eq_left (sub_nonneg.mpr h1)]; ring
    have v := (free_extension h r).2
    rwa [e] at v
  · rw [max_eq_right (sub_nonpos.mpr h1),add_zero]
    exact le_antisymm (le_trans (spend_mono h1 d) c.le) (spend_mono hy0 d)

variable {I : Type} [Fintype I]
def price (a y d : I→ℝ) := ∑ i,a i*spend (y i) (d i)
def dot (a z : I→ℝ) := ∑ i,a i*z i

theorem price_mono {a x y d : I→ℝ} (ha : ∀ i,0≤a i) (hx : ∀ i,x i≤y i) :
    price a x d ≤ price a y d :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (spend_mono (hx i) _) (ha i))

theorem price_iff {a y d : I→ℝ} {B : ℝ} (ha : ∀ i,0≤a i)
    (hy : ∀ i,0 ≤ y i) (hd : ∀ i,0≤d i) :
    price a y d ≤ B ↔
    ∃ x : I→ℝ, (∀ i, x i∈Icc 0 (y i) ∧ |x i - y i|≤d i) ∧ dot a x ≤ B := by
  constructor
  · intro hp
    exact ⟨fun i => spend (y i) (d i),fun i => min_source (hy i) (hd i),hp⟩
  · rintro ⟨x,hx,hb⟩
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hb
    exact mul_le_mul_of_nonneg_left (needed_source (hx i).1.1 (hx i).2) (ha i)

theorem dual_cell {b a l r u : ℝ} (hr : r∈Icc 0 u) :
    b*r ≤ l*(a*r)+u*max (b-l*a) 0 := by
  have h := mul_le_mul_of_nonneg_left (le_max_left (b-l*a) (0:ℝ)) hr.1
  have h' := mul_le_mul_of_nonneg_right hr.2 (le_max_right (b-l*a) (0:ℝ))
  linarith

theorem dual_tight_cell {b a l r u : ℝ}
    (h : b-l*a=0 ∨ (b-l*a≥0 ∧ r=u) ∨ (b-l*a≤0 ∧ r=0)) :
    b*r = l*(a*r)+u*max (b-l*a) 0 := by
  rcases h with e|⟨h,rfl⟩|⟨h,rfl⟩
  · rw [e,max_self]
    linear_combination r*e
  · rw [max_eq_left h]
    ring
  · rw [max_eq_right h]
    ring

def dual (a b u : I→ℝ) (B l : ℝ) := l*B + ∑ i,u i*max (b i-l*a i) 0

theorem dual_bound {a b r u : I→ℝ} {B l : ℝ}
    (hl : 0≤l) (hr : ∀ i, r i ∈ Icc 0 (u i)) (hb : dot a r ≤ B) :
    dot b r ≤ dual a b u B l := by
  have h := Finset.sum_le_sum (s:=univ) fun i _ =>
    dual_cell (a:=a i) (b:=b i) (l:=l) (hr i)
  rw [sum_add_distrib, ←Finset.mul_sum] at h
  exact le_trans h (add_le_add_left (mul_le_mul_of_nonneg_left hb hl) _)

theorem dual_tight {a b r u : I→ℝ} {B l : ℝ}
    (hs : l * dot a r = l * B) (ht : ∀ i, b i-l*a i=0 ∨
      (b i-l*a i≥0 ∧ r i=u i) ∨ (b i-l*a i≤0 ∧ r i=0)) :
    dot b r = dual a b u B l := by
  have h := sum_congr (s₁:=univ) rfl (fun i _ => dual_tight_cell (ht i))
  rw [sum_add_distrib,←Finset.mul_sum] at h
  unfold dot at hs
  rw [hs] at h
  exact h

theorem robust_upper {a b y d l u : I→ℝ} {B p : ℝ}
    (hp : 0≤p) (hb : ∀ i,0 ≤ b i) (hy : ∀ i,y i ∈ Icc (l i) (u i))
    (hf : price a y d ≤ B) :
    let c := fun i => floorFree (l i) (u i) (d i)
    dot b y ≤ dot b c+dual a b (fun i => u i-c i) (B-price a l d) p := by
  intro c
  let r := fun i => max (y i-c i) 0
  have h := fun i => free_reduction (d:=d i) (le_trans (hy i).1 (hy i).2) (hy i)
  have hb' : dot a r ≤ B-price a l d := by
    unfold price at hf
    conv_lhs at hf =>
      arg 2; ext i; rw [(h i).2.2,mul_add]
    rw [sum_add_distrib] at hf
    exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans hf)
  have hu := dual_bound (b:=b) hp (fun i => (h i).1) hb'
  have hg := Finset.sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i).2.1 (hb i)
  conv_rhs at hg => arg 2; ext i; rw [mul_add]
  rw [sum_add_distrib] at hg
  exact le_trans hg (add_le_add_right hu _)

end Transport


section Downward

variable {I : Type} [Fintype I]

def feasible (a l r d : I→ℝ) (B : ℝ) : Set (I→ℝ) :=
  {z | (∀ i,z i∈Icc 0 (r i)) ∧ price a (fun i => l i + z i) d ≤ B}

theorem downward {a l r d x y : I→ℝ} {B : ℝ} (ha : ∀ i,0≤a i)
    (hx : x∈feasible a l r d B) (hy : ∀ i,y i∈Icc 0 (x i)) :
    y∈feasible a l r d B := by
  refine ⟨fun i => ⟨(hy i).1,le_trans (hy i).2 (hx.1 i).2⟩,?_⟩
  exact le_trans (price_mono ha (fun i => add_le_add_right (hy i).2 (l i))) hx.2

theorem feasible_convex {a l r d : I→ℝ} {B : ℝ} (ha : ∀ i,0≤a i) :
    Convex ℝ (feasible a l r d B) := by
  intro x hx y hy u v hu hv huv
  constructor
  · intro i
    change u*x i + v*y i ∈ Icc (0:ℝ) (r i)
    refine ⟨add_nonneg (mul_nonneg hu (hx.1 i).1) (mul_nonneg hv (hy.1 i).1),?_⟩
    calc
      _ ≤ u*r i + v*r i := add_le_add
          (mul_le_mul_of_nonneg_left (hx.1 i).2 hu) (mul_le_mul_of_nonneg_left (hy.1 i).2 hv)
      _ = r i := by rw [← add_mul,huv,one_mul]
  · have h : price a (fun i => l i+u*x i+v*y i) d ≤
        u*price a (fun i => l i+x i) d+v*price a (fun i => l i+y i) d := by
      simp only [price,Finset.mul_sum,←Finset.sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have h := spend_convex (x:=l i+x i) (y:=l i+y i) (d:=d i) hu hv huv
      have he : u*(l i+x i)+v*(l i+y i)=l i+u*x i+v*y i := by
        linear_combination l i*huv
      rw [he] at h
      linarith only [mul_le_mul_of_nonneg_left h (ha i)]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←add_assoc]
    refine le_trans h ?_
    calc
      _ ≤ u*B+v*B := add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
                              (mul_le_mul_of_nonneg_left hy.2 hv)
      _ = B := by rw [←add_mul,huv,one_mul]

def erase (S : Finset I) [DecidableEq I] (v : I→ℝ) (i : I) := if i∈S then 0 else v i

def seen (S : Finset I) (b v : I→ℝ) := ∑ i∈S,b i*|v i|

variable [DecidableEq I]

omit [Fintype I] in
theorem erase_point (S : Finset I) (v : I→ℝ) (i : I) :
    erase S (fun j => |v j|) i ∈ Icc 0 |v i| := by
  unfold erase; split
  · exact ⟨le_rfl,abs_nonneg _⟩
  · exact ⟨abs_nonneg _,le_rfl⟩

theorem spent_split (S : Finset I) (b v : I→ℝ) :
    dot b (fun i => |v i|) = seen S b v + dot b (erase S fun i => |v i|) := by
  have h := sum_add_sum_compl S (fun i => b i*|v i|)
  unfold seen dot
  rw [←h,←sum_add_sum_compl S (fun i => b i*erase S (fun j => |v j|) i)]
  have hj : (∑ i∈S,b i*erase S (fun j => |v j|) i)=0 :=
    sum_eq_zero fun i hi => by rw [erase,ite_eq_left hi,mul_zero]
  rw [hj,zero_add]
  congr 1
  exact sum_congr rfl (fun i h' => by rw [erase,ite_eq_right (Finset.mem_compl.mp h')])

theorem width_upper {a l r d b v u : I→ℝ} {B D : ℝ} (S : Finset I)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i)
    (hv : (fun i => |v i|) ∈ feasible a l r d B)
    (hu : (fun i => |u i|) ∈ feasible a l r d B)
    (hc : ∀ z∈feasible a l r d B, (∀ i∈S,z i=0) → dot b z ≤ D)
    (hs : seen S b v=seen S b u) :
    |dot b (fun i => |v i|) - dot b (fun i => |u i|)| ≤ D := by
  have h (x : I→ℝ) (hx : (fun i => |x i|) ∈ feasible a l r d B) :
      dot b (erase S fun i => |x i|) ∈ Icc 0 D :=
    ⟨sum_nonneg (fun i _ => mul_nonneg (hb i) (erase_point S x i).1),
      hc _ (downward ha hx (erase_point S x)) (fun i hi => ite_eq_left hi)⟩
  rw [spent_split S b v,spent_split S b u,hs]
  exact abs_le.mpr ⟨by linarith only [(h v hv).1,(h u hu).2],
    by linarith only [(h u hu).1,(h v hv).2]⟩

omit [DecidableEq I] [Fintype I] in
theorem directed_contrast {S : Finset I} {b v u : I→ℝ}
    (hv : ∀ i∈S,0≤v i) (hu : ∀ i∈S,0≤u i)
    (hs : (∑ i∈S,b i*v i)=∑ i∈S,b i*u i) :
    seen S b v = seen S b u := by
  calc
    _ = ∑ i∈S,b i*v i := sum_congr rfl (fun i hi => by rw [abs_of_nonneg (hv i hi)])
    _ = _ := hs
    _ = _ := sum_congr rfl (fun i hi => by rw [abs_of_nonneg (hu i hi)])

end Downward


section OddWeights

abbrev V (n : ℕ) := Fin n → ℝ

/- External input to the conditional Lean reduction: the standard
   antipodal theorem on the unit sphere, in its odd zero formulation.
   No assumption is inserted in the environment. -/
def OddZero (k : ℕ) : Prop :=
  ∀ F : V (k+1) → V k, Continuous F → (∀ x,F (-x) = - F x) →
    ∃ x, x≠0 ∧ F x=0

variable {k : ℕ} {I J T : Type} [Fintype I] [DecidableEq J] [Fintype T]

def dir (u : ℝ) : ℝ := if u<0 then -1 else 1

theorem dir_abs (u : ℝ) : |dir u|=1 := by
  unfold dir; split <;> simp

theorem dir_square (u : ℝ) : dir u * u^2 = u*|u| := by
  unfold dir
  split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (le_of_not_gt h)]; ring

def weight (H : Finset J) (p : J → V (k+1) → ℝ) (x : V (k+1)) : ℝ :=
  ∏ j∈H, (p j x)^2

def twist (H : Finset J) (p : J → V (k+1) → ℝ) (j : J) (x : V (k+1)) : ℝ :=
  if j∈H then p j x * |p j x| * weight (H.erase j) p x else 0

omit [DecidableEq J] in
theorem weight_nonneg (H : Finset J) (p : J → V (k+1) → ℝ) (x : V (k+1)) :
    0 ≤ weight H p x :=
  Finset.prod_nonneg (fun _ _ => sq_nonneg _)

omit [DecidableEq J] in
theorem weight_even (H : Finset J) (p : J → V (k+1) → ℝ)
    (ho : ∀ j x,p j (-x)= -p j x) (x : V (k+1)) :
    weight H p (-x) = weight H p x := by
  unfold weight
  exact Finset.prod_congr rfl fun i _ => by rw [ho,neg_sq]

omit [DecidableEq J] in
theorem weight_cont (H : Finset J) (p : J → V (k+1) → ℝ) (hp : ∀ j,Continuous (p j)) :
    Continuous (weight H p) :=
  continuous_finsetProd H (f:=fun j x => (p j x)^2) (fun j _ => (hp j).pow 2)

theorem twist_odd (H : Finset J) (p : J → V (k+1) → ℝ)
    (ho : ∀ j x,p j (-x)= -p j x) (j : J) (x : V (k+1)) :
    twist H p j (-x) = -twist H p j x := by
  unfold twist
  by_cases e : j∈H
  · rw [ite_eq_left e,ite_eq_left e,ho,abs_neg,weight_even _ _ ho]
    ring
  · rw [ite_eq_right e,ite_eq_right e,neg_zero]

theorem twist_cont (H : Finset J) (p : J → V (k+1) → ℝ) (hp : ∀ j,Continuous (p j)) (j : J) :
    Continuous (twist H p j) := by
  by_cases e : j∈H
  · unfold twist; simp only [e,ite_true]
    exact ((hp j).mul (hp j).abs).mul (weight_cont _ _ hp)
  · unfold twist; simp only [e,ite_false]
    exact continuous_const

theorem twist_factor {H : Finset J} {p : J → V (k+1) → ℝ} {j : J}
    {z : ℝ} (hz : j∉H → z=0) (x : V (k+1)) :
    twist H p j x*z = dir (p j x)*(weight H p x*z) := by
  by_cases h : j∈H
  · unfold twist
    rw [ite_eq_left h]
    have hw : weight H p x=(p j x)^2 * weight (H.erase j) p x :=
      (Finset.mul_prod_erase H (fun i => (p i x)^2) h).symm
    rw [hw,←dir_square]
    ring
  · rw [hz h,mul_zero,mul_zero,mul_zero]

def total (H : T → Finset J) (p : J → V (k+1) → ℝ) (x : V (k+1)) : ℝ :=
  ∑ t, weight (H t) p x

omit [DecidableEq J] in
theorem total_pos {H : T → Finset J} {p : J → V (k+1) → ℝ} {x : V (k+1)}
    (hc : ∃ t,∀ j∈H t,p j x≠0) : 0 < total H p x := by
  obtain ⟨t,h⟩ := hc
  exact sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨t,mem_univ _,prod_pos (fun j hj =>
    sq_pos_of_ne_zero (h j hj))⟩

def signedMix (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (x : V (k+1)) (i : I) : ℝ :=
  ∑ t,twist (H t) p (a i) x*z t i

omit [Fintype I] in
theorem mix_cont (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (hp : ∀ j,Continuous (p j)) (i : I) :
    Continuous (fun x => signedMix a H p z x i) :=
  continuous_finsetSum univ (f:=fun t x => twist (H t) p (a i) x*z t i)
    (fun _ _ => (twist_cont _ _ hp _).mul continuous_const)

omit [Fintype I] in
theorem mix_odd (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (hp : ∀ j x,p j (-x)= -p j x)
    (i : I) (x : V (k+1)) : signedMix a H p z (-x) i = -signedMix a H p z x i := by
  unfold signedMix
  simp_rw [twist_odd _ _ hp,neg_mul,Finset.sum_neg_distrib]

def readMix (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (A : Fin k→I→ℝ) (x : V (k+1)) (r : Fin k) :=
  ∑ i, A r i*signedMix a H p z x i

theorem read_cont (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (A : Fin k→I→ℝ) (hp : ∀ j,Continuous (p j)) :
    Continuous (readMix a H p z A) := by
  refine continuous_pi fun r => ?_
  exact continuous_finsetSum univ (f:=fun i x => A r i*signedMix a H p z x i)
    (fun i _ => continuous_const.mul (mix_cont _ _ _ _ hp _))

theorem read_odd (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (A : Fin k→I→ℝ) (hp : ∀ j x,p j (-x)= -p j x)
    (x : V (k+1)) :
    readMix a H p z A (-x) = -readMix a H p z A x := by
  funext r
  rw [Pi.neg_apply]
  unfold readMix
  simp_rw [mix_odd _ _ _ _ hp, mul_neg,Finset.sum_neg_distrib]

theorem directed_root (a : I→J) (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (z : T→I→ℝ) (A : Fin k→I→ℝ) (j₀ : J) (hu : OddZero k)
    (hp : ∀ j,Continuous (p j)) (ho : ∀ j x,p j (-x)= -p j x) :
    ∃ x, x≠0 ∧ readMix a H p z A x = 0 ∧ dir (p j₀ x) = 1 := by
  obtain ⟨x,hx,rz⟩ := hu _ (read_cont a H p z A hp) (read_odd _ _ _ _ _ ho)
  by_cases h : p j₀ x < 0
  · refine ⟨-x,neg_ne_zero.mpr hx,?_,?_⟩
    · rw [read_odd _ _ _ _ _ ho,rz,neg_zero]
    · unfold dir; rw [ho,ite_eq_right (by linarith : ¬-p j₀ x<0)]
  · exact ⟨x,hx,rz,ite_eq_right h⟩

end OddWeights


section Adaptive

variable {k : ℕ} {I J T : Type} [Fintype I] [DecidableEq J] [Fintype T]

def blend (w : T → ℝ) (z : T → I → ℝ) (i : I) : ℝ := ∑ t,w t*z t i

def alpha (H : T→Finset J) (p : J→V (k+1)→ℝ)
    (x : V (k+1)) (t : T) : ℝ := weight (H t) p x/total H p x

omit [DecidableEq J] in
theorem alpha_simplex {H : T→Finset J} {p : J→V (k+1)→ℝ}
    {x : V (k+1)} (ht : 0 < total H p x) :
    (∀ t,0≤alpha H p x t) ∧ ∑ t,alpha H p x t = 1 := by
  refine ⟨fun _ => div_nonneg (weight_nonneg _ _ _) ht.le,?_⟩
  unfold alpha
  rw [←Finset.sum_div]
  exact div_self ht.ne'

omit [Fintype I] in
theorem blend_convex {C : Set (I→ℝ)} {w : T→ℝ} {z : T→I→ℝ}
    (hc : Convex ℝ C) (hw : ∀ t,0≤w t) (hn : ∑ t,w t=1)
    (hz : ∀ t,z t ∈ C) : blend w z ∈ C := by
  have h := hc.sum_mem (fun i _ => hw i) hn (fun i _ => hz i)
  have e : blend w z = ∑ t,w t • z t := by
    funext i
    rw [Finset.sum_apply]
    simp only [blend,Pi.smul_apply,smul_eq_mul]
  exact e.symm ▸ h

omit [Fintype I] in
theorem blend_nn {w : T→ℝ} {z : T→I→ℝ} (hw : ∀ t,0≤w t) (hz : ∀ t i,0≤z t i)
    (i : I) : 0 ≤ blend w z i :=
  Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hz t i))

theorem blend_mass {w : T→ℝ} {z : T→I→ℝ} {b : I→ℝ} {D : ℝ}
    (hw : ∀ t,0≤w t) (hn : ∑ t,w t=1) (hz : ∀ t,D ≤ dot b (z t)) :
    D ≤ dot b (blend w z) := by
  have h := Finset.sum_le_sum (s:=univ) fun t _ => mul_le_mul_of_nonneg_left (hz t) (hw t)
  rw [←Finset.sum_mul,hn,one_mul] at h
  calc
    D ≤ _ := h
    _ = dot b (blend w z) := by
      simp only [dot,blend,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

omit [Fintype I] in
theorem mix_factor {a : I→J} {H : T→Finset J} {p : J→V (k+1)→ℝ}
    {z : T→I→ℝ} (hs : ∀ t i,a i∉H t → z t i=0) (x : V (k+1)) (i : I) :
    signedMix a H p z x i / total H p x =
      dir (p (a i) x) * blend (alpha H p x) z i := by
  unfold signedMix blend alpha
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [twist_factor (hs t i)]
  ring

theorem kernel_of_root {a : I→J} {H : T→Finset J} {p : J→V (k+1)→ℝ}
    {z : T→I→ℝ} {x : V (k+1)} {A : Fin k→I→ℝ}
    (hs : ∀ t i,a i∉H t → z t i=0) (hr : readMix a H p z A x=0)
    (r : Fin k) : dot (A r) (fun i => dir (p (a i) x) * blend (alpha H p x) z i) = 0 := by
  unfold dot
  simp_rw [←mix_factor hs, ←mul_div_assoc, ←Finset.sum_div]
  change readMix a H p z A x r / total H p x=0
  rw [hr,Pi.zero_apply,zero_div]

/- A k-stage measurement rule can choose each linear contrast using
   only its exact earlier replies. Inputs are deviations from a *known*
   baseline, not raw correlations. -/
def past (r : Fin k) (v : V k) (s : Fin k) := if s.val<r.val then v s else 0

def Echo (A : Fin k→V k→I→ℝ) (v : I→ℝ) (r : V k) : Prop :=
  ∀ t,r t=dot (A t (past t r)) v

theorem echo_unique {A : Fin k→V k→I→ℝ} {v : I→ℝ} {r s : V k}
    (hr : Echo A v r) (hs : Echo A v s) : r=s := by
  have e : ∀ n : ℕ, ∀ t : Fin k,t.val < n → r t = s t := by
    intro n
    induction n with
    | zero =>
      intro t h
      exact False.elim ((Nat.not_lt_zero _) h)
    | succ n ih =>
      intro t ht
      have eh : past t r = past t s := by
        funext j
        unfold past
        by_cases h : j.val<t.val
        · rw [ite_eq_left h,ite_eq_left h,ih j (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ht))]
        · rw [ite_eq_right h,ite_eq_right h]
      rw [hr t,hs t,eh]
  exact funext fun t => e k t t.isLt

theorem echo_base (A : Fin k→V k→I→ℝ) : Echo A 0 0 := by
  intro t; simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

theorem echo_kernel {A : Fin k→V k→I→ℝ} {v : I→ℝ}
    (he : ∀ t,dot (A t 0) v = 0) : Echo A v 0 := by
  intro t
  have h : past t (0 : V k) = 0 := by funext j; simp [past]
  rw [h,he,Pi.zero_apply]

/- Conditional on OddZero and a separating family p, every
   deterministic adaptive k-row protocol has a common-zero reply pair.
   H t indexes the units STILL FREE in witness t, a maps cells to units;
   j₀ is the single unit whose deviations must have the prescribed sign. -/
theorem adaptive_lower {a : I→J} {H : T→Finset J} {p : J→V (k+1)→ℝ}
    {C : Set (I→ℝ)} {b : I→ℝ} {z : T→I→ℝ} {D : ℝ}
    (A : Fin k→V k→I→ℝ) (j₀ : J)
    (hu : OddZero k) (hp : ∀ j,Continuous (p j)) (ho : ∀ j x,p j (-x)= -p j x)
    (hc : ∀ x, x≠0 → ∃ t,∀ j∈H t,p j x≠0)
    (hconv : Convex ℝ C) (hz : ∀ t,z t∈C) (hn : ∀ t i,0≤z t i)
    (hs : ∀ t i,a i∉H t → z t i=0) (hm : ∀ t,D≤dot b (z t)) :
    ∃ v : I→ℝ, (fun i => |v i|) ∈ C ∧ (∀ i,a i=j₀ → 0≤v i) ∧
      D ≤ dot b (fun i => |v i|) ∧ Echo A v 0 ∧ Echo A 0 0 := by
  obtain ⟨x,hx,hr,hp0⟩ := directed_root a H p z (fun t => A t 0) j₀ hu hp ho
  obtain ⟨aw,an⟩ := alpha_simplex (total_pos (hc x hx))
  let v : I→ℝ := fun i => dir (p (a i) x) * blend (alpha H p x) z i
  have hmag : (fun i => |v i|) = blend (alpha H p x) z := by
    funext i
    dsimp [v]
    rw [abs_mul,dir_abs,one_mul,abs_of_nonneg (blend_nn aw hn _)]
  refine ⟨v,hmag.symm ▸ blend_convex hconv aw an hz,?_,?_,
    echo_kernel (kernel_of_root hs hr),echo_base A⟩
  · intro i hi
    dsimp [v]
    rw [hi,hp0,one_mul]
    exact blend_nn aw hn _
  · rw [hmag]
    exact blend_mass aw an hm

end Adaptive


section Nodes
open Polynomial

variable {k : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def testPoly (x : V (k+1)) : Polynomial ℝ :=
  ∑ r : Fin (k+1), Polynomial.monomial r.val (x r)

def samples (n : J→ℝ) (j : J) (x : V (k+1)) := ∑ r:Fin (k+1),x r*(n j)^r.val

theorem test_coeff (x : V (k+1)) (i : Fin (k+1)) :
    (testPoly x).coeff i.val = x i := by
  unfold testPoly
  rw [finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply, Fin.val_inj]
  simp

theorem test_degree (x : V (k+1)) : (testPoly x).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ r.isLt)

omit [Fintype J] [DecidableEq J] in
theorem samples_cont (n : J→ℝ) (j : J) : Continuous (fun x : V (k+1) => samples n j x) :=
  continuous_finsetSum _ (f:=fun (r:Fin (k+1)) (x:V (k+1)) => x r*(n j)^r.val)
    (fun r _ => (continuous_apply r).mul continuous_const)

omit [Fintype J] [DecidableEq J] in
theorem samples_odd (n : J→ℝ) (j : J) (x : V (k+1)) :
    samples n j (-x)= -samples n j x := by
  simp only [samples,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

omit [DecidableEq J] in
theorem zero_count {n : J→ℝ} (hn : Function.Injective n) (x : V (k+1)) (hx : x≠0) :
    (univ.filter (fun j => samples n j x=0)).card ≤ k := by
  let S := univ.filter (fun j => samples n j x=0)
  by_contra! h
  have he : ∀ u ∈ S.image n,eval u (testPoly x)=0 := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    simp only [testPoly,eval_finsetSum,eval_monomial]
    exact (mem_filter.mp hj).2
  have hc : (testPoly x).natDegree < (S.image n).card := by
    rw [card_image_of_injective _ hn]
    exact lt_of_le_of_lt (test_degree x) h
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ he hc
  refine hx ?_
  funext i
  rw [←test_coeff x i,hz,Polynomial.coeff_zero,Pi.zero_apply]

theorem separating_cover {n : J→ℝ} (hn : Function.Injective n) (hk : k≤Fintype.card J)
    (x : V (k+1)) (hx : x≠0) :
    ∃ S : {s : Finset J // s.card=k},∀ j∈S.valᶜ,samples n j x≠0 := by
  obtain ⟨t,ht,et⟩ := exists_superset_card_eq (zero_count hn x hx) hk
  exact ⟨⟨t,et⟩,fun j hj h =>
    (Finset.mem_compl.mp hj) (ht (mem_filter.mpr ⟨mem_univ j,h⟩))⟩

end Nodes


section Bridge
variable {k : ℕ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

theorem transfer_obstruction {a : I→J} {n : J→ℝ} (hn : Function.Injective n)
    (hk : k≤Fintype.card J) (hu : OddZero k)
    {u l r d b : I→ℝ} {B D : ℝ} (ha : ∀ i,0≤u i)
    (witness : ∀ S : Finset J, S.card=k → ∃ z ∈ feasible u l r d B,
      (∀ i,a i∈S → z i=0) ∧ D≤dot b z)
    (A : Fin k→V k→I→ℝ) (j₀ : J) :
    ∃ v : I→ℝ, (fun i => |v i|) ∈ feasible u l r d B ∧
      (∀ i,a i=j₀ → 0≤v i) ∧ D ≤ dot b (fun i => |v i|) ∧ Echo A v 0 ∧ Echo A 0 0 := by
  classical
  let S := {s : Finset J // s.card=k}
  have w := fun t:S => witness t.val t.property
  choose z hz hs hD using w
  refine adaptive_lower (a:=a) (H:=fun t:S => t.valᶜ) (p:=samples n)
    (z:=z) A j₀ hu (samples_cont n) (samples_odd n) (separating_cover hn hk)
    (feasible_convex ha) hz (fun t i => ((hz t).1 i).1) ?_ hD
  intro t i h
  exact hs t i (by simpa only [Finset.mem_compl,not_not] using h)

end Bridge


section Asymmetric

theorem asym_design (f : ℝ) :
    Ok (3/4) f (19/32) (3/32) ↔
    f∈Icc (-(1/16:ℝ)) (1/4) := by
  simp only [Ok,Set.mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem triangle_defect {a x y : ℝ} (ha : 0≤a) (hx : -a≤x) (hy : -a≤y) :
    |x|+|y| ∈ Icc |x+y| (|x+y|+2*a) := by
  constructor
  · exact abs_add_le x y
  · have j := le_abs_self (x+y)
    have k := neg_le_abs (x+y)
    rcases le_total 0 x with l|l <;> rcases le_total 0 y with r|r
    · rw [abs_of_nonneg l,abs_of_nonneg r]; linarith
    · rw [abs_of_nonneg l,abs_of_nonpos r]; linarith
    · rw [abs_of_nonpos l,abs_of_nonneg r]; linarith
    · rw [abs_of_nonpos l,abs_of_nonpos r]; linarith

theorem one_sum {a x y u v : ℝ} (ha : 0≤a)
    (hx : -a≤x) (hy : -a≤y) (hu : -a≤u) (hv : -a≤v) (h : x+y=u+v) :
    |(|x|+|y|)-(|u|+|v|)| ≤ 2*a := by
  have h1 := triangle_defect ha hx hy
  have h2 := triangle_defect ha hu hv
  rw [h] at h1
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem one_axis {a b x y : ℝ} (h : a≤b)
    (hx : x∈Icc (-a) b) (hy : y∈Icc (-a) b) : |(|x|-|y|)|≤b := by
  have ax : |x|≤b := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have ay : |y|≤b := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  exact abs_le.mpr ⟨by linarith [abs_nonneg x],by linarith [abs_nonneg y]⟩

theorem orientation_ok {a b x y : ℝ} (hr : |x|+|y|=min b (2*a))
    (h : 0≤x+y) : x∈Icc (-a) b ∧ y∈Icc (-a) b := by
  have hs : |x|+|y|≤2*a := hr.le.trans (min_le_right _ _)
  have hw : |x|+|y|≤b := hr.le.trans (min_le_left _ _)
  exact ⟨⟨by linarith [neg_le_abs x,le_abs_self y],by linarith [le_abs_self x,abs_nonneg y]⟩,
         ⟨by linarith [neg_le_abs y,le_abs_self x],by linarith [le_abs_self y,abs_nonneg x]⟩⟩

theorem one_row_lower {a b : ℝ} (ha : 0≤a) (hb : a≤b) (u v : ℝ) :
    ∃ x∈Icc (-a) b, ∃ y∈Icc (-a) b, u*x+v*y=0 ∧ |x|+|y|=min b (2*a) := by
  have hd : 0≤min b (2*a) := le_min (ha.trans hb) (by linarith)
  have hz : 0≤|u|+|v| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases hz.eq_or_lt with h|h
  · have hu : u=0 := abs_eq_zero.mp (by linarith [abs_nonneg u,abs_nonneg v])
    exact ⟨min b (2*a),⟨by linarith,min_le_left _ _⟩,
           0,⟨by linarith,ha.trans hb⟩,by rw [hu]; ring, by rw [abs_of_nonneg hd,abs_zero,add_zero]⟩
  · let t := min b (2*a)/(|u|+|v|)
    let x := v*t
    let y := -u*t
    have ht : 0≤t := div_nonneg hd h.le
    have hr : |x|+|y|=min b (2*a) := by
      dsimp only [x,y]
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg ht,←add_mul,add_comm |v|]
      exact mul_div_cancel₀ _ h.ne'
    have eq : u*x+v*y=0 := by dsimp only [x,y]; ring
    rcases le_total 0 (x+y) with hy|hy
    · have k := orientation_ok hr hy
      exact ⟨x,k.1,y,k.2,eq,hr⟩
    · have hr' : |-x|+|-y|=min b (2*a) := by rw [abs_neg,abs_neg,hr]
      have k := orientation_ok hr' (by linarith)
      exact ⟨-x,k.1,-y,k.2,by linarith,hr'⟩

end Asymmetric


section Label

/- One gold label in a fresh selected stratum; g,h are known here. -/
def variance (c g h f : ℝ) := (1+c*g)^2-(h+c*f)^2
def signal (c g h d : ℝ) := c*((1+c*g)*d-h)
def law (c g h f d : ℝ) := (1+c*g+d*(h+c*f))/(2*(1+c*g))

theorem stratum_mass (c g h f d : ℝ) (hp : 0<1+c*g) :
    (1+c*g)/2*law c g h f d = mass f g h c d := by
  unfold law mass
  field_simp
  ring

theorem law_pair (c g h f : ℝ) (hp : 0<1+c*g) :
    law c g h f 1 + law c g h f (-1) = 1 := by
  unfold law
  field_simp
  ring

theorem variance_pos {c g h f : ℝ}
    (hp : 0<mass f g h c 1) (hn : 0<mass f g h c (-1)) :
    0<variance c g h f := by
  have a : 0<1+c*g+(h+c*f) := by unfold mass at hp; linarith
  have b : 0<1+c*g-(h+c*f) := by unfold mass at hn; linarith
  unfold variance
  linarith only [mul_pos a b]

theorem one_label_score {c d g h f : ℝ} (hc : c^2=1) (hd : d^2=1) :
    (1+c*g+d*(h+c*f))*(signal c g h d-f) = d*c*variance c g h f := by
  have hx : signal c g h d - f = c*(d*(1+c*g)-(h+c*f)) := by
    unfold signal
    linear_combination f*hc
  rw [hx]
  unfold variance
  linear_combination c*(1+c*g)*(h+c*f)*hd

theorem one_label_part {c d g h f : ℝ} (hc : c^2=1) (hd : d^2=1) :
    law c g h f d*(signal c g h d-f) = d*c*variance c g h f/(2*(1+c*g)) := by
  unfold law
  rw [div_mul_eq_mul_div,one_label_score hc hd]

theorem label_centered {c g h f : ℝ} (hc : c^2=1) :
    law c g h f 1*(signal c g h 1-f) + law c g h f (-1)*(signal c g h (-1)-f)=0 := by
  rw [one_label_part hc (show (1:ℝ)^2=1 by norm_num),
      one_label_part hc (show (-1:ℝ)^2=1 by norm_num)]
  ring

theorem label_unbiased {c g h f : ℝ} (hc : c^2=1) (hp : 0<1+c*g) :
    law c g h f 1*signal c g h 1 + law c g h f (-1)*signal c g h (-1)=f := by
  linarith only [label_centered (g:=g) (h:=h) (f:=f) hc,
      congrArg (· * f) (law_pair c g h f hp)]

theorem label_variance {c g h f : ℝ} (hc : c^2=1) (hp : 0<1+c*g) :
    law c g h f 1*(signal c g h 1-f)^2 +
    law c g h f (-1)*(signal c g h (-1)-f)^2 = variance c g h f := by
  rw [sq, sq (signal c g h (-1)-f),←mul_assoc,←mul_assoc (law c g h f (-1)),
      one_label_part hc (show (1:ℝ)^2=1 by norm_num),
      one_label_part hc (show (-1:ℝ)^2=1 by norm_num)]
  unfold signal
  field_simp
  linear_combination 2*(1+c*g)*variance c g h f*hc

theorem conditional_score {c g h f u : ℝ} (hc : c^2=1)
    (hp : 0<1+c*g) (hv : 0<variance c g h f) :
    law c g h f 1*(u*(signal c g h 1-f)/variance c g h f)^2+
    law c g h f (-1)*(u*(signal c g h (-1)-f)/variance c g h f)^2 =
    u^2/variance c g h f := by
  rw [div_pow,div_pow,mul_pow,mul_pow]
  field_simp
  linarith only [congrArg (u^2 * ·) (label_variance (f:=f) (h:=h) hc hp)]

theorem choose_active {g h f : ℝ} (r : ℝ)
    (ha : r=0 ∨ variance 1 g h f ≤ variance (-1) g h f)
    (hb : r=1 ∨ variance (-1) g h f ≤ variance 1 g h f) :
    r*variance 1 g h f+(1-r)*variance (-1) g h f =
      min (variance 1 g h f) (variance (-1) g h f) := by
  rcases ha with rfl|ha
  · rcases hb with h'|h'
    · norm_num at h'
    · rw [min_eq_right h'];ring
  · rcases hb with rfl|hb
    · rw [min_eq_left ha];ring
    · rw [le_antisymm ha hb, min_self];ring

theorem quadratic_remainder (g h x f r : ℝ) :
    r*variance 1 g h f+(1-r)*variance (-1) g h f+(f-x)^2 =
    r*variance 1 g h x+(1-r)*variance (-1) g h x+
      2*((1-2*r)*h-x)*(f-x) := by unfold variance; ring

theorem label_gap_sign (g h x : ℝ) :
    variance 1 g h x - variance (-1) g h x = 4*(g-h*x) := by
  unfold variance; ring

theorem center_again {p q a b f : ℝ} (hp : p+q=1)
    (hm : p*a+q*b=f) (x : ℝ) :
    p*(a-x)^2 + q*(b-x)^2 = p*(a-f)^2 + q*(b-f)^2+(f-x)^2 := by
  linear_combination 2*(f-x)*hm+(x^2-f^2)*hp

theorem route_rescale {b v Z V d : ℝ} (hv : 0<v) (hb : 0 < |b|) (hz : 0<Z)
    (hw : v^2=V) :
    let r := |b| *v/Z
    r*(b/r)^2*(V+2*d)=Z*(|b| *v)+2*Z*(|b| /v*d) := by
  dsimp only
  rw [←hw, div_pow,←sq_abs b]
  field_simp

variable {I : Type} [Fintype I]

theorem route_probability {b v : I→ℝ} {Z : ℝ}
    (hs : ∑ i,|b i| *v i=Z) (hz : 0<Z) : ∑ i, |b i| *v i/Z=1 := by
  rw [← Finset.sum_div,hs,div_self hz.ne']

theorem support_upper {b v V d : I→ℝ} {Z : ℝ}
    (hv : ∀ i,0<v i) (hb : ∀ i,0 < |b i|) (hz : 0<Z) (hw : ∀ i,(v i)^2=V i)
    (hs : ∑ i,|b i| *v i=Z) (ht : ∑ i, |b i| /v i*d i ≤ 0) :
    let r := fun i => |b i| *v i/Z
    (∑ i, r i*(b i/r i)^2*(V i+2*d i)) ≤ Z^2 := by
  intro r
  have e := Finset.sum_congr (s₁:=univ) rfl (fun i _ =>
    route_rescale (d:=d i) (hv i) (hb i) hz (hw i))
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hs] at e
  change (∑ i, r i*(b i/r i)^2*(V i+2*d i))=_ at e
  rw [e]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤2*Z by positivity) ht]

theorem info_lower {w t s : I→ℝ} {N Z : ℝ} (hn : 0<N) (hw : ∀ i,0≤w i)
    (hc : ∑ i,w i*t i*s i=Z) (hs : ∑ i,w i*(s i)^2≤N) :
    Z^2/N ≤ ∑ i,w i*(t i)^2 := by
  have h := Finset.sum_le_sum (s:=univ) (fun i _ =>
    (show 2*N*Z*(w i*t i*s i) ≤ N^2*(w i*(t i)^2)+Z^2*(w i*(s i)^2)
      by linarith only [mul_nonneg (hw i) (sq_nonneg (N*t i-Z*s i))]))
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,hc] at h
  apply (div_le_iff₀ hn).mpr
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [h,mul_le_mul_of_nonneg_left hs (sq_nonneg Z)]

end Label

end XCal
end
#print axioms XCal.mass_total
#print axioms XCal.score_c
#print axioms XCal.score_d
#print axioms XCal.score_cd
#print axioms XCal.cells_inverse
#print axioms XCal.mass_ok
#print axioms XCal.lift_cell
#print axioms XCal.old_given_truth
#print axioms XCal.comparator_gap
#print axioms XCal.sign_match
#print axioms XCal.projection
#print axioms XCal.add_cap
#print axioms XCal.abs_projection
#print axioms XCal.linked_stratum
#print axioms XCal.robust_link
#print axioms XCal.gate_variance
#print axioms XCal.proxy_paradox
#print axioms XCal.min_source
#print axioms XCal.needed_source
#print axioms XCal.spend_mono
#print axioms XCal.spend_convex
#print axioms XCal.free_bounds
#print axioms XCal.free_extension
#print axioms XCal.free_reduction
#print axioms XCal.price_mono
#print axioms XCal.price_iff
#print axioms XCal.dual_cell
#print axioms XCal.dual_tight_cell
#print axioms XCal.dual_bound
#print axioms XCal.dual_tight
#print axioms XCal.robust_upper
#print axioms XCal.downward
#print axioms XCal.feasible_convex
#print axioms XCal.erase_point
#print axioms XCal.spent_split
#print axioms XCal.width_upper
#print axioms XCal.directed_contrast
#print axioms XCal.dir_abs
#print axioms XCal.dir_square
#print axioms XCal.weight_nonneg
#print axioms XCal.weight_even
#print axioms XCal.weight_cont
#print axioms XCal.twist_odd
#print axioms XCal.twist_cont
#print axioms XCal.twist_factor
#print axioms XCal.total_pos
#print axioms XCal.mix_cont
#print axioms XCal.mix_odd
#print axioms XCal.read_cont
#print axioms XCal.read_odd
#print axioms XCal.directed_root
#print axioms XCal.alpha_simplex
#print axioms XCal.blend_convex
#print axioms XCal.blend_nn
#print axioms XCal.blend_mass
#print axioms XCal.mix_factor
#print axioms XCal.kernel_of_root
#print axioms XCal.echo_unique
#print axioms XCal.echo_base
#print axioms XCal.echo_kernel
#print axioms XCal.adaptive_lower
#print axioms XCal.test_coeff
#print axioms XCal.test_degree
#print axioms XCal.samples_cont
#print axioms XCal.samples_odd
#print axioms XCal.zero_count
#print axioms XCal.separating_cover
#print axioms XCal.transfer_obstruction
#print axioms XCal.asym_design
#print axioms XCal.triangle_defect
#print axioms XCal.one_sum
#print axioms XCal.one_axis
#print axioms XCal.orientation_ok
#print axioms XCal.one_row_lower
#print axioms XCal.stratum_mass
#print axioms XCal.law_pair
#print axioms XCal.variance_pos
#print axioms XCal.one_label_score
#print axioms XCal.one_label_part
#print axioms XCal.label_centered
#print axioms XCal.label_unbiased
#print axioms XCal.label_variance
#print axioms XCal.conditional_score
#print axioms XCal.choose_active
#print axioms XCal.quadratic_remainder
#print axioms XCal.label_gap_sign
#print axioms XCal.center_again
#print axioms XCal.route_rescale
#print axioms XCal.route_probability
#print axioms XCal.support_upper
#print axioms XCal.info_lower
