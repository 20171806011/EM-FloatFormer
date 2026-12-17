import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Modular certificates for the side-pilot experiment. No parent project imports. -/
noncomputable section
namespace Pilot

section Kernel

variable {u v w x h c a z b g : ℝ}

def P (g : ℝ) := (1+g)/2
def N (g : ℝ) := (1-g)/2
def B0 (g : ℝ) := max 1 (1/2+g)
def B1 (g : ℝ) := max 1 (3*g/(1+g))

theorem pilot_pos (hg : 0≤g) (he : g<1) : 0<N g ∧ N g ≤ P g ∧ P g < 1 := by
  unfold P N
  constructor
  · linarith
  constructor <;> linarith

theorem packet (u w : ℝ) :
    (1+u/2)/2 * (1+w)/2 + (1-u/2)/2 * (1-w)/2 = (1+w*u/2)/2 := by ring

/-- Likelihood of fixed z,y conditional on t,v; optional pilot factored out.
    a is the command on this branch. -/
def atom (z y a c t v : ℝ) :=
  (1+z*t/2)/2 * (1+y*v*(1/2+c*a*t/4))/2

theorem joint_quarter (z y a c : ℝ) :
    (atom z y a c 1 1 + atom z y a c 1 (-1) +
     atom z y a c (-1) 1 + atom z y a c (-1) (-1))/4=1/4 := by
  unfold atom;ring

theorem t_mean (z y a c : ℝ) :
    atom z y a c 1 1 + atom z y a c 1 (-1) -
     atom z y a c (-1) 1 - atom z y a c (-1) (-1)=z/2 := by
  unfold atom;ring

theorem v_mean (z y a c : ℝ) :
    atom z y a c 1 1 - atom z y a c 1 (-1) +
     atom z y a c (-1) 1 - atom z y a c (-1) (-1)=y*(1/2+c*a*z/8) := by
  unfold atom;ring

def conditional (hz caz u v y : ℝ) :=
  1/5*((1-hz/2*u)/2)+4/5*((1-y*(1/2+caz/8)*v)/2)

def mean (u v : ℝ) := (u+v)/2
def debt (u v : ℝ) := 1-(u-v)/2
def score (hz caz m d : ℝ) := hz*m + caz - (4+caz)*d

theorem normalization (hz caz up un vp vn : ℝ) :
   6-20*((conditional hz caz up vp 1+conditional hz caz un vn (-1))/2)
     =score hz caz (mean up un) (debt vp vn) := by
   unfold conditional score mean debt
   ring

theorem score_bound (hp : v≤1) (hn : -1≤w) (ha : -1≤a) :
    score h a u (debt v w) ≤ h*u+a-3*debt v w := by
  have h₀ : 0 ≤ debt v w := by unfold debt; linarith
  unfold score
  nlinarith only [mul_nonneg (show 0≤1+a by linarith) h₀]

theorem flipped_cost {p q r s : ℝ} (hp : p≤1) (hs : -1≤s) (h : q=r) :
    1 ≤ debt p q + debt r s := by
  unfold debt;linarith

theorem harmless_decoder (p u v h : ℝ) :
    p*((1-h*u)/2)+(1-p)*((1-h*v)/2)
      = (1-h*(p*u+(1-p)*v))/2 := by ring

end Kernel

section SameHistory

variable {g x u v r s a b w : ℝ}

/-- The two slots at action +1 are relaxed to the full interval. -/
def slot (x u a : ℝ) := (-1≤u ∧ u≤1 ∧ a=1) ∨ (u=1-2*x ∧ a= -1)
def vertex (x u v : ℝ) :=
  (u≤1 ∧ v≤1) ∨ (u≤1+x ∧ v≤x-1) ∨ (u≤ -x ∧ v≤2-x)

theorem row_majorant (hu : slot x u a) (hv : slot x v b) :
    vertex x ((u-v+a-b)/2) ((u-v-a+b)/2) := by
  rcases hu with ⟨hu,hu',rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hv with ⟨hv,hv',rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨by linarith,by linarith⟩
  · exact .inr (.inl ⟨by linarith,by linarith⟩)
  · exact .inr (.inr ⟨by linarith,by linarith⟩)
  exact .inl ⟨by linarith,by linarith⟩

def left (g x : ℝ) := P g*(1-x)
def right (g x : ℝ) := N g*(1+x)
def extra (g x : ℝ) := g*x*(1-x)-2*(N g)^2

theorem weights (hg : 0≤g) (he : g≤1) (hx : 0≤x) (hy : x≤1/2) :
    0<left g x ∧ 0≤right g x ∧ 0<P g ∧ 0≤N g := by
  have hp : 0<P g := by unfold P;linarith
  have hq : 0≤N g := by unfold N;linarith
  exact ⟨mul_pos hp (by linarith),mul_nonneg hq (by linarith),hp,hq⟩

theorem dual_plus (hg : 0≤g) (he : g≤1) (hx : 0≤x) (hy : x≤1/2)
    (hv : vertex x u v) :
    left g x*P g*(u-1)+right g x*N g*(v-1) ≤ max 0 (extra g x) := by
  obtain ⟨hl,hr,hp,hq⟩ := weights hg he hx hy
  have applyL := fun {d e : ℝ} (h : d≤e) =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (mul_nonneg hl.le hp.le)
  have applyR := fun {d e : ℝ} (h : d≤e) =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (mul_nonneg hr hq)
  rcases hv with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · apply le_trans _ (le_max_left _ _)
    linarith only [applyL h,applyR k]
  · refine le_trans (add_le_add (applyL h) (applyR k)) ?_
    apply le_trans _ (le_max_right _ _)
    unfold extra left right P N
    exact le_of_eq (by ring)
  refine le_trans (add_le_add (applyL h) (applyR k)) ?_
  apply le_trans _ (le_max_left _ _)
  have hn := mul_nonneg hg (mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith))
  unfold left right P N
  linarith only [hn]

theorem dual_minus (hg : 0≤g) (he : g≤1) (hx : 0≤x) (hy : x≤1/2)
    (hv : vertex x u v) :
    left g x*N g*(u-1)+right g x*P g*(v-1) ≤ 0 := by
  obtain ⟨hl,hr,hp,hq⟩ := weights hg he hx hy
  have applyL := fun {d e : ℝ} (h : d≤e) =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (mul_nonneg hl.le hq)
  have applyR := fun {d e : ℝ} (h : d≤e) =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (mul_nonneg hr hp.le)
  rcases hv with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · linarith only [applyL h,applyR k]
  · refine le_trans (add_le_add (applyL h) (applyR k)) ?_
    unfold left right
    linarith only [mul_nonneg hp.le hq]
  refine le_trans (add_le_add (applyL h) (applyR k)) ?_
  unfold left right
  exact le_of_eq (by ring)

theorem extra_cap (hg : 0≤g) (he : g≤1) (hx : 0≤x) (hy : x≤1/2) :
    max 0 (extra g x) ≤ (left g x+right g x)*(B0 g-1) := by
  obtain ⟨hl,hr,_,_⟩ := weights hg he hx hy
  have h₀ : 0≤B0 g-1 := sub_nonneg.mpr (le_max_left _ _)
  apply max_le (mul_nonneg (by linarith only [hl,hr]) h₀)
  calc
    extra g x ≤ (1-g/2)*(g-1/2) := by
      unfold extra N
      linarith only [mul_nonneg hg (sq_nonneg (x-1/2))]
    _ ≤ (1-g/2)*(B0 g-1) :=
      mul_le_mul_of_nonneg_left (by linarith only [show 1/2+g≤B0 g from le_max_right _ _])
        (by linarith only [he])
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ h₀
      unfold left right P N
      linarith only [mul_le_mul_of_nonneg_left hy hg]

/-- Pilot dual certificate after normalizing the common sign and ordering the two sides. -/
theorem hidden_cap (hg : 0≤g) (he : g≤1) (hx : 0≤x) (hy : x≤1/2)
    (h₁ : vertex x u v) (h₂ : vertex x r s)
    (h₃ : w ≤ P g*u+N g*r) (h₄ : w ≤ N g*v+P g*s) :
    w ≤ B0 g := by
  obtain ⟨hl,hr,_,_⟩ := weights hg he hx hy
  have h₅ := mul_le_mul_of_nonneg_left h₃ hl.le
  have h₆ := mul_le_mul_of_nonneg_left h₄ hr
  have h₇ := dual_plus hg he hx hy h₁
  have h₈ := dual_minus hg he hx hy h₂
  have h₉ := extra_cap hg he hx hy
  have hl' : left g x * (P g+N g)=left g x := by unfold P N;ring
  have hr' : right g x * (P g+N g)=right g x := by unfold P N;ring
  exact le_of_mul_le_mul_left (by linarith only [h₅,h₆,h₇,h₈,h₉,hl',hr'])
    (show 0<left g x+right g x by linarith only [hl,hr])

end SameHistory

section CollisionTrade

variable {g x y u v r s w : ℝ}

theorem antipodal (hg : 0≤g) (hu : u≤s) (hv : -v≤s)
    (hp : w≤P g*u+N g*v) (hn : w≤ -(N g*u+P g*v)) :
    w ≤ g*s := by
  unfold P N at hp hn
  linarith only [hp,hn,mul_le_mul_of_nonneg_left hu hg,mul_le_mul_of_nonneg_left hv hg]

theorem same_calibration (hu : u≤1) (hp : w≤u+v) (hn : w≤u-v) : w≤1 := by
  linarith

theorem full_pilot (hg : 0≤g) (hu : u≤1) (hv : v≤1) (hx : x≤1) (hy : -y≤1)
    (hp : w≤P g*(u+x)+N g*(v+y)) (hn : w≤N g*(u-x)+P g*(v-y)) :
    w ≤ 1+g := by
  unfold P N at hp hn
  linarith only [hu,hv,hp,hn,mul_le_mul_of_nonneg_left hx hg,mul_le_mul_of_nonneg_left hy hg]

theorem single_row_width (hx : -1≤x) (hy : y≤1) :
    (1+(y-u)/2)+(1+(u-x)/2)≤3 := by linarith

theorem hidden_three (hg : 0≤g) (hs : s+r≤3)
    (hp : w≤s) (hn : w≤g*r) : w≤3*g/(1+g) := by
  apply (le_div_iff₀ (by linarith : 0<1+g)).mpr
  linarith only [mul_le_mul_of_nonneg_left hs hg,mul_le_mul_of_nonneg_left hp hg,hn]

theorem double_diagonal (hg : 0≤g) (hs : s+r≤3)
    (hp : w≤g*s) (hn : w≤g*r) : w≤3*g/2 := by
  linarith only [mul_le_mul_of_nonneg_left hs hg,hp,hn]

theorem two_labels (hp : w≤1+x) (hn : w≤1-x) : w≤1 := by linarith

theorem pilot_nested (hg : 0≤g) (he : g≤1) :
    1≤B0 g ∧ B0 g ≤ B1 g ∧ B1 g ≤ 3/2 ∧ B1 g ≤ 1+g ∧
    3*g/2 ≤ B0 g ∧ 2*g≤1+g ∧ 1+g≤2 := by
  have h : 0<1+g := by linarith
  unfold B0 B1
  have h₀ : (1:ℝ)/2+g≤ max 1 (3*g/(1+g)) := by
    rcases le_total g (1/2) with hd|hd
    · exact le_trans (by linarith only [hd]) (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ h).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hd)]
  refine ⟨le_max_left _ _,max_le (le_max_left _ _) h₀,max_le (by norm_num) ?_,
    max_le (by linarith) ?_,le_trans ?_ (le_max_right _ _),by linarith,by linarith⟩
  · apply (div_le_iff₀ h).mpr
    linarith only [he]
  · apply (div_le_iff₀ h).mpr
    linarith only [sq_nonneg (g-1/2)]
  linarith only [he]

theorem threshold (hg : 0≤g) (he : g≤1/2) : B0 g=1 ∧ B1 g=1 := by
  constructor
  · exact max_eq_left (by linarith)
  apply max_eq_left
  apply (div_le_iff₀ (show 0<1+g by linarith)).mpr
  linarith

theorem premium (hg : 1/2<g) (he : g<1) :
    B1 g-B0 g=(1-g)*(g-1/2)/(1+g) ∧ B0 g<B1 g := by
  have h : 0<1+g := by linarith
  have hh : 0<(1-g)*(g-1/2) := mul_pos (by linarith) (by linarith)
  have hl : 1/2+g<3*g/(1+g) := (lt_div_iff₀ h).mpr (by linarith only [hh])
  unfold B0 B1
  rw [max_eq_right (show 1≤1/2+g by linarith),max_eq_right (show 1≤3*g/(1+g) by linarith)]
  exact ⟨by field_simp;ring,hl⟩

def mid (g : ℝ) := 3*(1-g)/(1+g)

theorem balanced (hg : 1/2<g) (he : g<1) :
    0<mid g ∧ mid g<1 ∧ 1+(1-mid g)/2=B1 g ∧ g*(1+(mid g+1)/2)=B1 g := by
  have h : 0<1+g := by linarith
  unfold mid B1
  rw [max_eq_right (show 1≤3*g/(1+g) from (le_div_iff₀ h).mpr (by linarith))]
  exact ⟨div_pos (by linarith) h,(div_lt_iff₀ h).mpr (by linarith),
    by field_simp; ring,by field_simp;ring⟩

theorem pilot_table (g : ℝ) :
    P g*(3/2)+N g*(-1/2)=1/2+g := by unfold P N;ring

theorem diagonal_table (g s : ℝ) : P g*s+N g*(-s)=g*s := by unfold P N;ring

end CollisionTrade

section LastCut

variable {g x y z a b c w : ℝ}

/-- The three rows of a useful two-to-one panel must each have small output debt. -/
theorem three_debts (hx : -1≤x) (hz : z≤1)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hp : 1<1+(z-y)/2-3*(c+b)/2)
    (hn : 1<1+(y-x)/2-3*(b+a)/2) :
    x<y ∧ y<z ∧ a+b+c<2/3 := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem shared_self (x : ℝ) : debt x x=1 := by unfold debt;ring

theorem four_cells {a b c d e : Fin 4} (h₁ : a≠b) (h₂ : a≠c) (h₃ : a≠d)
    (h₄ : b≠c) (h₅ : b≠d) (h₆ : c≠d) (h₇ : e≠b) (h₈ : e≠d) :
    e=a ∨ e=c := by omega

structure LastPair where
  pos : Fin 4
  neg : Fin 4

def apart (u v w : LastPair) :=
  ∀ p ∈ [u,v,w], ∀ q ∈ [u,v,w], p.pos≠q.neg

def level (f : Fin 4 → ℝ) (p : LastPair) := mean (f p.pos) (f p.neg)
def loss (f : Fin 4 → ℝ) (p : LastPair) := debt (f p.pos) (f p.neg)

theorem must_separate {u v w : LastPair} (f : Fin 4 → ℝ) (hf : ∀ i,-1≤f i ∧ f i≤1)
    (hs : loss f u+loss f v+loss f w < 2/3) : apart u v w := by
  have hn (p : LastPair) : 0≤loss f p := by
    unfold loss debt;linarith only [(hf p.pos).2,(hf p.neg).1]
  intro p hp q hq he
  have hi (p q : LastPair) (hy : p.pos=q.neg) : 1≤loss f q+loss f p :=
    flipped_cost (hf q.pos).2 (hf p.neg).1 (congrArg f hy.symm)
  have hj (p : LastPair) (hy : p.pos=p.neg) : loss f p=1 := by
    rw [loss,hy,shared_self]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq <;> rw [hp,hq] at he
  all_goals
    first
    | have hh := hj _ he
      linarith only [hh,hs,hn u,hn v,hn w]
    | have hh := hi _ _ he
      linarith only [hh,hs,hn u,hn v,hn w]

theorem lower_gap {u v w : LastPair} (f : Fin 4 → ℝ) (hf : ∀ i,-1≤f i ∧ f i≤1)
    (hs : apart u v w) (hz : level f v < level f w) :
    level f v - level f u ≤ 1 := by
  by_contra! hh
  unfold level mean at hh hz
  have hp : f u.pos < f v.pos := by linarith only [hh,(hf v.neg).2,(hf u.neg).1]
  have hn : f u.neg < f v.neg := by linarith only [hh,(hf v.pos).2,(hf u.pos).1]
  have hp' : u.pos≠v.pos := fun he => hp.ne (congrArg f he)
  have hn' : u.neg≠v.neg := fun he => hn.ne (congrArg f he)
  have hu : u∈[u,v,w] := by simp
  have hv : v∈[u,v,w] := by simp
  have hw : w∈[u,v,w] := by simp
  have h₁ := four_cells (hs u hu u hu) hp' (hs u hu v hv)
    (hs v hv u hu).symm hn' (hs v hv v hv) (hs w hw u hu) (hs w hw v hv)
  have h₂ := four_cells (hs u hu u hu).symm hn' (hs v hv u hu).symm
    (hs u hu v hv) hp' (hs v hv v hv).symm (hs u hu w hw).symm (hs v hv w hw).symm
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] at hz <;> linarith

theorem terminal_four {u v w : LastPair} (f : Fin 4 → ℝ) (hf : ∀ i,-1≤f i ∧ f i≤1)
    (hs : apart u v w) (hx : level f u < level f v) (hz : level f v < level f w) :
    level f v - level f u ≤ 1 ∧ level f w - level f v ≤ 1 := by
  have hr : apart w v u := by
    intro p hp q hq
    have rev (r : LastPair) (h : r∈[w,v,u]) : r∈[u,v,w] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      rcases h with rfl|rfl|rfl <;> simp
    exact hs p (rev p hp) q (rev q hq)
  refine ⟨lower_gap f hf hs hz,?_⟩
  have hi : level (fun i => -f i) v < level (fun i => -f i) u := by
    unfold level mean at *
    linarith only [hx]
  have h := lower_gap (fun i => -f i) (fun i => ⟨by linarith [(hf i).2],by linarith [(hf i).1]⟩)
    hr hi
  unfold level mean at *
  linarith only [h]

theorem limited_antipodal (hg : 0≤g) (he : g≤1) (hd : x-y≤1)
    (hw : w≤g*(1+(x-y)/2)) : w≤B0 g := by
  apply le_trans _ (pilot_nested hg he).2.2.2.2.1
  exact le_trans hw (by linarith only [mul_le_mul_of_nonneg_left hd hg])

/-- Aggregated terminal obstruction for the high-price pair. -/
theorem terminal_cap {l m h : LastPair} (f t : Fin 4 → ℝ)
    (hf : ∀ i,-1≤f i ∧ f i≤1) (ht : ∀ i,-1≤t i ∧ t i≤1)
    (hg : 0≤g) (he : g≤1)
    (hp : 1<1+(level f h-level f m)/2-3*(loss t h+loss t m)/2)
    (hn : 1<1+(level f m-level f l)/2-3*(loss t m+loss t l)/2)
    (hw : w≤g*(1+(level f h-level f m)/2) ∨ w≤g*(1+(level f m-level f l)/2)) :
    w ≤ B0 g := by
  have hx : -1≤level f l := by unfold level mean;linarith only [(hf l.pos).1,(hf l.neg).1]
  have hz : level f h≤1 := by unfold level mean;linarith only [(hf h.pos).2,(hf h.neg).2]
  have ha (p : LastPair) : 0≤loss t p := by
    unfold loss debt;linarith only [(ht p.pos).2,(ht p.neg).1]
  obtain ⟨h₁,h₂,h₃⟩ := three_debts hx hz (ha l) (ha m) (ha h) hp hn
  obtain ⟨h₄,h₅⟩ := terminal_four f hf (must_separate t ht h₃) h₁ h₂
  exact hw.elim (limited_antipodal hg he h₅) (limited_antipodal hg he h₄)

theorem five_supply (h : 0≤x) (h' : x≤1) :
    -1≤2*x-1 ∧ 2*x-1≤1 ∧ mean 1 (2*x-1)=x := by
  unfold mean; exact ⟨by linarith,by linarith,by ring⟩

theorem random_write (h : -1≤x) (h' : x≤1) :
    0≤(1+x)/2 ∧ (1+x)/2≤1 ∧ (1+x)/2*1+(1-(1+x)/2)*(-1)=x := by
  exact ⟨by linarith,by linarith,by ring⟩

end LastCut

section Consequences
variable {g t w : ℝ}

theorem payoff_peak (hg : 1/2≤g) (ht : t^2=3) :
    7/2-2*t-(B1 g-B0 g)=(1+g-t)^2/(1+g) := by
  have h : 0<1+g := by linarith
  unfold B0 B1
  rw [max_eq_right (show 1≤1/2+g by linarith),
      max_eq_right (show 1≤3*g/(1+g) from (le_div_iff₀ h).mpr (by linarith))]
  field_simp
  linarith only [ht]

theorem explicit_exchange :
    B0 (3/4)=5/4 ∧ B1 (3/4)=9/7 ∧
    (6-B0 (3/4))/20-(6-B1 (3/4))/20=1/560 := by
  norm_num [B0,B1,max_def]

theorem dual_baseline (g w : ℝ) :
    ((6-w)/20-(6-2)/20=(2-w)/20) ∧
    ((6-w)/20-(6-(1+g))/20=(1+g-w)/20) := by
  constructor <;> ring

theorem late_bypass (g u : ℝ) :
    P g*(u+1)+N g*(u-1)=u+g := by unfold P N;ring

end Consequences

section Rigidity

variable {g s r x y z u v a b : ℝ}

/-- Equality in the width trade pins both widths.  r faces the merged pair. -/
theorem sharp_widths (hg : 1/2<g) (hs : s+r≤3) (hp : 3*g/(1+g)≤s)
    (hn : 3*g/(1+g)≤g*r) : s=3*g/(1+g) ∧ r=3/(1+g) := by
  have gp : 0<g := by linarith
  have h : 0<1+g := by linarith
  have hr : 3/(1+g) ≤ r := by
    apply le_of_mul_le_mul_left _ gp
    rw [← mul_div_assoc, mul_comm g 3]
    exact hn
  have hi : 3*g/(1+g)+3/(1+g)=3 := by field_simp;ring
  constructor <;> linarith only [hs,hp,hr,hi]

/-- With negative-product merged, the singleton row is on the positive side. -/
theorem sharp_panel (hg : 1/2<g) (hx : -1≤x) (hz : z≤1)
    (hp : 3*g/(1+g)≤1+(z-y)/2) (hn : 3*g/(1+g)≤g*(1+(y-x)/2)) :
    x= -1 ∧ z=1 ∧ y=mid g := by
  obtain ⟨hs,hr⟩ := sharp_widths hg (single_row_width (u:=y) hx hz) hp hn
  have hi : 3*g/(1+g)+3/(1+g)=3 := by
    have h : 0<1+g := by linarith
    field_simp;ring
  have hm : mid g=2*(3/(1+g))-3 := by
    have h : 0<1+g := by linarith
    unfold mid
    field_simp;ring
  exact ⟨by linarith,by linarith,by linarith⟩

/-- For an antipodal collision the two pilot-conditioned scores must be opposite extrema. -/
theorem sharp_collision (hg : 0<g) (hu : u≤s) (hv : -v≤s)
    (hp : g*s≤P g*u+N g*v) (hn : g*s≤ -(N g*u+P g*v)) :
    u=s ∧ v= -s := by
  have h' : 2*s≤u-v := by
    apply le_of_mul_le_mul_left _ hg
    unfold P N at hp hn
    linarith only [hp,hn]
  constructor <;> linarith only [h',hu,hv]

theorem sharp_pilot (hg : 0≤g) (he : g<1) (hu : u≤s) (hv : v≤s)
    (hw : s≤P g*u+N g*v) : u=s ∧ v=s := by
  obtain ⟨hn,hp,_⟩ := pilot_pos hg he
  have ha : P g*u ≤ P g*s := mul_le_mul_of_nonneg_left hu (lt_of_lt_of_le hn hp).le
  have hb : N g*v ≤ N g*s := mul_le_mul_of_nonneg_left hv hn.le
  have hs : P g*s+N g*s=s := by unfold P N;ring
  constructor
  · apply le_antisymm hu
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le hn hp)
    linarith only [hw,hb,hs]
  · apply le_antisymm hv
    apply le_of_mul_le_mul_left _ hn
    linarith only [hw,ha,hs]

theorem sharp_debt (ha : 0≤a) (hb : 0≤b) (h : s≤s-3*(a+b)/2) :
    a=0 ∧ b=0 := by constructor <;> linarith

theorem sharp_fifth (hx : 0<x) (hu : u=1 ∨ u= -1) (hv : v≤1)
    (hm : mean u v=x) : u=1 ∧ v=2*x-1 := by
  unfold mean at hm
  rcases hu with h|h
  · exact ⟨h,by linarith⟩
  linarith

end Rigidity
end Pilot
end
#print axioms Pilot.pilot_pos
#print axioms Pilot.packet
#print axioms Pilot.joint_quarter
#print axioms Pilot.t_mean
#print axioms Pilot.v_mean
#print axioms Pilot.normalization
#print axioms Pilot.score_bound
#print axioms Pilot.flipped_cost
#print axioms Pilot.harmless_decoder
#print axioms Pilot.row_majorant
#print axioms Pilot.weights
#print axioms Pilot.dual_plus
#print axioms Pilot.dual_minus
#print axioms Pilot.extra_cap
#print axioms Pilot.hidden_cap
#print axioms Pilot.antipodal
#print axioms Pilot.same_calibration
#print axioms Pilot.full_pilot
#print axioms Pilot.single_row_width
#print axioms Pilot.hidden_three
#print axioms Pilot.double_diagonal
#print axioms Pilot.two_labels
#print axioms Pilot.pilot_nested
#print axioms Pilot.threshold
#print axioms Pilot.premium
#print axioms Pilot.balanced
#print axioms Pilot.pilot_table
#print axioms Pilot.diagonal_table
#print axioms Pilot.three_debts
#print axioms Pilot.shared_self
#print axioms Pilot.four_cells
#print axioms Pilot.must_separate
#print axioms Pilot.lower_gap
#print axioms Pilot.terminal_four
#print axioms Pilot.limited_antipodal
#print axioms Pilot.terminal_cap
#print axioms Pilot.five_supply
#print axioms Pilot.random_write
#print axioms Pilot.payoff_peak
#print axioms Pilot.explicit_exchange
#print axioms Pilot.dual_baseline
#print axioms Pilot.late_bypass
#print axioms Pilot.sharp_widths
#print axioms Pilot.sharp_panel
#print axioms Pilot.sharp_collision
#print axioms Pilot.sharp_pilot
#print axioms Pilot.sharp_debt
#print axioms Pilot.sharp_fifth
