import Std

/-! A matched-session counterfactual is not recoverable from a single pair.
The alphabet is loss, correct, inverted. Probabilities in this file are rational.
-/
namespace PairReset
set_option maxHeartbeats 3200000

inductive F where
  | drop | ok | flip
  deriving DecidableEq

def marginal (s p : Rat) : F → Rat
  | .drop => 1 - s
  | .ok => s * (1-p)
  | .flip => s * p

def pair (s p l : Rat) (i j : F) : Rat :=
  (1-l)*marginal s p i*marginal s p j +
    (if i=j then l*marginal s p i else 0)

def convex (t x y : Rat) := t*x + (1-t)*y

/-- A finite mixture of strictly interior, better-than-random sensors
sharing a common copy probability l. Both margins and all cells retained. -/
inductive Population (l : Rat) : (F → Rat) → (F → F → Rat) → Prop
  | sensor (s p : Rat) (hs : 0 < s ∧ s < 1) (hp : 0 < p ∧ p < 1/2) :
      Population l (marginal s p) (pair s p l)
  | mix {f g K H} (t : Rat) (h : 0 ≤ t ∧ t ≤ 1)
        (hf : Population l f K) (hg : Population l g H) :
      Population l (fun i => convex t (f i) (g i))
        (fun i j => convex t (K i j) (H i j))

theorem square_nn (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h h
    grind

theorem mix_nn {t x y : Rat} (ht : 0 ≤ t ∧ t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ convex t x y := by
  have h : 0 ≤ 1-t := by grind
  exact Rat.add_nonneg (Rat.mul_nonneg ht.1 hx) (Rat.mul_nonneg h hy)

theorem mix_pos {t x y : Rat} (ht : 0 ≤ t ∧ t ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < convex t x y := by
  by_cases ht' : 0 < t
  · have h : 0 ≤ 1-t := by grind
    have := Rat.mul_nonneg h (Rat.le_of_lt hy)
    have := Rat.mul_pos ht' hx
    unfold convex; grind
  · have hz : t=0 := by grind
    unfold convex; grind

/-- The centered variance constraint on the first symbol. -/
def slackD (l : Rat) (m : F → Rat) (K : F → F → Rat) :=
  K .drop .drop - l*m .drop - (1-l)*(m .drop/2 - 1/16)

/-- Excess of clean over inverted conditional on a flipped reference,
after removing the copy diagonal. -/
def slackF (l : Rat) (m : F → Rat) (K : F → F → Rat) :=
  K .flip .ok - K .flip .flip + l*m .flip

theorem variance_nn {l : Rat} (hl : l ≤ 1) {m K} (h : Population l m K) :
    0 ≤ slackD l m K := by
  induction h with
  | sensor s p hs hp =>
    have h1 : 0 ≤ 1-l := by grind
    have := Rat.mul_nonneg h1 (square_nn (1-s-1/4))
    simp only [slackD,pair,marginal,ite_true]; grind
  | mix t ht a b ia ib =>
    have := mix_nn ht ia ib
    unfold convex slackD at *
    grind

theorem imbalance_pos {l : Rat} (hl : l < 1) {m K} (h : Population l m K) :
    0 < slackF l m K := by
  induction h with
  | sensor s p hs hp =>
    have h1 : 0 < 1-l := by grind
    have h2 : 0 < 1-2*p := by grind
    have := Rat.mul_pos h1 (Rat.mul_pos (Rat.mul_pos hs.1 hp.1) (Rat.mul_pos hs.1 h2))
    simp [slackF,pair,marginal]; grind
  | mix t ht a b ia ib =>
    have := mix_pos ht ia ib
    unfold convex slackF at *
    grind

def Nominal (l L : Rat) :=
  Population l (marginal (3/4) (1/8)) (pair (3/4) (1/8) L)

theorem visible_upper {l L : Rat} (hl : l ≤ 1) (h : Nominal l L) : l ≤ L := by
  have := variance_nn hl h
  simp only [slackD,pair,marginal,ite_true] at *
  grind

theorem visible_lower {l L : Rat} (hl : l < 1) (h : Nominal l L) :
    25*(L-l) < 9*(1-l) := by
  have := imbalance_pos hl h
  simp [slackF,pair,marginal] at this
  grind

structure Two where
  a : Rat
  b : Rat
  t : Rat

def Two.avg (X : Two) (f : Rat → Rat) := convex X.t (f X.a) (f X.b)
def Two.valid (X : Two) (hi : Rat) :=
  (0 < X.a ∧ X.a < hi) ∧ (0 < X.b ∧ X.b < hi) ∧ (0 ≤ X.t ∧ X.t ≤ 1)

theorem two_point {u m v : Rat} (hm : 0 < m ∧ m < u)
    (hv : 0 ≤ v ∧ v < m*(u-m)) :
    ∃ X : Two, X.valid u ∧ X.avg (fun x => x) = m ∧ X.avg (fun x => x*x) = m*m+v := by
  have hu : 0 < u-m := by grind
  have hv1 := (Rat.div_lt_iff hu).mpr hv.2
  have hv0 : 0 ≤ v/(u-m) := by
    have h := Rat.div_mul_cancel (a:=v) (Rat.ne_of_gt hu)
    by_cases hh : v/(u-m) < 0
    · have := Rat.mul_lt_mul_of_pos_right hh hu
      grind
    · grind
  let d := (m+v/(u-m))/2
  have hd : 0 < d := by unfold d; grind
  have hdm : d < m := by unfold d; grind
  have hdu : v < d*(u-m) := (Rat.div_lt_iff hu).mp (by unfold d; grind)
  let z := v/d
  have hzd : z*d=v := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have hz : 0 ≤ z := by
    by_cases hh : z < 0
    · have := Rat.mul_lt_mul_of_pos_right hh hd; grind
    · grind
  have hzu : z < u-m := (Rat.div_lt_iff hd).mpr (by grind)
  have hdz : 0 < d+z := by grind
  let t := z/(d+z)
  have ht : t*(d+z)=z := Rat.div_mul_cancel (Rat.ne_of_gt hdz)
  have ht0 : 0 ≤ t := by
    by_cases hh : t < 0
    · have := Rat.mul_lt_mul_of_pos_right hh hdz; grind
    · grind
  have ht1 : t < 1 := (Rat.div_lt_iff hdz).mpr (by grind)
  refine ⟨⟨m-d,m+z,t⟩, ?_, ?_, ?_⟩
  · simp only [Two.valid]; grind
  · simp only [Two.avg,convex]; grind
  · simp only [Two.avg,convex]
    have hmul : t*(d+z)*(d-z-2*m)=z*(d-z-2*m) := by rw [ht]
    grind


def independent (X Y : Two) (f : Rat → Rat → Rat) :=
  X.avg (fun s => Y.avg (f s))

theorem product_sensor (l : Rat) (X Y : Two) (hx : X.valid 1) (hy : Y.valid (1/2)) :
    Population l (fun i => independent X Y (fun s p => marginal s p i))
      (fun i j => independent X Y (fun s p => pair s p l i j)) := by
  exact .mix X.t hx.2.2
    (.mix Y.t hy.2.2 (.sensor _ _ hx.1 hy.1) (.sensor _ _ hx.1 hy.2.1))
    (.mix Y.t hy.2.2 (.sensor _ _ hx.2.1 hy.1) (.sensor _ _ hx.2.1 hy.2.1))

def ds : F → Rat
  | .drop => 1
  | _ => 0

def bs : F → Rat
  | .drop => -1
  | .ok => 1
  | .flip => 0

def cs : F → Rat
  | .drop => 0
  | .ok => -1
  | .flip => 1

theorem form (s p : Rat) (i : F) :
    marginal s p i = ds i + (bs i + cs i*p)*s := by
  cases i <;> simp only [ds,bs,cs,marginal] <;> grind

theorem avg_marginal (X Y : Two) (m n : Rat)
    (hx : X.avg (fun z => z) = m) (hy : Y.avg (fun z => z) = n) (i : F) :
    independent X Y (fun s p => marginal s p i) = marginal m n i := by
  simp only [independent,form,Two.avg,convex]
  unfold Two.avg convex at hx hy
  grind

theorem avg_product (X Y : Two) (m n M N : Rat)
    (hx : X.avg (fun z => z) = m) (hy : Y.avg (fun z => z) = n)
    (h2x : X.avg (fun z => z*z) = M) (h2y : Y.avg (fun z => z*z) = N) (i j : F) :
    independent X Y (fun s p => marginal s p i*marginal s p j) =
    ds i*ds j + (ds i*(bs j + cs j*n) + ds j*(bs i + cs i*n))*m +
      (bs i*bs j+(bs i*cs j+bs j*cs i)*n+cs i*cs j*N)*M := by
  simp only [independent,form,Two.avg,convex]
  unfold Two.avg convex at hx hy h2x h2y
  grind


theorem avg_pair (X Y : Two) (l : Rat) (i j : F) :
    independent X Y (fun s p => pair s p l i j) =
    (1-l)*independent X Y (fun s p => marginal s p i*marginal s p j) +
    (if i=j then l*independent X Y (fun s p => marginal s p i) else 0) := by
  by_cases h : i=j
  · simp only [pair,h,ite_true,independent,Two.avg,convex]; grind
  · simp only [pair,h,ite_false,independent,Two.avg,convex]; grind

theorem nominal_product (X Y : Two) (r : Rat)
    (hx : X.avg (fun z => z) = 3/4) (hy : Y.avg (fun z => z) = 1/8)
    (h2x : X.avg (fun z => z*z) = 3/4*(3/4)+3*r/16)
    (h2y : Y.avg (fun z => z*z) = 1/8*(1/8)+7*r/(16*(3+r))) (hr : 0 ≤ r)
    (i j : F) :
    independent X Y (fun s p => marginal s p i*marginal s p j) = pair (3/4) (1/8) r i j := by
  rw [avg_product X Y _ _ _ _ hx hy h2x h2y i j]
  have hd : 0 < 16*(3+r) := by grind
  have := Rat.div_mul_cancel (a:=7*r) (Rat.ne_of_gt hd)
  cases i <;> cases j <;> simp [ds,bs,cs,pair,marginal] <;> grind

theorem sharp_construct {l L r : Rat} (hr : 0 ≤ r ∧ 25*r < 9)
    (hL : L=l+(1-l)*r) : Nominal l L := by
  have hs : 0 ≤ 3*r/16 ∧ 3*r/16 < (3/4)*(1-3/4) := by grind
  have hd : 0 < 16*(3+r) := by grind
  have hp : 0 ≤ 7*r/(16*(3+r)) ∧ 7*r/(16*(3+r)) < (1/8)*(1/2-1/8) := by
    constructor
    · by_cases h : 7*r/(16*(3+r)) < 0
      · have := (Rat.div_lt_iff hd).mp h; grind
      · grind
    · exact (Rat.div_lt_iff hd).mpr (by grind)
  obtain ⟨X,hx,ex,xx⟩ := two_point (m:=3/4) (u:=1) (by grind) hs
  obtain ⟨Y,hy,ey,yy⟩ := two_point (m:=1/8) (u:=1/2) (by grind) hp
  have h1 : (fun i => independent X Y (fun s p => marginal s p i)) = marginal (3/4) (1/8) := by
    funext i
    exact avg_marginal X Y _ _ ex ey i
  have h2 : (fun i j => independent X Y (fun s p => pair s p l i j)) =
      pair (3/4) (1/8) L := by
    funext i j
    rw [avg_pair,nominal_product X Y r ex ey xx yy hr.1 i j,avg_marginal X Y _ _ ex ey i]
    unfold pair
    split <;> grind
  have h := product_sensor l X Y hx hy
  rw [h1,h2] at h
  exact h

theorem sharp_visible {l L : Rat} (hl : 0 ≤ l ∧ l < 1) :
    Nominal l L ↔ l ≤ L ∧ 25*(L-l) < 9*(1-l) := by
  constructor
  · intro h
    exact ⟨visible_upper (Rat.le_of_lt hl.2) h,visible_lower hl.2 h⟩
  · intro h
    have hd : 0 < 1-l := by grind
    let r := (L-l)/(1-l)
    have hrl : r*(1-l)=L-l := Rat.div_mul_cancel (Rat.ne_of_gt hd)
    have hr0 : 0 ≤ r := by
      by_cases hh : r<0
      · have := Rat.mul_lt_mul_of_pos_right hh hd; grind
      · grind
    have hr1 : 25*r < 9 := by
      exact Rat.lt_of_mul_lt_mul_right (c:=1-l) (by grind) (Rat.le_of_lt hd)
    exact sharp_construct (r:=r) ⟨hr0,hr1⟩ (by grind)

theorem endpoint_one (L : Rat) (hL : L ≤ 1) : Nominal 1 L ↔ L = 1 := by
  constructor
  · intro h; have := visible_upper (by grind) h; grind
  · intro h; rw [h]; exact Population.sensor _ _ (by grind) (by grind)

theorem ambiguous_half : Nominal (1/3) (1/2) ∧ Nominal (1/2) (1/2) := by
  constructor <;> apply (sharp_visible (by grind)).mpr <;> grind

theorem strong_apparent {l L : Rat} (hl : 0 ≤ l ∧ l < 1)
    (h : Nominal l L) (hL : 369/625 ≤ L) : 9/25 < l := by
  have := (sharp_visible hl).mp h
  grind


def composed (l r : Rat) := l+(1-l)*r

/-- A radial second moment r, then an ordinary whole-symbol copy. -/
theorem radial_compose (s p l r : Rat) (i j : F) :
    (1-l)*pair s p r i j + (if i=j then l*marginal s p i else 0) =
    pair s p (composed l r) i j := by
  unfold pair composed
  split <;> grind

theorem residual_ambiguity :
    composed (1/3) (1/10) = composed (2/5) 0 ∧
    composed 0 (1/10) = composed (1/10) 0 ∧
    (1:Rat)/3 < 9/25 ∧ (9:Rat)/25 < 2/5 := by
  unfold composed; grind

def twoGroups (l k : Rat) (i j : F) :=
  convex (1/2) (pair (3/4) (1/8) l i j) (pair (3/4) (1/8) (composed k (1/9)) i j)

/-- Hidden groups r=0 and r=1/9, with otherwise equal pooled margins.
Both have exactly the same reset table (set both copy rates to zero).
The entire keep tables agree, although unweighted copy means straddle the switch. -/
theorem group_ambiguity (i j : F) :
    twoGroups (7/12) (1/8) i j = twoGroups (1/36) (3/4) i j ∧
    twoGroups (7/12) (1/8) i j = twoGroups (25/68) (25/68) i j ∧
    ((7:Rat)/12+1/8)/2 < 9/25 ∧ (9:Rat)/25 < (1/36+3/4)/2 := by
  unfold twoGroups convex pair composed
  split <;> grind

end PairReset
