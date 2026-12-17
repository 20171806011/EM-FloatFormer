import Std

/-!
Two reads with an optional calibration symbol.  Formal scope: the rational
reduced-tree model, supporting inequalities, attainable resource region,
and hard-profile criterion.  See PROOF.md for the transcript reduction.
-/

namespace SharedNoise
set_option maxHeartbeats 2000000

structure Law where
  a : Rat
  p : Rat
  a0 : 0 < a
  a1 : a < 1
  p0 : 0 < p
  p2 : 2 * p < 1

def Law.e (l : Law) := 1 - l.a
def Law.g (l : Law) := l.a * (1/2 - l.p)
def Law.A (l : Law) := 1/2 - l.g
def Law.b (l : Law) := l.a * (1 - l.p)
def Law.d (l : Law) := l.a * l.p

theorem epos (l : Law) : 0 < l.e := by
  have := l.a1
  unfold Law.e; grind

theorem gpos (l : Law) : 0 < l.g := by
  have := l.p2
  exact Rat.mul_pos l.a0 (by grind)

theorem bpos (l : Law) : 0 < l.b := by
  have := l.p2
  exact Rat.mul_pos l.a0 (by grind)

theorem dpos (l : Law) : 0 < l.d := Rat.mul_pos l.a0 l.p0

theorem law_sum (l : Law) : l.e + l.b + l.d = 1 := by
  unfold Law.e Law.b Law.d; grind

theorem law_skew (l : Law) : l.a / 2 - l.d = l.g := by
  unfold Law.d Law.g; grind

theorem good_minus_bad (l : Law) : l.b - l.d = 2 * l.g := by
  unfold Law.b Law.d Law.g; grind

theorem inv_cancel (z q : Rat) (hq : 0 < q) : q * (z/q) = z := by
  rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hq)]

theorem div_nn {z q : Rat} (hz : 0 ≤ z) (hq : 0 < q) : 0 ≤ z/q := by
  apply Rat.le_of_mul_le_mul_left _ hq
  rw [inv_cancel z q hq]; grind

theorem div_le_one {z q : Rat} (hz : z ≤ q) (hq : 0 < q) : z/q ≤ 1 := by
  apply Rat.le_of_mul_le_mul_left _ hq
  rw [inv_cancel z q hq]; grind

inductive Timing where | feedback | reserve | batch
  deriving DecidableEq

/-- Coordinates x = fresh gain/g + 2 * shared gain, y = shared gain/p,
    c = uniform-pair mean number of acquisitions minus one. -/
structure Point where
  x : Rat
  y : Rat
  c : Rat
  deriving DecidableEq, Repr

def raw (l : Law) (s f c : Rat) : Point := ⟨f/l.g + 2*s, s/l.p, c⟩
def Point.shared (P : Point) (l : Law) := l.p * P.y
def Point.fresh (P : Point) (l : Law) := l.g * (P.x - 2 * l.p * P.y)
def UnitI (u : Rat) : Prop := 0 ≤ u ∧ u ≤ 1

theorem raw_shared (l : Law) (s f c : Rat) : (raw l s f c).shared l = s :=
  inv_cancel s l.p l.p0

theorem raw_fresh (l : Law) (s f c : Rat) : (raw l s f c).fresh l = f := by
  have h1 := inv_cancel s l.p l.p0
  have h2 := inv_cancel f l.g (gpos l)
  unfold Point.fresh raw; dsimp; grind

def Support (l : Law) (m : Timing) (P : Point) : Prop :=
  P.x ≤ l.e ∧ P.y ≤ l.a ∧ P.x + P.y ≤ P.c ∧
  (m ≠ .feedback → l.a * P.x + l.e * P.y ≤ l.e * l.a) ∧
  (m = .batch → l.a * P.x + l.e * P.y ≤ l.e * l.a * P.c)

def idle (l : Law) : Point := raw l (-l.g) (-l.g) (-1)

theorem idle_x (l : Law) : (idle l).x = -1 - 2 * l.g := by
  have h := inv_cancel (-l.g) l.g (gpos l)
  have h2 : -l.g / l.g = -1 := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (gpos l) <;> grind
  unfold idle raw; dsimp; grind

theorem idle_y (l : Law) : (idle l).y ≤ 0 := by
  have h := inv_cancel (-l.g) l.p l.p0
  have h2 := gpos l
  apply Rat.le_of_mul_le_mul_left _ l.p0
  unfold idle raw; dsimp; grind

theorem idle_support (l : Law) (m : Timing) : Support l m (idle l) := by
  have he := epos l
  have ha := l.a0
  have hg := gpos l
  have hx := idle_x l
  have hy := idle_y l
  have h1 := Rat.mul_le_mul_of_nonneg_left (show (idle l).x ≤ -1 by grind) (Rat.le_of_lt ha)
  have h2 := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt he)
  have h3 := Rat.mul_le_mul_of_nonneg_right (show l.e ≤ 1 by unfold Law.e; grind) (Rat.le_of_lt ha)
  have h4 := Rat.mul_pos he ha
  have hc : (idle l).c = -1 := rfl
  unfold Support; rw [hc]; grind

/-- D first. u is the retry frequency conditional on loss, and v the correcting
    pilot frequency conditional on a visible data receipt. -/
def dataCost (l : Law) (m : Timing) (u v : Rat) :=
  if m = .batch then u + v else l.e * u + l.a * v

def data (l : Law) (m : Timing) (u v : Rat) : Point :=
  ⟨l.e * u, l.a * v, dataCost l m u v⟩

def Allowed (m : Timing) (u v : Rat) : Prop :=
  UnitI u ∧ UnitI v ∧ (m ≠ .feedback → u + v ≤ 1)

theorem data_gain_S (l : Law) (m : Timing) (u v : Rat) :
    (data l m u v).shared l = l.d * v := by
  unfold Point.shared data Law.d; dsimp; grind

theorem data_gain_F (l : Law) (m : Timing) (u v : Rat) :
    (data l m u v).fresh l = l.g * l.e * u - 2 * l.g * l.d * v := by
  unfold Point.fresh data Law.d; dsimp; grind

theorem data_support (l : Law) (m : Timing) (u v : Rat) (ha : Allowed m u v) :
    Support l m (data l m u v) := by
  obtain ⟨⟨hu0,hu1⟩, ⟨hv0,hv1⟩, hsum⟩ := ha
  have he := epos l
  have hp := l.a0
  have h1 := Rat.mul_le_mul_of_nonneg_left hu1 (Rat.le_of_lt he)
  have h2 := Rat.mul_le_mul_of_nonneg_left hv1 (Rat.le_of_lt hp)
  have h3 := Rat.mul_le_mul_of_nonneg_right (show l.e ≤ 1 by unfold Law.e; grind) hu0
  have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt l.a1) hv0
  unfold Support data; dsimp
  refine ⟨by grind, by grind, ?_, ?_, ?_⟩
  · unfold dataCost; split <;> grind
  · intro hm
    have := Rat.mul_le_mul_of_nonneg_left (hsum hm) (Rat.le_of_lt (Rat.mul_pos he hp))
    grind
  · intro hm
    unfold dataCost; rw [ite_eq_left hm]; grind

/-- R first. z,w,v select D on a lost, clean, flipped pilot; r is the
    frequency of D and inverted display conditional on a flipped pilot. -/
def second (l : Law) (z w v : Rat) : Rat :=
  l.e * z + l.b * w + l.d * v

def pilotS (l : Law) (w v r : Rat) :=
  l.d * (r + (1 - v)/2) - l.b * (1 - w)/2

def pilotF (l : Law) (z w v r : Rat) :=
  l.g * (second l z w v - 1) - 2 * l.g * l.d * r

def pilot (l : Law) (m : Timing) (z w v r : Rat) : Point :=
  raw l (pilotS l w v r) (pilotF l z w v r)
    (if m = .batch then 1 else second l z w v)

theorem pilot_x (l : Law) (m : Timing) (z w v r : Rat) :
    (pilot l m z w v r).x = l.e * (z - 1) + 2 * l.b * (w - 1) := by
  have h := inv_cancel (pilotF l z w v r) l.g (gpos l)
  have hx : (pilotF l z w v r) / l.g = second l z w v - 1 - 2 * l.d * r := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (gpos l) <;>
      rw [h] <;> unfold pilotF <;> grind
  unfold pilot raw; dsimp; rw [hx]
  have hsum := law_sum l
  unfold pilotS second; grind

theorem pilot_y (l : Law) (m : Timing) (z w v r : Rat) (hw : w ≤ 1) (hr : r ≤ v) :
    (pilot l m z w v r).y ≤ l.a * ((1 + v)/2) := by
  apply Rat.le_of_mul_le_mul_left _ l.p0
  unfold pilot raw; dsimp; rw [inv_cancel _ _ l.p0]
  have h1 := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt (dpos l))
  have h2 := Rat.mul_le_mul_of_nonneg_left hw (Rat.le_of_lt (bpos l))
  unfold pilotS; unfold Law.d at *
  grind

theorem pilot_support (l : Law) (m : Timing) (z w v r : Rat)
    (hz : z ≤ 1) (hw : w ≤ 1) (hv : v ≤ 1) (hr : r ≤ v) :
    Support l m (pilot l m z w v r) := by
  have hx := pilot_x l m z w v r
  have hy := pilot_y l m z w v r hw hr
  have he := epos l
  have ha := l.a0
  have hz' := Rat.mul_le_mul_of_nonneg_left hz (Rat.le_of_lt he)
  have hw' := Rat.mul_le_mul_of_nonneg_left hw (Rat.le_of_lt (bpos l))
  have hv' := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt ha)
  have hx' : (pilot l m z w v r).x ≤ 0 := by grind
  have hy' : (pilot l m z w v r).y ≤ l.a := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hx' (Rat.le_of_lt ha)
  have h2 := Rat.mul_le_mul_of_nonneg_left hy' (Rat.le_of_lt he)
  have hc : (pilot l m z w v r).c = (if m = .batch then 1 else second l z w v) := rfl
  unfold Support; rw [hc]
  refine ⟨by grind, hy', ?_, fun _ => by grind, ?_⟩
  · split
    · have := l.a1; grind
    · have h3 := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt (gpos l))
      have hb : l.g = l.b - l.a / 2 := by unfold Law.g Law.b; grind
      have hd : l.d = l.a / 2 - l.g := by unfold Law.d Law.g; grind
      rw [hb] at h3
      unfold second
      rw [hd, hb]
      grind
  · intro hm
    rw [ite_eq_left hm]; grind

def blend (t : Rat) (P Q : Point) : Point :=
  ⟨t * P.x + (1-t) * Q.x, t * P.y + (1-t) * Q.y, t * P.c + (1-t) * Q.c⟩

theorem blend_shared (l : Law) (t : Rat) (P Q : Point) :
    (blend t P Q).shared l = t * P.shared l + (1-t) * Q.shared l := by
  unfold Point.shared blend; dsimp; grind

theorem blend_fresh (l : Law) (t : Rat) (P Q : Point) :
    (blend t P Q).fresh l = t * P.fresh l + (1-t) * Q.fresh l := by
  unfold Point.fresh blend; dsimp; grind

theorem blend_support (l : Law) (m : Timing) (t : Rat) (P Q : Point)
    (ht : UnitI t) (hP : Support l m P) (hQ : Support l m Q) :
    Support l m (blend t P Q) := by
  obtain ⟨ha, hb⟩ := ht
  have hc : 0 ≤ 1 - t := by grind
  obtain ⟨hp1,hp2,hp3,hp4,hp5⟩ := hP
  obtain ⟨hq1,hq2,hq3,hq4,hq5⟩ := hQ
  unfold Support blend; dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hp1 ha
    have h2 := Rat.mul_le_mul_of_nonneg_left hq1 hc
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left hp2 ha
    have h2 := Rat.mul_le_mul_of_nonneg_left hq2 hc
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left hp3 ha
    have h2 := Rat.mul_le_mul_of_nonneg_left hq3 hc
    grind
  · intro hm
    have h1 := Rat.mul_le_mul_of_nonneg_left (hp4 hm) ha
    have h2 := Rat.mul_le_mul_of_nonneg_left (hq4 hm) hc
    grind
  · intro hm
    have h1 := Rat.mul_le_mul_of_nonneg_left (hp5 hm) ha
    have h2 := Rat.mul_le_mul_of_nonneg_left (hq5 hm) hc
    grind

/-- Rational convex envelope of reduced trees. The pilot constructor even
    relaxes the reservation restrictions on z,w,v, which cannot improve
    the useful frontier. -/
inductive Reduced (l : Law) (m : Timing) : Point → Prop where
  | none : Reduced l m (idle l)
  | d (u v : Rat) (h : Allowed m u v) : Reduced l m (data l m u v)
  | r (z w v r : Rat) (hz : UnitI z) (hw : UnitI w) (hv : UnitI v)
      (hr : 0 ≤ r ∧ r ≤ v) : Reduced l m (pilot l m z w v r)
  | mix (t : Rat) (ht : UnitI t) (P Q : Point) (hP : Reduced l m P)
      (hQ : Reduced l m Q) : Reduced l m (blend t P Q)

theorem all_support {l : Law} {m : Timing} {P : Point} (h : Reduced l m P) :
    Support l m P := by
  induction h with
  | none => exact idle_support l m
  | d u v h => exact data_support l m u v h
  | r z w v r hz hw hv hr => exact pilot_support l m z w v r hz.2 hw.2 hv.2 hr.2
  | mix t ht P Q _ _ ih1 ih2 => exact blend_support l m t P Q ht ih1 ih2

def Meets (l : Law) (P : Point) (s f ρ : Rat) : Prop :=
  s ≤ P.shared l ∧ f ≤ P.fresh l ∧ P.c ≤ ρ

theorem downward (l : Law) (P : Point) (s f ρ : Rat) (h : Meets l P s f ρ) :
    (raw l s f ρ).x ≤ P.x ∧ (raw l s f ρ).y ≤ P.y ∧ P.c ≤ ρ := by
  obtain ⟨hs,hf,hc⟩ := h
  have h1 := inv_cancel s l.p l.p0
  have h2 := inv_cancel f l.g (gpos l)
  unfold Point.shared at hs
  unfold Point.fresh at hf
  have h3 : f/l.g ≤ P.x - 2*l.p*P.y := by
    apply Rat.le_of_mul_le_mul_left _ (gpos l); rw [h2]; exact hf
  unfold raw; dsimp
  refine ⟨by grind, ?_, hc⟩
  apply Rat.le_of_mul_le_mul_left _ l.p0; rw [h1]; exact hs

theorem necessary (l : Law) (m : Timing) (P : Point) (s f ρ : Rat)
    (hr : Reduced l m P) (hm : Meets l P s f ρ) : Support l m (raw l s f ρ) := by
  obtain ⟨hx,hy,hc⟩ := downward l P s f ρ hm
  have h1 := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt l.a0)
  have h2 := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt (epos l))
  have h3 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.mul_pos (epos l) l.a0))
  obtain ⟨h4,h5,h6,h7,h8⟩ := all_support hr
  have h9 : (raw l s f ρ).c = ρ := rfl
  unfold Support; rw [h9]
  refine ⟨by grind, by grind, by grind, ?_, ?_⟩
  · intro h; have := h7 h; grind
  · intro h; have := h8 h; grind

theorem data_scaled (l : Law) (u v : Rat) :
    l.a * (l.e * u) + l.e * (l.a * v) = l.e * l.a * (u + v) := by grind

theorem allowed_for (l : Law) (m : Timing) (P : Point)
    (hx : 0 ≤ P.x) (hy : 0 ≤ P.y) (hr : Support l m P) :
    Allowed m (P.x/l.e) (P.y/l.a) := by
  obtain ⟨hu,hv,_,h,_⟩ := hr
  have he := epos l
  have ha := l.a0
  refine ⟨⟨div_nn hx he, div_le_one hu he⟩,⟨div_nn hy ha, div_le_one hv ha⟩, ?_⟩
  intro hm
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos he ha)
  rw [←data_scaled, inv_cancel P.x _ he, inv_cancel P.y _ ha, Rat.mul_one]
  exact h hm

theorem data_fits (l : Law) (m : Timing) (P : Point) (hr : Support l m P) :
    dataCost l m (P.x/l.e) (P.y/l.a) ≤ P.c := by
  unfold dataCost; split
  · rename_i hm
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (epos l) l.a0)
    rw [←data_scaled, inv_cancel P.x _ (epos l), inv_cancel P.y _ l.a0]
    exact hr.2.2.2.2 hm
  · rw [inv_cancel P.x _ (epos l), inv_cancel P.y _ l.a0]
    exact hr.2.2.1

def policy (l : Law) (m : Timing) (s f ρ : Rat) :=
  data l m ((raw l s f ρ).x / l.e) ((raw l s f ρ).y / l.a)

theorem policy_shared (l : Law) (m : Timing) (s f ρ : Rat) :
    (policy l m s f ρ).shared l = s := by
  unfold Point.shared policy data; dsimp
  rw [inv_cancel _ _ l.a0]
  exact raw_shared l s f ρ

theorem policy_fresh (l : Law) (m : Timing) (s f ρ : Rat) :
    (policy l m s f ρ).fresh l = f := by
  unfold Point.fresh policy data; dsimp
  rw [inv_cancel _ _ l.a0, inv_cancel _ _ (epos l)]
  exact raw_fresh l s f ρ

theorem sufficient (l : Law) (m : Timing) (s f ρ : Rat) (hs : 0 ≤ s) (hf : 0 ≤ f)
    (hr : Support l m (raw l s f ρ)) :
    Reduced l m (policy l m s f ρ) ∧ Meets l (policy l m s f ρ) s f ρ := by
  have hx : 0 ≤ (raw l s f ρ).x := by
    have := div_nn hf (gpos l)
    unfold raw; dsimp; grind
  have hy : 0 ≤ (raw l s f ρ).y := div_nn hs l.p0
  refine ⟨Reduced.d _ _ (allowed_for l m _ hx hy hr), ?_⟩
  unfold Meets
  rw [policy_shared, policy_fresh]
  exact ⟨Rat.le_refl, Rat.le_refl, data_fits l m (raw l s f ρ) hr⟩

theorem exact_region (l : Law) (m : Timing) (s f ρ : Rat) (hs : 0 ≤ s) (hf : 0 ≤ f) :
    (∃ P, Reduced l m P ∧ Meets l P s f ρ) ↔ Support l m (raw l s f ρ) := by
  constructor
  · rintro ⟨P,h1,h2⟩; exact necessary l m P s f ρ h1 h2
  · intro h; exact ⟨_, sufficient l m s f ρ hs hf h⟩

/-- Reciprocal scaling constants for common gain t in both modes. -/
def Law.X (l : Law) := 1 / l.g + 2
def Law.Y (l : Law) := 1 / l.p
def Law.H (l : Law) := l.a * l.X + l.e * l.Y
def Law.topX (l : Law) := l.e / l.X
def Law.topY (l : Law) := l.a / l.Y
def Law.slope (l : Law) := 1 / (l.X + l.Y)
def Law.theta (l : Law) := l.e * l.a / l.H

theorem div_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt hy)
  rw [inv_cancel x y hy]; grind

theorem xpos (l : Law) : 0 < l.X := by
  have := div_pos (by decide : (0 : Rat) < 1) (gpos l)
  unfold Law.X; grind

theorem ypos (l : Law) : 0 < l.Y := div_pos (by decide) l.p0

theorem hpos (l : Law) : 0 < l.H := by
  have h1 := Rat.mul_pos l.a0 (xpos l)
  have h2 := Rat.mul_pos (epos l) (ypos l)
  unfold Law.H; grind

theorem slope_pos (l : Law) : 0 < l.slope := by
  have hx := xpos l; have hy := ypos l
  exact div_pos (by decide) (by grind)

theorem theta_pos (l : Law) : 0 < l.theta :=
  div_pos (Rat.mul_pos (epos l) l.a0) (hpos l)

theorem theta_eq (l : Law) : l.a * (l.X * l.theta) + l.e * (l.Y * l.theta) = l.e * l.a := by
  have h : l.H * l.theta = l.e * l.a := inv_cancel _ _ (hpos l)
  unfold Law.H at h; grind

theorem theta_lt_x (l : Law) : l.X * l.theta < l.e := by
  have h1 := theta_eq l
  have h2 := Rat.mul_pos (epos l) (Rat.mul_pos (ypos l) (theta_pos l))
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt l.a0); grind

theorem theta_lt_y (l : Law) : l.Y * l.theta < l.a := by
  have h1 := theta_eq l
  have h2 := Rat.mul_pos l.a0 (Rat.mul_pos (xpos l) (theta_pos l))
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (epos l)); grind

theorem theta_lt_U (l : Law) : l.theta < min l.topX l.topY := by
  have hx : l.theta < l.topX := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (xpos l))
    unfold Law.topX; rw [inv_cancel _ _ (xpos l)]
    exact theta_lt_x l
  have hy : l.theta < l.topY := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (ypos l))
    unfold Law.topY; rw [inv_cancel _ _ (ypos l)]
    exact theta_lt_y l
  rw [Rat.min_def]; split <;> assumption

theorem theta_lt_slope (l : Law) : l.theta < l.slope := by
  have hx := xpos l; have hy := ypos l
  have hp : 0 < l.X + l.Y := by grind
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt hp)
  unfold Law.slope; rw [inv_cancel _ _ hp]
  have h1 := theta_lt_x l
  have h2 := theta_lt_y l
  have h3 : l.e + l.a = 1 := by unfold Law.e; grind
  grind

theorem diag_x (l : Law) (t ρ : Rat) : (raw l t t ρ).x = l.X * t := by
  unfold raw Law.X; dsimp
  rw [Rat.div_def, Rat.div_def]; grind

theorem diag_y (l : Law) (t ρ : Rat) : (raw l t t ρ).y = l.Y * t := by
  unfold raw Law.Y; dsimp
  rw [Rat.div_def, Rat.div_def]; grind

theorem diag_support (l : Law) (m : Timing) (t ρ : Rat) :
    Support l m (raw l t t ρ) ↔
      t ≤ l.topX ∧ t ≤ l.topY ∧ t ≤ l.slope * ρ ∧
      (m ≠ .feedback → t ≤ l.theta) ∧ (m = .batch → t ≤ l.theta * ρ) := by
  have hx := xpos l; have hy := ypos l
  have hp : 0 < l.X + l.Y := by grind
  have hx1 : l.X * l.topX = l.e := inv_cancel _ _ hx
  have hy1 : l.Y * l.topY = l.a := inv_cancel _ _ hy
  have h3 : (l.X + l.Y) * (l.slope * ρ) = ρ := by
    rw [←Rat.mul_assoc]
    unfold Law.slope; rw [inv_cancel _ _ hp]; grind
  have h4 : l.H * l.theta = l.e * l.a := inv_cancel _ _ (hpos l)
  have h5 : l.H * (l.theta * ρ) = l.e * l.a * ρ := by rw [←Rat.mul_assoc,h4]
  have h6 : l.a * (l.X * t) + l.e * (l.Y * t) = l.H * t := by unfold Law.H; grind
  have h7 : (l.X + l.Y) * t = l.X * t + l.Y * t := by grind
  have h8 : (raw l t t ρ).c = ρ := rfl
  unfold Support; rw [diag_x, diag_y, h8, h6, ←h7]
  constructor
  · rintro ⟨h1, h2, h3', h4', h5'⟩
    refine ⟨Rat.le_of_mul_le_mul_left ?_ hx, Rat.le_of_mul_le_mul_left ?_ hy,
      Rat.le_of_mul_le_mul_left ?_ hp, ?_, ?_⟩
    · rw [hx1]; exact h1
    · rw [hy1]; exact h2
    · rw [h3]; exact h3'
    · intro hm; apply Rat.le_of_mul_le_mul_left _ (hpos l); rw [h4]; exact h4' hm
    · intro hm; apply Rat.le_of_mul_le_mul_left _ (hpos l); rw [h5]; exact h5' hm
  · rintro ⟨h1, h2, h3', h4', h5'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [←hx1]; exact Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hx)
    · rw [←hy1]; exact Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hy)
    · rw [←h3]; exact Rat.mul_le_mul_of_nonneg_left h3' (Rat.le_of_lt hp)
    · intro hm; rw [←h4]; exact Rat.mul_le_mul_of_nonneg_left (h4' hm) (Rat.le_of_lt (hpos l))
    · intro hm; rw [←h5]; exact Rat.mul_le_mul_of_nonneg_left (h5' hm) (Rat.le_of_lt (hpos l))

def gain (l : Law) (m : Timing) (ρ : Rat) : Rat :=
  match m with
  | .feedback => min (min l.topX l.topY) (l.slope * ρ)
  | .reserve => min l.theta (l.slope * ρ)
  | .batch => l.theta * ρ

theorem at_most_min (t x y : Rat) : t ≤ min x y ↔ t ≤ x ∧ t ≤ y := by
  rw [Rat.min_def]; split <;> grind

theorem exact_gain (l : Law) (m : Timing) (t ρ : Rat) (ht : 0 ≤ t) (hr : UnitI ρ) :
    (∃ P, Reduced l m P ∧ Meets l P t t ρ) ↔ t ≤ gain l m ρ := by
  rw [exact_region l m t t ρ ht ht, diag_support]
  obtain ⟨hr0,hr1⟩ := hr
  have ht1 := (at_most_min l.theta l.topX l.topY).mp (Rat.le_of_lt (theta_lt_U l))
  have ht2 := Rat.mul_le_mul_of_nonneg_left hr1 (Rat.le_of_lt (theta_pos l))
  have ht3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (theta_lt_slope l)) hr0
  cases m <;> simp only [gain, at_most_min] <;> grind

theorem gain_nonnegative (l : Law) (m : Timing) (ρ : Rat) (hr : UnitI ρ) :
    0 ≤ gain l m ρ := by
  have h1 := theta_pos l
  have h2 := theta_lt_U l
  have h3 := Rat.mul_nonneg (Rat.le_of_lt (slope_pos l)) hr.1
  have h4 := Rat.mul_nonneg (Rat.le_of_lt h1) hr.1
  cases m
  · exact (at_most_min _ _ _).mpr ⟨by grind, h3⟩
  · exact (at_most_min _ _ _).mpr ⟨Rat.le_of_lt h1, h3⟩
  · exact h4

theorem common_optimizer (l : Law) (m : Timing) (ρ : Rat) (hr : UnitI ρ) :
    let t := gain l m ρ
    Reduced l m (policy l m t t ρ) ∧ Meets l (policy l m t t ρ) t t ρ := by
  have h := gain_nonnegative l m ρ hr
  have hex := (exact_gain l m _ ρ h hr).mpr Rat.le_refl
  exact sufficient l m _ _ ρ h h ((exact_region l m _ _ ρ h h).mp hex)

theorem strict_band (l : Law) (ρ : Rat) (hi : l.theta < l.slope * ρ) (hne : ρ < 1) :
    gain l .batch ρ < gain l .reserve ρ ∧ gain l .reserve ρ < gain l .feedback ρ := by
  have h1 := Rat.mul_lt_mul_of_pos_left hne (theta_pos l)
  have h2 := theta_lt_U l
  simp only [gain]
  rw [Rat.min_def (n := l.theta)]
  rw [Rat.min_def (n := min l.topX l.topY)]
  split <;> split <;> grind

/-- A task appears only after a deterministic old name has been committed. -/
structure Task (H : Type) where
  target : H → Bool
  law : Law
  ρ : Rat
  budget : UnitI ρ
  s : Rat
  f : Rat
  hs : 0 ≤ s
  hf : 0 ≤ f
  sA : s ≤ law.A
  fA : f ≤ law.A

def Soft {H : Type} (m : Timing) (q : Task H) : Prop :=
  Support q.law m (raw q.law q.s q.f q.ρ)

/-- A controller table entry: spend nothing on a known bit or use a common
    mode-blind sensor policy on an unresolved cell. -/
inductive Entry where
  | known (b : Bool)
  | measure (P : Point)

def Covers {H : Type} (m : Timing) (q : Task H) (h : H) : Entry → Prop
  | .known b => q.target h = b
  | .measure P => Reduced q.law m P ∧ Meets q.law P q.s q.f q.ρ

def SupportsAll {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L) :=
  ∃ table : L → J → Entry, ∀ h j, Covers m (q j) h (table (encode h) j)

def SeparatesHard {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L) :=
  ∀ h h', encode h = encode h' → ∀ j, ¬ Soft m (q j) → (q j).target h = (q j).target h'

theorem must_separate {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L)
    (h : SupportsAll m q encode) : SeparatesHard m q encode := by
  obtain ⟨table,hh⟩ := h
  intro x y hx j hhard
  have h1 := hh x j
  have h2 := hh y j
  rw [hx] at h1
  cases ht : table (encode y) j with
  | known b =>
    rw [ht] at h1 h2
    exact Eq.trans h1 (Eq.symm h2)
  | measure P =>
    rw [ht] at h1
    exact False.elim (hhard (necessary (q j).law m P (q j).s (q j).f (q j).ρ h1.1 h1.2))

theorem suffices_to_separate {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L)
    (h : SeparatesHard m q encode) : SupportsAll m q encode := by
  classical
  let table : L → J → Entry := fun label j =>
    if Soft m (q j)
    then .measure (policy (q j).law m (q j).s (q j).f (q j).ρ)
    else .known (decide (∃ y, encode y = label ∧ (q j).target y = true))
  refine ⟨table, ?_⟩
  intro x j
  dsimp [table]
  split
  · rename_i hs
    exact sufficient (q j).law m (q j).s (q j).f (q j).ρ (q j).hs (q j).hf hs
  · rename_i hn
    unfold Covers
    have hiff : (∃ y, encode y = encode x ∧ (q j).target y = true) ↔ (q j).target x = true := by
      constructor
      · rintro ⟨y,hy,hb⟩
        exact Eq.trans (Eq.symm (h y x hy j hn)) hb
      · intro hb; exact ⟨x,rfl,hb⟩
    simp [hiff]

theorem hard_profile_iff {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L) :
    SupportsAll m q encode ↔ SeparatesHard m q encode :=
  ⟨must_separate m q encode, suffices_to_separate m q encode⟩

def profile {H J : Type} (m : Timing) (q : J → Task H) (h : H) :
    {j : J // ¬Soft m (q j)} → Bool := fun j => (q j.val).target h

theorem profile_works {H J : Type} (m : Timing) (q : J → Task H) :
    SupportsAll m q (profile m q) := by
  apply suffices_to_separate
  intro x y he j hj
  exact congrFun he ⟨j,hj⟩

theorem profile_is_minimal {H J L : Type} (m : Timing) (q : J → Task H)
    (encode : H → L) (h : SupportsAll m q encode) (x y : H)
    (hd : profile m q x ≠ profile m q y) : encode x ≠ encode y := by
  intro eq
  apply hd
  funext j
  exact must_separate m q encode h x y eq j.val j.property

def exampleLaw : Law := ⟨3/4,1/8,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem concrete_values :
    exampleLaw.A - gain exampleLaw .feedback (1/2) = 355/1952 ∧
    exampleLaw.A - gain exampleLaw .reserve (1/2) = 223/1184 ∧
    exampleLaw.A - gain exampleLaw .batch (1/2) = 241/1184 := by decide +kernel

theorem concrete_thresholds :
    exampleLaw.theta / exampleLaw.slope = 61/148 ∧
    min exampleLaw.topX exampleLaw.topY / exampleLaw.slope = 61/100 := by decide +kernel

theorem concrete_strict :
    exampleLaw.A - gain exampleLaw .feedback (1/2) < 3/16 ∧
    3/16 < exampleLaw.A - gain exampleLaw .reserve (1/2) ∧
    exampleLaw.A - gain exampleLaw .reserve (1/2) <
    exampleLaw.A - gain exampleLaw .batch (1/2) := by decide +kernel

end SharedNoise
