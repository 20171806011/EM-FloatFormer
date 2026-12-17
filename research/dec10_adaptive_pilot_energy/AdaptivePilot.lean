import Std

namespace AdaptivePilot
abbrev W := Bool × Bool
abbrev Out := Int × Int
def base : W := (false,false)
def flipL : W := (true,false)
def flipR : W := (false,true)

/-- Amplitudes in nonnegative ticks; either polarity may be chosen on every shot. -/
structure Shot where
  l : Nat
  r : Nat
  negL : Bool
  negR : Bool

def val (t : Nat) (neg bit : Bool) : Int :=
  if neg = bit then -(t : Int) else (t : Int)

def cost (p q : Nat) (a : Shot) := p*a.l + q*a.r
def radius (η B : Nat) := η + min B η

def fits (η : Nat) (z : Int) := -(η : Int) ≤ z ∧ z ≤ (η : Int)
def obs (η B : Nat) (a : Shot) (w : W) (y : Out) : Prop :=
  ∃ b : Int, fits B b ∧
    fits η (y.1 - val a.l a.negL w.1 - b) ∧
    fits η (y.2 - val a.r a.negR w.2 - b)

theorem val_fits (t : Nat) (n k : Bool) : fits t (val t n k) := by
  cases n <;> cases k <;> simp [fits,val] <;> omega

/-- Three closed intervals in the common offset have a common integer point. -/
theorem zero_geometry (η B u v : Nat) (x y : Int) (hx : fits u x) (hy : fits v y)
    (h : u+v ≤ radius η B) :
    ∃ b : Int, fits B b ∧ fits η (0-x-b) ∧ fits η (0-y-b) := by
  obtain ⟨hxl,hxr⟩ := hx
  obtain ⟨hyl,hyr⟩ := hy
  have h1 := Nat.min_le_left B η
  have h2 := Nat.min_le_right B η
  unfold radius at h
  let b := max (-(B : Int)) (max (-(η : Int)-x) (-(η : Int)-y))
  refine ⟨b, ?_, ?_, ?_⟩ <;> unfold fits <;> dsimp [b] <;> omega

theorem all_zero (η B : Nat) (a : Shot) (h : a.l+a.r ≤ radius η B)
    (w : W) : obs η B a w (0,0) :=
  zero_geometry η B _ _ _ _ (val_fits _ _ _) (val_fits _ _ _) h

/-- A sign and its opposite admit offsets ±d with both the active and unchanged
output residuals bounded. Reversing polarity only changes the sign of d. -/
theorem flip_geometry (η B t : Nat) (n : Bool) (h : t ≤ radius η B) :
    ∃ d : Int, fits B d ∧ fits B (-d) ∧ fits η d ∧ fits η (-d) ∧
       fits η (0-val t n false-d) ∧ fits η (0-val t n true-(-d)) := by
  have h1 := Nat.min_le_left B η
  have h2 := Nat.min_le_right B η
  unfold radius at h
  cases n
  · refine ⟨(min B η : Nat),?_⟩
    simp only [fits,val,↓reduceIte,Bool.false_eq_true,Int.zero_sub,Int.neg_neg]
    omega
  · refine ⟨-((min B η : Nat) : Int),?_⟩
    simp only [fits,val,↓reduceIte,Bool.true_eq_false,Int.zero_sub,Int.neg_neg]
    omega

theorem alias_left (η B : Nat) (a : Shot) (h : a.l ≤ radius η B) :
    ∃ y, obs η B a base y ∧ obs η B a flipL y := by
  obtain ⟨d,bd,bn,ed,en,e0,e1⟩ := flip_geometry η B a.l a.negL h
  refine ⟨(0,val a.r a.negR false), ⟨d,bd,e0,?_⟩, -d,bn,e1,?_⟩ <;>
    simpa [base,flipL] using (by first | exact en | exact ed : fits η _)

theorem alias_right (η B : Nat) (a : Shot) (h : a.r ≤ radius η B) :
    ∃ y, obs η B a base y ∧ obs η B a flipR y := by
  obtain ⟨d,bd,bn,ed,en,e0,e1⟩ := flip_geometry η B a.r a.negR h
  refine ⟨(val a.l a.negL false,0), ⟨d,bd,?_,e0⟩, -d,bn,?_,e1⟩ <;>
    simpa [base,flipR] using (by first | exact en | exact ed : fits η _)

/-- Deterministic adaptive tree. Functions of the report can choose arbitrary
next shots, early stops and predictions. No fixed uniform depth is assumed. -/
inductive Plan where
  | stop (w : W)
  | ask (a : Shot) (next : Out → Plan)

def good (η B p q : Nat) : Plan → W → Nat → Prop
  | .stop s, w, _ => s=w
  | .ask a next, w, k => cost p q a ≤ k ∧
      ∀ y, obs η B a w y → good η B p q (next y) w (k-cost p q a)

theorem pair_trap (η B p q c : Nat) (w v : W) (ne : w ≠ v)
    (small : ∀ a, cost p q a < c → ∃ y, obs η B a w y ∧ obs η B a v y)
    (P : Plan) (k : Nat) (hk : k < c) :
    ¬ (good η B p q P w k ∧ good η B p q P v k) := by
  induction P generalizing k with
  | stop s => rintro ⟨h1,h2⟩; exact ne (h1.symm.trans h2)
  | ask a next ih =>
    rintro ⟨⟨ca,hw⟩,⟨_,hv⟩⟩
    obtain ⟨y,hy,hy'⟩ := small a (by omega)
    exact ih y _ (by omega) ⟨hw y hy,hv y hy'⟩

theorem small_l (p q t : Nat) (a : Shot) (h : cost p q a < p*(t+1)) : a.l ≤ t := by
  apply Classical.byContradiction
  intro hbad
  have m := Nat.mul_le_mul_left p (show t+1 ≤ a.l by omega)
  unfold cost at h
  omega

theorem small_r (p q t : Nat) (a : Shot) (h : cost p q a < q*(t+1)) : a.r ≤ t := by
  apply Classical.byContradiction
  intro hbad
  have m := Nat.mul_le_mul_left q (show t+1 ≤ a.r by omega)
  unfold cost at h
  omega

theorem small_sum (p q t : Nat) (a : Shot) (pq : p ≤ q)
    (h : cost p q a < p*(t+1)) : a.l+a.r ≤ t := by
  apply Classical.byContradiction
  intro hbad
  have m := Nat.mul_le_mul_left p (show t+1 ≤ a.l+a.r by omega)
  have m' := Nat.mul_le_mul_right a.r pq
  rw [Nat.mul_add p a.l a.r] at m
  unfold cost at h
  omega

theorem one_small (p q t : Nat) (a : Shot)
    (h : cost p q a < p*(t+1)+q*(t+1)) : a.l ≤ t ∨ a.r ≤ t := by
  by_cases hl : a.l ≤ t
  · exact Or.inl hl
  · right
    apply Classical.byContradiction
    intro hr
    have m := Nat.mul_le_mul_left p (show t+1 ≤ a.l by omega)
    have n := Nat.mul_le_mul_left q (show t+1 ≤ a.r by omega)
    unfold cost at h
    omega

/-- Exact impossibility below the quantized optimum, even when observing both
registered raw outputs before choosing every subsequent shot. The cheap
channel is named L without loss of generality. -/
theorem adaptive_lower (η B p q : Nat) (pq : p ≤ q)
    (P : Plan) (k : Nat) (hk : k < p*(radius η B+1)+q*(radius η B+1)) :
    ¬ ∀ w, good η B p q P w k := by
  let t := radius η B
  let c := p*(t+1)
  let d := q*(t+1)
  change k < c+d at hk
  have cd : c ≤ d := Nat.mul_le_mul_right _ pq
  have trapL := pair_trap η B p q c base flipL (by decide)
    (fun a h => alias_left η B a (small_l p q t a h))
  have trapR := pair_trap η B p q d base flipR (by decide)
    (fun a h => alias_right η B a (small_r p q t a h))
  induction P generalizing k with
  | stop s =>
    intro hw
    have ne : base ≠ flipL := by decide
    exact ne ((hw base).symm.trans (hw flipL))
  | ask a next ih =>
    intro hw
    have ca := (hw base).1
    by_cases low : cost p q a < c
    · apply ih (0,0) (k-cost p q a) (by omega)
      intro w
      exact (hw w).2 _ (all_zero η B a (small_sum p q t a pq low) w)
    · have rsmall : k-cost p q a < d := by omega
      by_cases middle : cost p q a < d
      · obtain ⟨y, a0, a1⟩ := alias_right η B a (small_r p q t a middle)
        exact trapR (next y) _ rsmall ⟨(hw base).2 _ a0,(hw flipR).2 _ a1⟩
      · have lsmall : k-cost p q a < c := by omega
        rcases one_small p q t a (by omega) with h | h
        · obtain ⟨y,a0,a1⟩ := alias_left η B a h
          exact trapL (next y) _ lsmall ⟨(hw base).2 _ a0,(hw flipL).2 _ a1⟩
        · obtain ⟨y,a0,a1⟩ := alias_right η B a h
          exact trapR (next y) _ rsmall ⟨(hw base).2 _ a0,(hw flipR).2 _ a1⟩

def decode (η B : Nat) (active dark : Int) : Bool :=
  if B ≤ η then decide (0 < active) else decide (0 < active-dark)

theorem dark_decode (η B : Nat) (k : Bool) (x z b : Int)
    (hb : fits B b) (e : fits η (x - val (radius η B+1) false k - b))
    (d : fits η (z - b)) : decode η B x z = k := by
  obtain ⟨blo,bhi⟩ := hb
  obtain ⟨elo,ehi⟩ := e
  obtain ⟨dlo,dhi⟩ := d
  by_cases q : B ≤ η
  · cases k <;> simp [decode,q,val,radius,Nat.min_eq_left q] at * <;> omega
  · have q' : η ≤ B := by omega
    cases k <;> simp [decode,q,val,radius,Nat.min_eq_right q'] at * <;> omega

def leftShot (t : Nat) : Shot := ⟨t,0,false,false⟩
def rightShot (t : Nat) : Shot := ⟨0,t,false,false⟩

theorem read_left (η B : Nat) (w : W) (y : Out)
    (h : obs η B (leftShot (radius η B+1)) w y) :
    decode η B y.1 y.2 = w.1 := by
  obtain ⟨b,hb,e,d⟩ := h
  apply dark_decode _ _ _ _ _ b hb e
  cases hbit : w.2 <;> simpa [leftShot,val,hbit] using d

theorem read_right (η B : Nat) (w : W) (y : Out)
    (h : obs η B (rightShot (radius η B+1)) w y) :
    decode η B y.2 y.1 = w.2 := by
  obtain ⟨b,hb,d,e⟩ := h
  apply dark_decode _ _ _ _ _ b hb e
  cases hbit : w.1 <;> simpa [rightShot,val,hbit] using d

def darkSchedule (η B : Nat) : Plan :=
  let t := radius η B+1
  .ask (leftShot t) (fun y =>
    .ask (rightShot t) (fun z => .stop (decode η B y.1 y.2, decode η B z.2 z.1)))

theorem adaptive_upper (η B p q : Nat) (w : W) (k : Nat)
    (hk : p*(radius η B+1)+q*(radius η B+1) ≤ k) :
    good η B p q (darkSchedule η B) w k := by
  simp only [darkSchedule,good,cost,leftShot,rightShot,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  refine ⟨by omega,?_⟩
  intro y hy
  refine ⟨by omega,?_⟩
  intro z hz
  rw [read_left η B w y hy,read_right η B w z hz]

theorem exact_integer_adaptive_budget (η B p q : Nat) (pq : p ≤ q) (k : Nat) :
    (∃ P, ∀ w, good η B p q P w k) ↔
    p*(radius η B+1)+q*(radius η B+1) ≤ k := by
  constructor
  · rintro ⟨P,h⟩
    apply Classical.byContradiction
    intro low
    exact adaptive_lower η B p q pq P k (by omega) h
  · intro h
    exact ⟨darkSchedule η B,fun w => adaptive_upper _ _ _ _ _ _ h⟩

/-- Bias reset to any integer on a shot, with no finite common-zero bound. -/
def obsFree (η : Nat) (a : Shot) (w : W) (y : Out) : Prop :=
  ∃ b : Int, fits η (y.1 - val a.l a.negL w.1 - b) ∧
                fits η (y.2 - val a.r a.negR w.2 - b)
def goodFree (η p q : Nat) : Plan → W → Nat → Prop
  | .stop s,w,_ => s=w
  | .ask a next,w,k => cost p q a ≤ k ∧ ∀ y, obsFree η a w y →
      goodFree η p q (next y) w (k-cost p q a)

theorem bounded_from_free (η B p q : Nat) (P : Plan) (w : W) (k : Nat)
    (h : goodFree η p q P w k) : good η B p q P w k := by
  induction P generalizing k with
  | stop _ => exact h
  | ask _ _ ih =>
    refine ⟨h.1,?_⟩
    intro y hy
    obtain ⟨b,_,h1,h2⟩ := hy
    exact ih y _ (h.2 y ⟨b,h1,h2⟩)

theorem dark_decode_free (η : Nat) (k : Bool) (x z b : Int)
    (e : fits η (x - val (η+η+1) false k - b)) (d : fits η (z - b)) :
    decide (0 < x-z) = k := by
  obtain ⟨elo,ehi⟩ := e
  obtain ⟨dlo,dhi⟩ := d
  cases k <;> simp [val] at * <;> omega

def freeSchedule (η : Nat) : Plan :=
  let t := η+η+1
  .ask (leftShot t) (fun y =>
    .ask (rightShot t) (fun z => .stop (decide (0<y.1-y.2), decide (0<z.2-z.1))))

theorem free_upper (η p q k : Nat) (w : W) (hi : p*(η+η+1)+q*(η+η+1) ≤ k) :
    goodFree η p q (freeSchedule η) w k := by
  simp only [freeSchedule,goodFree,cost,leftShot,rightShot,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  refine ⟨by omega,?_⟩
  intro y hy
  refine ⟨by omega,?_⟩
  intro z hz
  obtain ⟨b1,e1,d1⟩ := hy
  obtain ⟨b2,d2,e2⟩ := hz
  have h1 : fits η (y.2-b1) := by
    cases hh : w.2 <;> simpa [leftShot,val,hh] using d1
  have h2 : fits η (z.1-b2) := by
    cases hh : w.1 <;> simpa [rightShot,val,hh] using d2
  rw [dark_decode_free _ _ _ _ _ e1 h1,dark_decode_free _ _ _ _ _ e2 h2]

theorem exact_integer_unbounded_zero (η p q : Nat) (pq : p ≤ q) (k : Nat) :
    (∃ P, ∀ w, goodFree η p q P w k) ↔ p*(η+η+1)+q*(η+η+1) ≤ k := by
  constructor
  · rintro ⟨P,h⟩
    have finite := (exact_integer_adaptive_budget η η p q pq k).1
      ⟨P,fun w => bounded_from_free η η p q P w k (h w)⟩
    simpa [radius] using finite
  · intro h
    exact ⟨freeSchedule η,fun w => free_upper _ _ _ _ _ h⟩

end AdaptivePilot

#print axioms AdaptivePilot.val_fits
#print axioms AdaptivePilot.zero_geometry
#print axioms AdaptivePilot.all_zero
#print axioms AdaptivePilot.flip_geometry
#print axioms AdaptivePilot.alias_left
#print axioms AdaptivePilot.alias_right
#print axioms AdaptivePilot.pair_trap
#print axioms AdaptivePilot.small_l
#print axioms AdaptivePilot.small_r
#print axioms AdaptivePilot.small_sum
#print axioms AdaptivePilot.one_small
#print axioms AdaptivePilot.adaptive_lower
#print axioms AdaptivePilot.dark_decode
#print axioms AdaptivePilot.read_left
#print axioms AdaptivePilot.read_right
#print axioms AdaptivePilot.adaptive_upper
#print axioms AdaptivePilot.exact_integer_adaptive_budget
#print axioms AdaptivePilot.bounded_from_free
#print axioms AdaptivePilot.dark_decode_free
#print axioms AdaptivePilot.free_upper
#print axioms AdaptivePilot.exact_integer_unbounded_zero
