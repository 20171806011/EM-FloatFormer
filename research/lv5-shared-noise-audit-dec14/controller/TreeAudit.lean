import SharedNoise

/-!
The actual two-acquisition tree on a colliding pair. No calibration side
channel, no knowledge of hidden dependence. Terminal [0,1] outputs are
probabilities of guessing true; fresh private coins only.
-/

namespace SharedNoise
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

structure Coin where
  q : Rat
  unit : UnitI q

inductive Receipt where | lost | zero | one
  deriving DecidableEq

inductive Noise where | lost | clean | flip
  deriving DecidableEq

inductive Cmd where | D | R
  deriving DecidableEq

def see (c : Cmd) (t : Bool) (n : Noise) : Receipt :=
  let b := if c = .D then t else false
  match n with
  | .lost => .lost
  | .clean => if b then .one else .zero
  | .flip => if b then .zero else .one

inductive Play where
  | stop (q : Coin)
  | read (c : Cmd) (q : Receipt → Coin)

abbrev Tree := Receipt → Play

def sendD : Play → Rat
  | .read .D _ => 1
  | _ => 0

def sendR : Play → Rat
  | .read .R _ => 1
  | _ => 0

def charge (p : Play) : Rat := sendD p + sendR p

def Legal (m : Timing) (tr : Tree) :=
  (m ≠ .feedback → (∀ b, sendD (tr b) = 0) ∨ (∀ b, sendR (tr b) = 0)) ∧
  (m = .batch → ∀ b, charge (tr b) = charge (tr .lost))

def err (t : Bool) (q : Coin) : Rat := if t then 1-q.q else q.q
def err2 (t : Bool) (n : Noise) : Play → Rat
  | .stop q => err t q
  | .read c q => err t (q (see c t n))

def avg (l : Law) (f : Noise → Rat) : Rat :=
  l.e * f .lost + l.b * f .clean + l.d * f .flip

def freshErr (l : Law) (t : Bool) (p : Play) : Rat :=
  avg l (fun n => err2 t n p)

def riskS (l : Law) (c : Cmd) (tr : Tree) (t : Bool) : Rat :=
  avg l (fun n => err2 t n (tr (see c t n)))

def riskF (l : Law) (c : Cmd) (tr : Tree) (t : Bool) : Rat :=
  avg l (fun n => freshErr l t (tr (see c t n)))

def more (l : Law) (c : Cmd) (tr : Tree) (t : Bool) : Rat :=
  avg l (fun n => charge (tr (see c t n)))

def S (l : Law) (c : Cmd) (tr : Tree) := l.A - (riskS l c tr false + riskS l c tr true)/2
def F (l : Law) (c : Cmd) (tr : Tree) := l.A - (riskF l c tr false + riskF l c tr true)/2
def C (l : Law) (c : Cmd) (tr : Tree) := (more l c tr false + more l c tr true)/2
def actual (l : Law) (c : Cmd) (tr : Tree) := raw l (S l c tr) (F l c tr) (C l c tr)

theorem advance_bounds (p : Play) : UnitI (sendD p) ∧ UnitI (sendR p) ∧
    (charge p = 0 ∨ charge p = 1) := by
  cases p with
  | stop q => simp [sendD,sendR,charge,UnitI] <;> grind
  | read c q => cases c <;> simp [sendD,sendR,charge,UnitI] <;> grind

theorem cost_d (p : Play) : sendD p ≤ charge p := by
  have h := (advance_bounds p).2.1.1
  unfold charge; grind

theorem cost_r (p : Play) : sendR p ≤ charge p := by
  have h := (advance_bounds p).1.1
  unfold charge; grind

theorem loss_bounds (t : Bool) (p : Coin) : UnitI (err t p) := by
  obtain ⟨h1,h2⟩ := p.unit
  unfold UnitI err; split <;> grind

def opposing (p : Play) (t : Bool) : Rat :=
  match p with
  | .read .R q => err t (q .one)
  | _ => 0

def flipD : Play → Rat
  | .read .D q => (err false (q .zero) + err true (q .one))/2
  | _ => 0

theorem opp_bounds (p : Play) (t : Bool) :
    0 ≤ opposing p t ∧ opposing p t ≤ sendR p := by
  cases p with
  | stop _ => simp [opposing,sendR]
  | read c q =>
    cases c
    · simp [opposing,sendR]
    · exact loss_bounds t (q .one)

theorem flip_bounds (p : Play) :
    0 ≤ flipD p ∧ flipD p ≤ sendD p := by
  cases p with
  | stop _ => simp [flipD,sendD]
  | read c q =>
    cases c
    · have h1 := loss_bounds false (q .zero)
      have h2 := loss_bounds true (q .one)
      unfold UnitI at h1 h2
      simp only [flipD,sendD]; grind
    · simp [flipD,sendD]

def VS (l : Law) (t : Bool) (p : Play) : Rat :=
  l.p - (1-l.p) * err2 t .clean p - l.p * err2 (!t) .flip p

def VF (l : Law) (t : Bool) (p : Play) : Rat :=
  l.p - (1-l.p) * freshErr l t p - l.p * freshErr l (!t) p

def ZS (p : Play) : Rat :=
  1/2 - (err2 false .lost p + err2 true .lost p)/2

def ZF (l : Law) (p : Play) : Rat :=
  1/2 - (freshErr l false p + freshErr l true p)/2

theorem lost_S (p : Play) : ZS p = 0 := by
  cases p <;> simp [ZS,err2,see,err] <;> grind

theorem lost_F (l : Law) (p : Play) :
    ZF l p = l.g * (sendD p - 2 * flipD p) := by
  cases p with
  | stop _ => simp [ZF,freshErr,avg,err2,err,Law.e,Law.b,Law.d,sendD,flipD] <;> grind
  | read c q =>
    cases c <;> simp [ZF,freshErr,avg,err2,err,see,Law.e,Law.b,Law.d,
      Law.g,sendD,flipD] <;> grind

theorem lost_F_bound (l : Law) (p : Play) : ZF l p ≤ l.g * sendD p := by
  rw [lost_F]
  exact Rat.mul_le_mul_of_nonneg_left (by have := (flip_bounds p).1; grind) (Rat.le_of_lt (gpos l))

def display (t : Bool) : Receipt := if t then .one else .zero

theorem vis_S (l : Law) (p : Play) (t : Bool) : VS l t p ≤ l.p * opposing p t := by
  have hp : 0 ≤ 1 - 2*l.p := by have := l.p2; grind
  have hp' : 0 ≤ 1-l.p := by have := l.p0; grind
  cases p with
  | stop q =>
    have h := Rat.mul_nonneg hp (loss_bounds t q).1
    cases t <;> simp [VS,err2,err,opposing] at * <;> grind
  | read c q =>
    cases c
    · have h := Rat.mul_nonneg hp (loss_bounds t (q (display t))).1
      cases t <;> simp [VS,err2,see,display,err,opposing] at * <;> grind
    · have h := Rat.mul_nonneg hp' (loss_bounds t (q .zero)).1
      cases t <;> simp [VS,err2,see,err,opposing] at * <;> grind

theorem vis_F (l : Law) (p : Play) (t : Bool) :
    VF l t p ≤ -2 * l.g * l.p * opposing p t := by
  have hp : 0 ≤ 1 - 2*l.p := by have := l.p2; grind
  have he := Rat.mul_nonneg hp (Rat.le_of_lt (epos l))
  cases p with
  | stop q =>
    have h := Rat.mul_nonneg hp (loss_bounds t q).1
    cases t <;> simp [VF,freshErr,avg,Law.e,Law.d,Law.b,Law.g,err2,err,opposing] at * <;> grind
  | read c q =>
    have h1 := Rat.mul_nonneg he (loss_bounds t (q .lost)).1
    cases c
    · have h2 := Rat.mul_nonneg (Rat.mul_nonneg hp (Rat.le_of_lt l.a0))
        (loss_bounds t (q (display t))).1
      cases t <;> simp [VF,freshErr,avg,Law.e,Law.d,Law.b,Law.g,err2,see,display,err,opposing] at * <;> grind
    · have h2 := Rat.mul_nonneg (Rat.mul_nonneg hp (Rat.le_of_lt (bpos l)))
        (loss_bounds t (q .zero)).1
      cases t <;> simp [VF,freshErr,avg,Law.e,Law.d,Law.b,Law.g,err2,see,err,opposing] at * <;> grind

theorem d_decomp_S (l : Law) (tr : Tree) :
    S l .D tr = l.a/2 * (VS l false (tr .zero) + VS l true (tr .one)) := by
  have h := lost_S (tr .lost)
  simp [S,VS,ZS,riskS,avg,see,Law.e,Law.b,Law.d,Law.A,Law.g] at *
  grind

theorem d_decomp_F (l : Law) (tr : Tree) :
    F l .D tr = l.e * ZF l (tr .lost) + l.a/2 * (VF l false (tr .zero) + VF l true (tr .one)) := by
  simp [F,VF,ZF,riskF,avg,see,Law.e,Law.b,Law.d,Law.A,Law.g]
  grind

theorem d_cost (l : Law) (tr : Tree) :
    C l .D tr = l.e * charge (tr .lost) + l.a/2 * (charge (tr .zero) + charge (tr .one)) := by
  simp [C,more,avg,see,Law.e,Law.b,Law.d]
  grind

def retry (tr : Tree) := sendD (tr .lost)
def correct (tr : Tree) := (opposing (tr .zero) false + opposing (tr .one) true)/2

theorem correct_bounds (tr : Tree) : UnitI (correct tr) := by
  have h0 := opp_bounds (tr .zero) false
  have h1 := opp_bounds (tr .one) true
  have h2 := (advance_bounds (tr .zero)).2.1.2
  have h3 := (advance_bounds (tr .one)).2.1.2
  unfold UnitI correct; grind

theorem d_allowed (m : Timing) (tr : Tree) (h : Legal m tr) : Allowed m (retry tr) (correct tr) := by
  have hu : UnitI (retry tr) := (advance_bounds (tr .lost)).1
  have hv := correct_bounds tr
  refine ⟨hu,hv,?_⟩
  intro hm
  unfold UnitI at hu hv
  rcases h.1 hm with hn | hn
  · have hz : retry tr = 0 := hn .lost
    grind
  · have h0 := opp_bounds (tr .zero) false
    have h1 := opp_bounds (tr .one) true
    rw [hn .zero] at h0
    rw [hn .one] at h1
    unfold correct; grind

theorem d_cost_bound (l : Law) (m : Timing) (tr : Tree) (h : Legal m tr) :
    dataCost l m (retry tr) (correct tr) ≤ C l .D tr := by
  rw [d_cost]
  have ha := l.a0
  have he := epos l
  have h0 := opp_bounds (tr .zero) false
  have h1 := opp_bounds (tr .one) true
  have h2 := cost_r (tr .zero)
  have h3 := cost_r (tr .one)
  have h4 := cost_d (tr .lost)
  unfold dataCost; split
  · rename_i hm
    have hz := h.2 hm .zero
    have ho := h.2 hm .one
    rw [hz,ho]
    have h5 : l.e * charge (tr .lost) + l.a / 2 * (charge (tr .lost) + charge (tr .lost)) =
        charge (tr .lost) := by unfold Law.e; grind
    rw [h5]
    rcases h.1 (by grind) with hn | hn
    · unfold retry correct; rw [hn .lost]; grind
    · rw [hn .zero] at h0; rw [hn .one] at h1
      unfold retry correct; grind
  · have hu := Rat.mul_le_mul_of_nonneg_left h4 (Rat.le_of_lt he)
    have hv := Rat.mul_le_mul_of_nonneg_left
      (show correct tr ≤ (charge (tr .zero) + charge (tr .one))/2 by unfold correct; grind)
      (Rat.le_of_lt ha)
    unfold retry; grind

theorem d_bound (l : Law) (m : Timing) (tr : Tree) (h : Legal m tr) :
    Reduced l m (data l m (retry tr) (correct tr)) ∧
      Meets l (data l m (retry tr) (correct tr)) (S l .D tr) (F l .D tr) (C l .D tr) := by
  refine ⟨Reduced.d _ _ (d_allowed m tr h),?_,?_,d_cost_bound l m tr h⟩
  · rw [d_decomp_S, data_gain_S]
    have h0 := Rat.mul_le_mul_of_nonneg_left (vis_S l (tr .zero) false) (Rat.le_of_lt l.a0)
    have h1 := Rat.mul_le_mul_of_nonneg_left (vis_S l (tr .one) true) (Rat.le_of_lt l.a0)
    unfold correct Law.d; grind
  · rw [d_decomp_F, data_gain_F]
    have h0 := Rat.mul_le_mul_of_nonneg_left (vis_F l (tr .zero) false) (Rat.le_of_lt l.a0)
    have h1 := Rat.mul_le_mul_of_nonneg_left (vis_F l (tr .one) true) (Rat.le_of_lt l.a0)
    have h2 := Rat.mul_le_mul_of_nonneg_left (lost_F_bound l (tr .lost)) (Rat.le_of_lt (epos l))
    unfold retry correct Law.d; grind

theorem clean_S (p : Play) :
    1/2 - (err2 false .clean p + err2 true .clean p)/2 = sendD p / 2 - flipD p := by
  cases p with
  | stop _ => simp [err2,err,sendD,flipD] <;> grind
  | read c q => cases c <;> simp [err2,see,err,sendD,flipD] <;> grind

theorem bad_S (p : Play) :
    1/2 - (err2 false .flip p + err2 true .flip p)/2 = flipD p - sendD p/2 := by
  cases p with
  | stop _ => simp [err2,err,sendD,flipD] <;> grind
  | read c q => cases c <;> simp [err2,see,err,sendD,flipD] <;> grind

def zD (tr : Tree) := sendD (tr .lost)
def wD (tr : Tree) := sendD (tr .zero)
def vD (tr : Tree) := sendD (tr .one)
def rD (tr : Tree) := flipD (tr .one)

theorem r_decomp_S (l : Law) (tr : Tree) :
    S l .R tr = pilotS l (wD tr) (vD tr) (rD tr) - l.b * flipD (tr .zero) := by
  have h0 := lost_S (tr .lost)
  have h1 := clean_S (tr .zero)
  have h2 := bad_S (tr .one)
  simp [S,ZS,riskS,avg,see,pilotS,wD,vD,rD,Law.e,Law.b,Law.d,Law.A,Law.g] at *
  grind

theorem r_decomp_F (l : Law) (tr : Tree) :
    F l .R tr = pilotF l (zD tr) (wD tr) (vD tr) (rD tr)
      - 2 * l.g * (l.e * flipD (tr .lost) + l.b * flipD (tr .zero)) := by
  have h0 := lost_F l (tr .lost)
  have h1 := lost_F l (tr .zero)
  have h2 := lost_F l (tr .one)
  simp [F,ZF,riskF,avg,see,pilotF,second,zD,wD,vD,rD,Law.e,Law.b,Law.d,Law.A] at *
  grind

theorem r_cost (l : Law) (tr : Tree) :
    C l .R tr = l.e * charge (tr .lost) + l.b * charge (tr .zero) + l.d * charge (tr .one) := by
  simp [C,more,avg,see]; grind

theorem batch_r_empty (l : Law) (tr : Tree)
    (h : ∀ i, charge (tr i) = 0) : S l .R tr = -l.g ∧ F l .R tr = -l.g ∧ C l .R tr = 0 := by
  have hzero : ∀ i, sendD (tr i) = 0 ∧ flipD (tr i) = 0 := by
    intro i
    have h1 := h i
    have h2 := cost_d (tr i)
    have h3 := (advance_bounds (tr i)).1.1
    have h4 := flip_bounds (tr i)
    grind
  rw [r_decomp_S,r_decomp_F,r_cost]
  unfold pilotS pilotF second zD wD vD rD
  rw [(hzero .lost).1, (hzero .lost).2, (hzero .zero).1, (hzero .zero).2,
    (hzero .one).1, (hzero .one).2, h .lost, h .zero, h .one]
  have := good_minus_bad l; grind

theorem r_bound (l : Law) (m : Timing) (tr : Tree) (h : Legal m tr) :
    ∃ P, Reduced l m P ∧ Meets l P (S l .R tr) (F l .R tr) (C l .R tr) := by
  by_cases h0 : m = .batch ∧ charge (tr .lost) = 0
  · obtain ⟨hs,hf,hc⟩ := batch_r_empty l tr (fun i => Eq.trans (h.2 h0.1 i) h0.2)
    refine ⟨idle l, Reduced.none,?_⟩
    unfold Meets idle; rw [hs,hf,hc,raw_shared,raw_fresh]; unfold raw; grind
  · let P := pilot l m (zD tr) (wD tr) (vD tr) (rD tr)
    refine ⟨P, Reduced.r _ _ _ _ (advance_bounds _).1 (advance_bounds _).1 (advance_bounds _).1
      (flip_bounds _),?_,?_,?_⟩
    · unfold P pilot
      rw [raw_shared,r_decomp_S]
      have := Rat.mul_nonneg (Rat.le_of_lt (bpos l)) (flip_bounds (tr .zero)).1
      grind
    · unfold P pilot
      rw [raw_fresh,r_decomp_F]
      have h1 := Rat.mul_nonneg (Rat.le_of_lt (epos l)) (flip_bounds (tr .lost)).1
      have h2 := Rat.mul_nonneg (Rat.le_of_lt (bpos l)) (flip_bounds (tr .zero)).1
      have h3 := Rat.mul_nonneg (Rat.le_of_lt (gpos l))
        (show 0 ≤ l.e * flipD (tr .lost) + l.b * flipD (tr .zero) by grind)
      grind
    · rw [r_cost]
      unfold P pilot raw; dsimp
      split
      · rename_i hm
        have hc := (advance_bounds (tr .lost)).2.2
        have hc1 : charge (tr .lost) = 1 := by grind
        rw [h.2 hm .zero, h.2 hm .one, hc1]
        have := law_sum l; grind
      · have h1 := Rat.mul_le_mul_of_nonneg_left (cost_d (tr .lost)) (Rat.le_of_lt (epos l))
        have h2 := Rat.mul_le_mul_of_nonneg_left (cost_d (tr .zero)) (Rat.le_of_lt (bpos l))
        have h3 := Rat.mul_le_mul_of_nonneg_left (cost_d (tr .one)) (Rat.le_of_lt (dpos l))
        unfold second zD wD vD; grind

theorem tree_support (l : Law) (m : Timing) (c : Cmd) (tr : Tree) (h : Legal m tr) :
    Support l m (actual l c tr) := by
  cases c
  · obtain ⟨h1,h2⟩ := d_bound l m tr h
    exact necessary l m _ _ _ _ h1 h2
  · obtain ⟨P,h1,h2⟩ := r_bound l m tr h
    exact necessary l m P _ _ _ h1 h2

/-- All policy randomization can be represented by an independent draw of
    a deterministic causal tree. Here a finite rational mixture is used. -/
inductive Realized (l : Law) (m : Timing) : Point → Prop where
  | none : Realized l m (idle l)
  | act (c : Cmd) (tr : Tree) (h : Legal m tr) : Realized l m (actual l c tr)
  | mix (t : Rat) (ht : UnitI t) (P Q : Point) (hP : Realized l m P)
      (hQ : Realized l m Q) : Realized l m (blend t P Q)

theorem realized_support {l : Law} {m : Timing} {P : Point} (h : Realized l m P) :
    Support l m P := by
  induction h with
  | none => exact idle_support l m
  | act c tr ht => exact tree_support l m c tr ht
  | mix t ht P Q _ _ ih1 ih2 => exact blend_support l m t P Q ht ih1 ih2

def byBit (l : Law) (c : Cmd) (tr : Tree) (t : Bool) : Point :=
  raw l (l.A - riskS l c tr t) (l.A - riskF l c tr t) (more l c tr t)
def skipBit (l : Law) (q : Coin) (t : Bool) : Point :=
  raw l (l.A - err t q) (l.A - err t q) (-1)
def pair (Q : Bool → Point) : Point := blend (1/2) (Q false) (Q true)

theorem point_eq {P Q : Point} (hx : P.x = Q.x) (hy : P.y = Q.y) (hc : P.c = Q.c) :
    P = Q := by
  cases P; cases Q; dsimp at *; grind

theorem tree_pair (l : Law) (c : Cmd) (tr : Tree) : pair (byBit l c tr) = actual l c tr := by
  apply point_eq <;> simp only [pair,blend,byBit,raw,actual,S,F,C,Rat.div_def] <;> grind

theorem skip_pair (l : Law) (q : Coin) : pair (skipBit l q) = idle l := by
  apply point_eq <;> simp [pair,blend,skipBit,raw,idle,err,Law.A,Rat.div_def] <;> grind

theorem pair_mix (t : Rat) (P Q : Bool → Point) :
    pair (fun b => blend t (P b) (Q b)) = blend t (pair P) (pair Q) := by
  apply point_eq <;> simp only [pair,blend] <;> grind

/-- A single implementable policy for both truth bits and both modes.
    The tape distribution is independent of them. -/
inductive Program (l : Law) (m : Timing) : (Bool → Point) → Prop where
  | skip (q : Coin) : Program l m (skipBit l q)
  | tree (c : Cmd) (tr : Tree) (h : Legal m tr) : Program l m (byBit l c tr)
  | mix (t : Rat) (ht : UnitI t) (P Q : Bool → Point) (hP : Program l m P)
      (hQ : Program l m Q) : Program l m (fun b => blend t (P b) (Q b))

theorem program_pair {l : Law} {m : Timing} {P : Bool → Point} (h : Program l m P) :
    Realized l m (pair P) := by
  induction h with
  | skip q => rw [skip_pair]; exact Realized.none
  | tree c tr ht => rw [tree_pair]; exact Realized.act c tr ht
  | mix t ht P Q _ _ ih1 ih2 => rw [pair_mix]; exact Realized.mix t ht _ _ ih1 ih2

theorem pair_meets {l : Law} {P : Bool → Point} {s f ρ : Rat}
    (h : ∀ t, Meets l (P t) s f ρ) : Meets l (pair P) s f ρ := by
  obtain ⟨h1,h2,h3⟩ := h false
  obtain ⟨h4,h5,h6⟩ := h true
  unfold Meets pair
  rw [blend_shared,blend_fresh]
  refine ⟨by grind,by grind,?_⟩
  unfold blend; dsimp; grind

theorem program_bound {l : Law} {m : Timing} {P : Bool → Point} {s f ρ : Rat}
    (hp : Program l m P) (h : ∀ t, Meets l (P t) s f ρ) :
    Support l m (raw l s f ρ) := by
  have hr := realized_support (program_pair hp)
  obtain ⟨hx,hy,hc⟩ := downward l (pair P) s f ρ (pair_meets h)
  have h1 := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt l.a0)
  have h2 := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_of_lt (epos l))
  have h3 := Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (Rat.mul_pos (epos l) l.a0))
  obtain ⟨h4,h5,h6,h7,h8⟩ := hr
  have h9 : (raw l s f ρ).c = ρ := rfl
  unfold Support; rw [h9]
  refine ⟨by grind, by grind, by grind, ?_, ?_⟩
  · intro hk; have := h7 hk; grind
  · intro hk; have := h8 hk; grind

def fair : Coin := ⟨1/2,by unfold UnitI; grind⟩
def certain (b : Bool) : Coin := ⟨if b then 1 else 0,by unfold UnitI; split <;> grind⟩
def valB (b : Bool) : Rat := if b then 1 else 0

def onDisplay (m : Timing) (u v t : Bool) : Play :=
  if v then .read .R (fun r => certain (if r = .one then !t else t))
  else if m = .batch ∧ u = true then .read .D (fun _ => certain t)
  else .stop (certain t)

def onLoss (m : Timing) (u v : Bool) : Play :=
  if u then .read .D (fun r => match r with
    | .lost => fair
    | .zero => certain false
    | .one => certain true)
  else if m = .batch ∧ v = true then .read .R (fun _ => fair)
  else .stop fair

def simple (m : Timing) (u v : Bool) : Tree
  | .lost => onLoss m u v
  | .zero => onDisplay m u v false
  | .one => onDisplay m u v true

def FlagOK (m : Timing) (u v : Bool) := m = .feedback ∨ u = false ∨ v = false

theorem simple_legal (m : Timing) (u v : Bool) (h : FlagOK m u v) :
    Legal m (simple m u v) := by
  cases m <;> cases u <;> cases v <;> simp [FlagOK,Legal] at *
  all_goals
    first
    | constructor
      · first | left; intro b; cases b <;> rfl | right; intro b; cases b <;> rfl
      · intro b; cases b <;> rfl
    | left; intro b; cases b <;> rfl
    | right; intro b; cases b <;> rfl

theorem simple_S (l : Law) (m : Timing) (u v t : Bool) :
    l.A - riskS l .D (simple m u v) t = l.d * valB v := by
  cases m <;> cases u <;> cases v <;> cases t <;>
    simp [riskS,simple,onDisplay,onLoss,avg,see,err2,err,certain,fair,
      Law.A,Law.g,Law.b,Law.e,Law.d,valB] <;> grind

theorem simple_F (l : Law) (m : Timing) (u v t : Bool) :
    l.A - riskF l .D (simple m u v) t = l.g * l.e * valB u - 2 * l.g * l.d * valB v := by
  cases m <;> cases u <;> cases v <;> cases t <;>
    simp [riskF,freshErr,simple,onDisplay,onLoss,avg,see,err2,err,certain,fair,
      Law.A,Law.g,Law.b,Law.e,Law.d,valB] <;> grind

theorem simple_cost (l : Law) (m : Timing) (u v t : Bool) (h : FlagOK m u v) :
    more l .D (simple m u v) t = dataCost l m (valB u) (valB v) := by
  cases m <;> cases u <;> cases v <;> cases t <;>
    simp [FlagOK,more,simple,onDisplay,onLoss,charge,sendD,sendR,avg,see,
      Law.b,Law.e,Law.d,dataCost,valB] at * <;> grind

theorem unique_point (l : Law) (P Q : Point)
    (hs : P.shared l = Q.shared l) (hf : P.fresh l = Q.fresh l) (hc : P.c = Q.c) : P = Q := by
  unfold Point.shared at hs
  have hy : P.y = Q.y := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ l.p0 <;> grind
  apply point_eq _ hy hc
  unfold Point.fresh at hf
  rw [hy] at hf
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (gpos l) <;> grind

theorem simple_result (l : Law) (m : Timing) (u v : Bool) (h : FlagOK m u v) :
    byBit l .D (simple m u v) = fun _ => data l m (valB u) (valB v) := by
  funext t
  unfold byBit
  apply unique_point l
  · rw [raw_shared, data_gain_S, simple_S]
  · rw [raw_fresh, data_gain_F, simple_F]
  · exact simple_cost l m u v t h

theorem flag_program (l : Law) (m : Timing) (u v : Bool) (h : FlagOK m u v) :
    Program l m (fun _ => data l m (valB u) (valB v)) := by
  rw [←simple_result l m u v h]
  exact Program.tree .D _ (simple_legal _ _ _ h)

def CanPick (l : Law) (m : Timing) (u v : Rat) :=
  Program l m (fun _ => data l m u v)

theorem blend_data (l : Law) (m : Timing) (t u v w z : Rat) :
    blend t (data l m u v) (data l m w z) =
      data l m (t*u+(1-t)*w) (t*v+(1-t)*z) := by
  apply point_eq <;> unfold blend data <;> dsimp <;> try grind
  unfold dataCost; split <;> grind

theorem pick_mix (l : Law) (m : Timing) (u v w z t α β : Rat) (ht : UnitI t)
    (h1 : CanPick l m u v) (h2 : CanPick l m w z)
    (ha : t*u+(1-t)*w = α) (hb : t*v+(1-t)*z = β) : CanPick l m α β := by
  have hm := Program.mix t ht _ _ h1 h2
  simp only [blend_data,ha,hb] at hm
  exact hm

theorem pick_without_retry (l : Law) (m : Timing) (v : Rat) (hv : UnitI v) :
    CanPick l m 0 v :=
  pick_mix l m 0 1 0 0 v 0 v hv
    (flag_program l m false true (by unfold FlagOK; grind))
    (flag_program l m false false (by unfold FlagOK; grind)) (by grind) (by grind)

theorem pick_adaptive (l : Law) (u v : Rat) (hu : UnitI u) (hv : UnitI v) :
    CanPick l .feedback u v := by
  have hr : CanPick l .feedback 1 v :=
    pick_mix l .feedback 1 1 1 0 v 1 v hv
      (flag_program l .feedback true true (by unfold FlagOK; grind))
      (flag_program l .feedback true false (by unfold FlagOK; grind)) (by grind) (by grind)
  exact pick_mix l .feedback 1 v 0 v u u v hu hr
    (pick_without_retry l .feedback v hv) (by grind) (by grind)

theorem pick_fixed (l : Law) (m : Timing) (u v : Rat) (hu : UnitI u) (hv : UnitI v)
    (hs : u+v ≤ 1) : CanPick l m u v := by
  have h1 : CanPick l m 1 0 := flag_program l m true false (by unfold FlagOK; grind)
  by_cases h : u = 1
  · have hv' := hv.1
    have hz : v = 0 := by grind
    rw [h,hz]; exact h1
  · have hu' := hu.2
    have hp : 0 < 1-u := by grind
    have hv' : UnitI (v/(1-u)) := ⟨div_nn hv.1 hp, div_le_one (by grind) hp⟩
    apply pick_mix l m 1 0 0 (v/(1-u)) u u v hu h1 (pick_without_retry _ _ _ hv')
    · grind
    · rw [inv_cancel v _ hp]; grind

theorem pick_allowed (l : Law) (m : Timing) (u v : Rat) (h : Allowed m u v) :
    CanPick l m u v := by
  by_cases hm : m = .feedback
  · rw [hm]; exact pick_adaptive l u v h.1 h.2.1
  · exact pick_fixed l m u v h.1 h.2.1 (h.2.2 hm)

theorem implement (l : Law) (m : Timing) (s f ρ : Rat) (hs : 0 ≤ s) (hf : 0 ≤ f)
    (hr : Support l m (raw l s f ρ)) :
    Program l m (fun _ => policy l m s f ρ) ∧
      (∀ t : Bool, Meets l ((fun _ : Bool => policy l m s f ρ) t) s f ρ) := by
  have hx : 0 ≤ (raw l s f ρ).x := by
    have := div_nn hf (gpos l)
    unfold raw; dsimp; grind
  have hy : 0 ≤ (raw l s f ρ).y := div_nn hs l.p0
  exact ⟨pick_allowed _ _ _ _ (allowed_for l m _ hx hy hr), fun _ => (sufficient l m _ _ ρ hs hf hr).2⟩

theorem all_trees_iff (l : Law) (m : Timing) (s f ρ : Rat) (hs : 0 ≤ s) (hf : 0 ≤ f) :
    (∃ P, Program l m P ∧ ∀ t, Meets l (P t) s f ρ) ↔ Support l m (raw l s f ρ) := by
  constructor
  · rintro ⟨P,hp,h⟩; exact program_bound hp h
  · intro h; exact ⟨_,implement l m s f ρ hs hf h⟩

theorem all_trees_minimax (l : Law) (m : Timing) (t ρ : Rat) (ht : 0 ≤ t) (hr : UnitI ρ) :
    (∃ P, Program l m P ∧ ∀ b, Meets l (P b) t t ρ) ↔ t ≤ gain l m ρ := by
  rw [all_trees_iff l m _ _ ρ ht ht, ←exact_region l m _ _ ρ ht ht]
  exact exact_gain l m _ _ ht hr

def TableFeasible {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L) :=
  ∃ tab : L → J → Bool → Point,
    (∀ label j, Program (q j).law m (tab label j)) ∧
    (∀ h j, Meets (q j).law (tab (encode h) j ((q j).target h)) (q j).s (q j).f (q j).ρ)

theorem known_cost (l : Law) (t : Bool) :
    (skipBit l (certain t) t).c = -1 := rfl

theorem known_ok {H : Type} (q : Task H) (t : Bool) :
    Meets q.law (skipBit q.law (certain t) t) q.s q.f q.ρ := by
  have h : err t (certain t) = 0 := by cases t <;> simp [err,certain] <;> grind
  have h1 := q.sA
  have h2 := q.fA
  have h3 := q.budget.1
  unfold Meets; rw [known_cost]
  unfold skipBit; rw [raw_shared,raw_fresh,h]; grind

theorem table_necessary {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L)
    (h : TableFeasible m q encode) : SeparatesHard m q encode := by
  obtain ⟨tab,ht,hs⟩ := h
  intro x y he j hhard
  apply Classical.byContradiction
  intro hne
  have hx := hs x j
  have hy := hs y j
  rw [he] at hx
  apply hhard
  apply program_bound (ht (encode y) j)
  intro b
  have hb : b = (q j).target x ∨ b = (q j).target y := by
    cases b <;> cases ha : (q j).target x <;> cases hc : (q j).target y <;> grind
  rcases hb with hb | hb
  · rw [hb]; exact hx
  · rw [hb]; exact hy

theorem table_sufficient {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L)
    (h : SeparatesHard m q encode) : TableFeasible m q encode := by
  classical
  let bit : L → J → Bool := fun label j =>
    decide (∃ y, encode y = label ∧ (q j).target y = true)
  let tab : L → J → Bool → Point := fun label j =>
    if Soft m (q j) then fun _ => policy (q j).law m (q j).s (q j).f (q j).ρ
    else skipBit (q j).law (certain (bit label j))
  refine ⟨tab, ?_, ?_⟩
  · intro label j
    dsimp [tab]
    split
    · rename_i hs
      exact (implement _ _ _ _ _ (q j).hs (q j).hf hs).1
    · exact Program.skip _
  · intro x j
    dsimp [tab]
    split
    · rename_i hs
      exact (sufficient _ _ _ _ _ (q j).hs (q j).hf hs).2
    · rename_i hn
      have hiff : (∃ y, encode y = encode x ∧ (q j).target y = true) ↔ (q j).target x = true := by
        constructor
        · rintro ⟨y,hy,hb⟩
          exact Eq.trans (Eq.symm (h y x hy j hn)) hb
        · intro hb; exact ⟨x,rfl,hb⟩
      have hk : bit (encode x) j = (q j).target x := by simp [bit,hiff]
      rw [hk]
      exact known_ok (q j) ((q j).target x)

theorem exact_online_table {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L) :
    TableFeasible m q encode ↔ SeparatesHard m q encode :=
  ⟨table_necessary m q encode,table_sufficient m q encode⟩

theorem online_profile {H J : Type} (m : Timing) (q : J → Task H) :
    TableFeasible m q (profile m q) :=
  table_sufficient m q _ (must_separate m q _ (profile_works m q))

theorem online_minimal {H J L : Type} (m : Timing) (q : J → Task H) (encode : H → L)
    (h : TableFeasible m q encode) (x y : H) (hne : profile m q x ≠ profile m q y) :
    encode x ≠ encode y :=
  profile_is_minimal m q encode (suffices_to_separate m q encode (table_necessary m q encode h))
    x y hne

theorem full_reference {H J : Type} (m : Timing) (q : J → Task H) :
    TableFeasible m q (fun x => x) := by
  refine ⟨fun x j => skipBit (q j).law (certain ((q j).target x)), fun _ _ => Program.skip _, ?_⟩
  intro x j; exact known_ok (q j) ((q j).target x)

inductive NoPilot (l : Law) (m : Timing) : (Bool → Point) → Prop where
  | skip (q : Coin) : NoPilot l m (skipBit l q)
  | tree (tr : Tree) (h : Legal m tr) (pure : ∀ b, sendR (tr b) = 0) :
      NoPilot l m (byBit l .D tr)
  | mix (t : Rat) (ht : UnitI t) (P Q : Bool → Point) (hP : NoPilot l m P)
      (hQ : NoPilot l m Q) : NoPilot l m (fun b => blend t (P b) (Q b))

theorem no_pilot_bound {l : Law} {m : Timing} {P : Bool → Point} (h : NoPilot l m P) :
    (pair P).shared l ≤ 0 := by
  induction h with
  | skip q => rw [skip_pair]; unfold idle; rw [raw_shared]; have := gpos l; grind
  | tree tr ht hp =>
    rw [tree_pair]
    unfold actual
    rw [raw_shared]
    have h0 := opp_bounds (tr .zero) false
    have h1 := opp_bounds (tr .one) true
    rw [hp .zero] at h0
    rw [hp .one] at h1
    have hz : correct tr = 0 := by unfold correct; grind
    have h2 := (d_bound l m tr ht).2.1
    rw [data_gain_S,hz] at h2
    grind
  | mix t ht P Q _ _ ih1 ih2 =>
    rw [pair_mix,blend_shared]
    have h1 := Rat.mul_le_mul_of_nonneg_left ih1 ht.1
    have h2 := Rat.mul_le_mul_of_nonneg_left ih2 (show 0 ≤ 1-t by have := ht.2; grind)
    grind

theorem no_pilot_no_positive {l : Law} {m : Timing} {P : Bool → Point} {s f ρ : Rat}
    (h : NoPilot l m P) (hm : ∀ b, Meets l (P b) s f ρ) : s ≤ 0 :=
  Rat.le_trans (pair_meets hm).1 (no_pilot_bound h)

end SharedNoise
