import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Algebraic kernels of the discounted triangular torus model.
No measure hypotheses or real-number oracle. Ordered-field statements
specialize to the reals. Circle lifts are represented by integer witnesses.
-/
namespace ClockGeometry

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure V (R : Type*) where
  x : R
  y : R
  z : R

def step (v : V R) : V R := ⟨2*(v.x+v.y), 2*(v.y+v.z), 2*v.z⟩

def orbit : ℕ → V R → V R
  | 0, v => v
  | n+1, v => step (orbit n v)

def top (n : ℕ) (v : V R) : R := v.x + n*v.y + (n.choose 2 : R)*v.z

def mid (n : ℕ) (v : V R) : R := v.y + n*v.z

def box (c : R) (v : V R) : Prop := |v.x| ≤ c ∧ |v.y| ≤ c ∧ |v.z| ≤ c

def near (c u : R) : Prop := ∃ k : ℤ, |u - k| ≤ c

def circleBox (c : R) (v : V R) : Prop := near c v.x ∧ near c v.y ∧ near c v.z

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem orbit_formula (v : V R) (n : ℕ) :
    orbit n v = ⟨2^n*top n v, 2^n*mid n v, 2^n*v.z⟩ := by
  induction n with
  | zero => simp [orbit, top, mid]
  | succ n ih =>
      rw [orbit, ih]
      simp only [top, mid, step, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.cast_add, Nat.cast_succ, pow_succ]
      congr 1 <;> ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem orbit_add (v : V R) (f d : ℕ) : orbit (f+d) v = orbit d (orbit f v) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Nat.add_succ, orbit, orbit, ih]

theorem alias_term (h r : ℕ) (a k : ℤ) (z : R) :
    (2:R)^(h+r) * a * (z + k / (2:R)^h) =
      (2:R)^(h+r) * a * z + (((2:ℤ)^r*a*k : ℤ) : R) := by
  rw [pow_add, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  field_simp

theorem recover_left (a b jump q : ℤ) :
    (((a+b)%q - (b+jump))%q) = (a-jump)%q := by
  change ((a+b)%q - (b+jump)) ≡ a-jump [ZMOD q]
  have he := (Int.mod_modEq (a+b) q).sub (Int.ModEq.refl (n := q) (b+jump))
  convert he using 1
  ring

theorem recover_right (a b jump q : ℤ) :
    (((a+b)%q - (a+jump))%q) = (b-jump)%q := by
  rw [add_comm a b]
  exact recover_left b a jump q

theorem adjacent_index {s t : R} {a b : ℤ}
    (ha : 0 ≤ s-a ∧ s-a < 1) (hb : 0 ≤ t-b ∧ t-b < 1)
    (h : |s-t| ≤ 1) : |b-a| ≤ 1 := by
  rw [abs_le] at h ⊢
  have lo : ((-2 : ℤ) : R) < ((b-a : ℤ) : R) := by
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_sub]
    linarith
  have hi : ((b-a : ℤ) : R) < ((2 : ℤ) : R) := by
    simp only [Int.cast_ofNat, Int.cast_sub]
    linarith
  have lo' : (-2:ℤ) < b-a := Int.cast_lt.mp lo
  have hi' : b-a < 2 := Int.cast_lt.mp hi
  omega

theorem modular_lift {s : R} {a jump d q : ℤ}
    (ha : 0 ≤ s-a ∧ s-a < 1) (hj : |jump| ≤ 1)
    (hd : d ≡ a-jump [ZMOD q]) :
    ∃ k : ℤ, |s - d - q*(k:R)| ≤ 2 := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hd
  refine ⟨k, ?_⟩
  have hk' := congrArg (fun t : ℤ => (t:R)) hk
  simp only [Int.cast_sub, Int.cast_mul] at hk'
  have hh : |(jump:R)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact (Int.cast_le.mpr hj).trans (by simp)
  rw [abs_le] at hh ⊢
  constructor <;> linarith

theorem add_bound {x y c : R} (hx : |x| ≤ c) (hy : |y| ≤ c) : |2*(x+y)| ≤ 4*c := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

theorem grow_step {c : R} {v : V R} (hv : box c v) : box (4*c) (step v) := by
  obtain ⟨hx,hy,hz⟩ := hv
  refine ⟨add_bound hx hy, add_bound hy hz, ?_⟩
  change |2*v.z| ≤ 4*c
  rw [abs_le] at hz ⊢
  constructor <;> linarith

theorem grow {c : R} {v : V R} (hv : box c v) (d : ℕ) : box (4^d*c) (orbit d v) := by
  induction d with
  | zero => simpa [orbit] using hv
  | succ d ih =>
      rw [orbit, pow_succ, mul_comm ((4:R)^d), mul_assoc]
      exact grow_step ih

theorem no_wrap {u c a : R} (hu : |u| ≤ a) (ha : 2*a < 1)
    (hc : 2*c < 1) (hn : near c u) : |u| ≤ c := by
  obtain ⟨k, hk⟩ := hn
  rw [abs_le] at hu hk
  have lo : ((-1:ℤ):R) < (k:R) := by simp only [Int.cast_neg, Int.cast_one]; linarith
  have hi : (k:R) < ((1:ℤ):R) := by simp only [Int.cast_one]; linarith
  have lo' : (-1:ℤ) < k := Int.cast_lt.mp lo
  have hi' : k < 1 := Int.cast_lt.mp hi
  have : k = 0 := by omega
  subst k
  simpa [abs_le] using hk

theorem unwrap_later {v : V R} {a c : R} {f d : ℕ}
    (h0 : box a (orbit f v)) (h1 : circleBox c (orbit (f+d) v))
    (hg : 2*(4^d*a) < 1) (hc : 2*c < 1) : box c (orbit (f+d) v) := by
  have b := grow h0 d
  rw [← orbit_add] at b
  exact ⟨no_wrap b.1 hg hc h1.1, no_wrap b.2.1 hg hc h1.2.1,
    no_wrap b.2.2 hg hc h1.2.2⟩

theorem normalize {v : V R} {c : R} {n : ℕ} (h : box (c*2^n) (orbit n v)) :
    |top n v| ≤ c ∧ |mid n v| ≤ c ∧ |v.z| ≤ c := by
  rw [orbit_formula] at h
  have hp : (0:R) < 2^n := by positivity
  have drop (w : R) (hw : |2^n*w| ≤ c*2^n) : |w| ≤ c := by
    rw [abs_mul, abs_of_pos hp, mul_comm c] at hw
    exact le_of_mul_le_mul_left hw hp
  exact ⟨drop _ h.1, drop _ h.2.1, drop _ h.2.2⟩

theorem two_dates {x w f t e : R}
    (hf : |x+f*w| ≤ 4*e) (ht : |x+t*w| ≤ 2*e) : |(t-f)*w| ≤ 6*e := by
  rw [abs_le] at hf ht ⊢
  constructor <;> linarith

theorem sliced {v : V R} {e : R} {f d : ℕ}
    (hread : v.y = 0 ∨ v.z = 0)
    (h0 : box (4*e*2^f) (orbit f v))
    (h1 : circleBox (2*e*2^(f+d)) (orbit (f+d) v))
    (hg : 2*(4^d*(4*e*2^f)) < 1)
    (hc : 2*(2*e*2^(f+d)) < 1) :
    (|(d:R)*v.y| ≤ 6*e ∧ |(d:R)*v.z| ≤ 6*e) ∧
    (v.y = 0 → v.z = 0 → |v.x| ≤ 4*e) := by
  have b := normalize (unwrap_later h0 h1 hg hc)
  have a := normalize h0
  have he : 0 ≤ e := by linarith [a.2.2, abs_nonneg v.z]
  have hz := two_dates a.2.1 b.2.1
  rw [Nat.cast_add, add_sub_cancel_left] at hz
  refine ⟨⟨?_,hz⟩, ?_⟩
  · rcases hread with h|h
    · simp [h, he]
    · have af := a.1
      have bf := b.1
      simp only [top, h, mul_zero, add_zero] at af bf
      have hy := two_dates af bf
      rwa [Nat.cast_add, add_sub_cancel_left] at hy
  · intro hy hz'
    simpa [top,hy,hz'] using a.1

theorem three_dates (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> decide

-- The report can cross arbitrarily many bins, not just an adjacent bin.
-- s is the target scaled phase, u the scaled phase of the observed coordinate,
-- w its lifted noisy value, d the recovered residue of the target bin.
theorem noisy_transfer {s u w : R} {a b c d q : ℤ}
    (ha : 0 ≤ s-a ∧ s-a < 1) (hb : 0 ≤ u-b ∧ u-b < 1)
    (hc : 0 ≤ w-c ∧ w-c < 1)
    (hd : d ≡ a-(c-b) [ZMOD q]) :
    ∃ k : ℤ, |s - d - q*(k:R)| ≤ 2 + |w-u| := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hd
  refine ⟨k, ?_⟩
  have hk' := congrArg (fun t : ℤ => (t:R)) hk
  simp only [Int.cast_sub, Int.cast_mul] at hk'
  have hp := le_abs_self (w-u)
  have hm := neg_le_abs (w-u)
  rw [abs_le]
  constructor <;> linarith

theorem response_box {v : V R} {j n : ℕ} (hj : j ≤ n) (hn : 1 ≤ n) :
    let c := |v.x| + (n:R)*|v.y| + (n:R)^2*|v.z|
    |top j v| ≤ c ∧ |mid j v| ≤ c ∧ |v.z| ≤ c := by
  have c1 : (1:R) ≤ n := by exact_mod_cast hn
  have cj : (j:R) ≤ n := by exact_mod_cast hj
  have cn : (n:R) ≤ (n:R)^2 := by nlinarith
  have cb : (j.choose 2:R) ≤ (n:R)^2 := by
    have hb : j.choose 2 ≤ n*n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans
        (Nat.mul_le_mul hj ((Nat.sub_le _ _).trans hj))
    rw [pow_two]
    exact_mod_cast hb
  have term (w : R) (b : ℕ) : |(b:R)*w| = (b:R)*|w| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
  have hy := mul_le_mul_of_nonneg_right cj (abs_nonneg v.y)
  have hz := mul_le_mul_of_nonneg_right cb (abs_nonneg v.z)
  have h1 := mul_le_mul_of_nonneg_right c1 (abs_nonneg v.y)
  have h2 := mul_le_mul_of_nonneg_right (cj.trans cn) (abs_nonneg v.z)
  have h3 := mul_le_mul_of_nonneg_right (c1.trans cn) (abs_nonneg v.z)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold top
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [term, term]
    linarith
  · unfold mid
    apply (abs_add_le _ _).trans
    rw [term]
    linarith [abs_nonneg v.x]
  · linarith [abs_nonneg v.x, abs_nonneg v.y]

theorem early_budget {e h n p u x y z : R}
    (hn : 0 ≤ h) (hu : 0 ≤ u) (hp : h*p ≤ 4*n^2) (hs : h^2 ≤ n^2)
    (hx : x ≤ e/8) (hy : y ≤ p*u) (hz : z ≤ u) (b : R) (hb : h*b ≤ e/8) :
    x + h*(b+y) + h^2*z ≤ e/4 + 5*n^2*u := by
  have a := mul_le_mul_of_nonneg_left hy hn
  have c := mul_le_mul_of_nonneg_left hz (sq_nonneg h)
  have d := mul_le_mul_of_nonneg_right hp hu
  have f := mul_le_mul_of_nonneg_right hs hu
  linarith

theorem late_budget {e h n p u x y z : R}
    (hu : 0 ≤ u) (hn : 0 ≤ n) (hp : 0 < p) (hs : n^2 ≤ h*p) (hh : h ≤ n)
    (hx : x ≤ e/8) (hy : y ≤ u) (hz : p*z ≤ u)
    (b : R) (hb : n^2*b ≤ e/8) :
    x + n*y + n^2*(b+z) ≤ e/4 + 2*n*u := by
  have a := mul_le_mul_of_nonneg_left hy hn
  have c := mul_le_mul_of_nonneg_left hz (sq_nonneg n)
  have d := mul_le_mul_of_nonneg_right hs hu
  have f := mul_le_mul_of_nonneg_right hh (mul_nonneg hp.le hu)
  have k : n^2*z ≤ n*u := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  linarith

theorem twice_choose (n : ℕ) :
    (2:R) * (n.choose 2:R) = (n:R)*((n:R)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
      linarith

theorem second_difference (v : V R) (t : ℕ) :
    top (t+t) v - 2*top t v + top 0 v = (t:R)^2*v.z := by
  have ht := twice_choose (R:=R) t
  have h2 := twice_choose (R:=R) (t+t)
  rw [Nat.cast_add] at h2
  have hc : ((t+t).choose 2:R) - 2*(t.choose 2:R) = (t:R)^2 := by linarith
  unfold top
  rw [Nat.cast_add]
  simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero]
  linarith [congrArg (fun x : R => x*v.z) hc]

theorem quadratic_width {v : V R} {t : ℕ} {e : R}
    (ha : |top 0 v| ≤ 2*e) (hb : |top t v| ≤ 2*e)
    (hc : |top (t+t) v| ≤ 2*e) : |(t:R)^2*v.z| ≤ 8*e := by
  rw [← second_difference]
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

theorem short_residue {u v q : ℕ} (he : u%q = v%q)
    (hd : u < v+q) (hd' : v < u+q) : u=v := by
  have hz : (u:ℤ) ≡ (v:ℤ) [ZMOD (q:ℤ)] := by
    change (u:ℤ) % (q:ℤ) = (v:ℤ) % (q:ℤ)
    rw [← Int.natCast_mod, ← Int.natCast_mod, he]
  have hn : ((v:ℤ)-(u:ℤ)).natAbs < (q:ℤ).natAbs := by omega
  have ho := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp hz) hn
  omega

-- A generic finite counting certificate for the irregular message cells.
-- Each message fixes its own pair of dates, alias alphabet A and stride S.
-- An alias label and one bounded residue share the same total cap C.
theorem grid_count {Ω M : Type*} [Fintype Ω] [Fintype M]
    {N C : ℕ} (msg : Ω → M) (observed : Ω → Fin N)
    (tag free : Ω → ℕ) (A S : M → ℕ)
    (hs : ∀ m, 0 < S m) (cap : ∀ m, A m * S m ≤ C)
    (ht : ∀ i, tag i < A (msg i))
    (span : ∀ i j, msg i = msg j → observed i = observed j → tag i = tag j →
      free i < free j + S (msg i))
    (unique : ∀ i j, msg i = msg j → observed i = observed j → tag i = tag j →
      free i = free j → i = j) :
    Fintype.card Ω ≤ Fintype.card M * (N*C) := by
  let short (i : Ω) := free i % S (msg i) + S (msg i)*tag i
  have bounded (i : Ω) : short i < C := by
    have a := Nat.mod_lt (free i) (hs (msg i))
    have b := Nat.mul_le_mul_left (S (msg i)) (ht i)
    rw [Nat.mul_succ] at b
    have c := cap (msg i)
    rw [Nat.mul_comm] at c
    unfold short
    omega
  let pack (i : Ω) : M × Fin N × Fin C := (msg i, observed i, ⟨short i, bounded i⟩)
  have hinj : Function.Injective pack := by
    intro i j h
    have hm : msg i = msg j := congrArg Prod.fst h
    have hr : observed i = observed j := congrArg (fun p => p.2.1) h
    have hu : short i = short j := congrArg (fun p => p.2.2.val) h
    have hi := Nat.mod_lt (free i) (hs (msg i))
    have hj := Nat.mod_lt (free j) (hs (msg j))
    unfold short at hu
    rw [← hm] at hu hj
    have ht' := congrArg (fun t : ℕ => t / S (msg i)) hu
    simp only [Nat.add_mul_div_left _ _ (hs (msg i)), Nat.div_eq_of_lt hi,
      Nat.div_eq_of_lt hj, zero_add] at ht'
    rw [ht'] at hu
    have hm' := Nat.add_right_cancel hu
    have h1 := span i j hm hr ht'
    have h2 := span j i hm.symm hr.symm ht'.symm
    rw [← hm] at h2
    exact unique i j hm hr ht' (short_residue hm' h1 h2)
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective pack hinj

-- A four-state witness under the same dynamics, epsilon = 1/128.
-- Inputs are two bits: y-significance at 1/128, z-offset at 1/2.
def bit : Bool → ℤ | false => 0 | true => 1

def toy (p : Bool × Bool) : V R := ⟨0, (bit p.1:R)/128, (bit p.2:R)/2⟩

-- Only the specified bit is required: z at date 0 and y at positive dates.
def prediction (j : ℕ) (observed : Bool) : V R :=
  if j = 0 then toy (false,observed) else orbit j (toy (observed,false))

def toyRead (j : ℕ) (p : Bool × Bool) : Bool := if j = 0 then p.2 else p.1

def diff (v w : V R) : V R := ⟨v.x-w.x, v.y-w.y, v.z-w.z⟩

theorem toy_zero_bits (p : Bool × Bool) (j : ℕ) :
    circleBox ((2:R)^j/128) (diff (orbit j (toy p)) (prediction j (toyRead j p))) := by
  cases j with
  | zero =>
    refine ⟨⟨0, ?_⟩,⟨0, ?_⟩,⟨0, ?_⟩⟩ <;> cases p with | mk a b =>
      cases a <;> norm_num [toyRead, prediction, bit, diff, toy, orbit]
  | succ n =>
    have per (a : ℤ) :
        (2:R)^(n+1) * ((a:R) * ((bit p.2:R)/2)) =
        (((2:ℤ)^n*a*bit p.2 : ℤ) : R) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ]
      ring
    have hbit : bit false = 0 := rfl
    simp only [toyRead, Nat.succ_ne_zero, ite_false, prediction, orbit_formula,
      circleBox, near, diff, top, mid, toy, hbit, Int.cast_zero, zero_div, mul_zero, add_zero, sub_zero]
    refine ⟨⟨(2:ℤ)^n*(n+1).choose 2*bit p.2,?_⟩,
      ⟨(2:ℤ)^n*(n+1)*bit p.2,?_⟩,⟨(2:ℤ)^n*1*bit p.2,?_⟩⟩
    · rw [← per, Int.cast_natCast, mul_add, add_sub_cancel_left, sub_self, abs_zero]
      positivity
    · rw [← per, Int.cast_add, Int.cast_one, Int.cast_natCast, Nat.cast_succ,
        mul_add, add_sub_cancel_left, sub_self, abs_zero]
      positivity
    · rw [← per, Int.cast_one, one_mul, sub_self, abs_zero]
      positivity

theorem incompatible {e a b c : R} (h0 : 2*e < b-a) (h1 : b-a < 1-2*e)
    (ha : near e (a-c)) (hb : near e (b-c)) : False := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  rw [abs_le] at hs ht
  have hl : ((0:ℤ):R) < ((t-s:ℤ):R) := by rw [Int.cast_zero, Int.cast_sub]; linarith
  have hu : ((t-s:ℤ):R) < ((1:ℤ):R) := by rw [Int.cast_one, Int.cast_sub]; linarith
  have hl' : 0 < t-s := Int.cast_lt.mp hl
  have hu' : t-s < 1 := Int.cast_lt.mp hu
  omega

-- Two necessary scalar tests on an arbitrary predictor.
def passes (p : Bool × Bool) (early late : R) : Prop :=
  near (1/128) ((toy p).z-early) ∧ near (8/128) ((orbit 3 (toy p)).x-late)

theorem toy_unique {p q : Bool × Bool} {a b : R}
    (hp : passes p a b) (hq : passes q a b) : p = q := by
  have hz : p.2 = q.2 := by
    have h1 := hp.1
    have h2 := hq.1
    unfold toy at h1 h2
    cases e : p.2 <;> cases f : q.2
    · rfl
    · rw [e] at h1
      rw [f] at h2
      exact False.elim (incompatible (by norm_num [bit]) (by norm_num [bit]) h1 h2)
    · rw [e] at h1
      rw [f] at h2
      exact False.elim (incompatible (by norm_num [bit]) (by norm_num [bit]) h2 h1)
    · rfl
  have hy : p.1 = q.1 := by
    have h1 := hp.2
    have h2 := hq.2
    simp only [orbit, step, toy, hz] at h1 h2
    cases e : p.1 <;> cases f : q.1
    · rfl
    · rw [e] at h1
      rw [f] at h2
      exact False.elim (incompatible (by norm_num [bit]; linarith) (by norm_num [bit]; linarith) h1 h2)
    · rw [e] at h1
      rw [f] at h2
      exact False.elim (incompatible (by norm_num [bit]; linarith) (by norm_num [bit]; linarith) h2 h1)
    · rfl
  exact Prod.ext hy hz

theorem toy_no_read {M : Type*} [Fintype M] (msg : Bool × Bool → M)
    (early late : M → R) (ok : ∀ p, passes p (early (msg p)) (late (msg p))) :
    4 ≤ Fintype.card M := by
  have inj : Function.Injective msg := by
    intro p q h
    have hp := ok p
    rw [h] at hp
    exact toy_unique hp (ok q)
  simpa using Fintype.card_le_of_injective msg inj

theorem toy_fixed_read {M : Type*} [Fintype M] (msg : Bool × Bool → M)
    (read : Bool × Bool → Bool) (early late : M × Bool → R)
    (ok : ∀ p, passes p (early (msg p,read p)) (late (msg p,read p))) :
    2 ≤ Fintype.card M := by
  have inj : Function.Injective (fun p => (msg p, read p)) := by
    intro p q h
    have hp := ok p
    change (msg p, read p) = (msg q, read q) at h
    rw [h] at hp
    exact toy_unique hp (ok q)
  have card := Fintype.card_le_of_injective _ inj
  simp at card
  omega

#print axioms orbit_formula
#print axioms orbit_add
#print axioms alias_term
#print axioms recover_left
#print axioms recover_right
#print axioms adjacent_index
#print axioms modular_lift
#print axioms add_bound
#print axioms grow_step
#print axioms grow
#print axioms no_wrap
#print axioms unwrap_later
#print axioms normalize
#print axioms two_dates
#print axioms sliced
#print axioms three_dates
#print axioms noisy_transfer
#print axioms response_box
#print axioms early_budget
#print axioms late_budget
#print axioms twice_choose
#print axioms second_difference
#print axioms quadratic_width
#print axioms short_residue
#print axioms grid_count
#print axioms toy_zero_bits
#print axioms incompatible
#print axioms toy_unique
#print axioms toy_no_read
#print axioms toy_fixed_read

end ClockGeometry
