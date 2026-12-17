import Order
/-! Independent bit-flip errors, exact product posterior tilt, and a
    nonvanishing oracle advantage at the numerical witness scale. -/
namespace LateMask
set_option maxHeartbeats 3000000

def bern (p : Rat) : {n : Nat} → Word n → Rat
  | _, .nil => 1
  | _, .cons b x => (if b then p else 1-p) * bern p x

def atten (r : Rat) : {n : Nat} → Word n → Rat
  | _, .nil => 1
  | _, .cons b x => (if b then r else 1) * atten r x

def flip : {n : Nat} → Word n → Word n → Word n
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons e es => .cons (x ^^ e) (flip xs es)

theorem flip_back {n : Nat} (x e : Word n) : flip (flip x e) e = x := by
  induction x with
  | nil => cases e; rfl
  | cons x xs ih =>
    cases e with
    | cons e es =>
      rw [flip,flip,ih]
      cases x <;> cases e <;> rfl

def noise (d : Rat) : {n : Nat} → (Word n → Rat) → Rat
  | 0, f => f .nil
  | _+1, f => (1-d)*noise d (fun x => f (.cons false x)) +
      d*noise d (fun x => f (.cons true x))

theorem noise_scale {n : Nat} (d c : Rat) (f : Word n → Rat) :
    noise d (fun x => c*f x) = c*noise d f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [noise,ih]
    grind

theorem atom_edge (d : Rat) (x y : Bool) :
    (1-d)*sign (x && (y ^^ false)) + d*sign (x && (y ^^ true)) =
      sign (x && y) * (if x then 1-2*d else 1) := by
  cases x <;> cases y <;> simp [sign] <;> grind

theorem wal_noisy {n : Nat} (d : Rat) (x y : Word n) :
    noise d (fun e => wal x (flip y e)) = wal x y * atten (1-2*d) x := by
  induction x with
  | nil => cases y; simp [noise,wal,atten,flip]
  | cons x xs ih =>
    cases y with
    | cons y ys =>
      simp only [noise,flip,wal,noise_scale,ih,atten]
      have := atom_edge d x y
      grind

def signal {n : Nat} (x y : Word n) (u q : Bool) :=
  u ^^ targ ((bits x).zip (bits y)) false q

def gain {n : Nat} (x y : Word n) (u q answer : Bool) :=
  sign (answer ^^ signal x y u q)

theorem gain_wal {n : Nat} (x y : Word n) (u q answer : Bool) :
    gain x y u q answer = (sign answer * sign u * sign (q && odd x)) * wal x y := by
  unfold gain signal
  rw [sign_xor,sign_xor,tag_wal]; grind

def noisyGain {n : Nat} (d d0 : Rat) (x y : Word n) (u q answer : Bool) :=
  (1-d0) * noise d (fun e => gain x (flip y e) u q answer) +
    d0 * noise d (fun e => gain x (flip y e) (!u) q answer)

theorem conditional_gain {n : Nat} (d d0 : Rat) (x y : Word n) (u q answer : Bool) :
    noisyGain d d0 x y u q answer = (1-2*d0) * atten (1-2*d) x * gain x y u q answer := by
  simp only [noisyGain,gain_wal,noise_scale,wal_noisy]
  have h : sign (!u) = -sign u := by cases u <;> simp [sign] <;> grind
  rw [h]; grind

theorem tilted {n : Nat} (p t r z : Rat) (h0 : 1-p=z*(1-t)) (h1 : p*r=z*t)
    (x : Word n) : bern p x * atten r x = z^n * bern t x := by
  induction x with
  | nil => simp [bern,atten,Rat.pow_zero]
  | cons b x ih =>
    rw [bern,atten,bern,Rat.pow_succ]
    cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> grind

theorem expected_tilt {n : Nat} (p t d d0 z : Rat)
    (h0 : 1-p=z*(1-t)) (h1 : p*(1-2*d)=z*t) (x y : Word n) (u q answer : Bool) :
    bern p x * noisyGain d d0 x y u q answer =
      ((1-2*d0)*z^n) * (bern t x * gain x y u q answer) := by
  rw [conditional_gain]
  have := tilted p t (1-2*d) z h0 h1 x
  grind

def zScale (n : Nat) : Rat := 1 - (8*(n:Rat)+1)⁻¹

def pRaw (n : Nat) : Rat := ((n:Rat)+2) * (8*(n:Rat)+1)⁻¹ * (1/2)

def dRaw (n : Nat) : Rat := ((n:Rat)+2)⁻¹

theorem scale_ok (n : Nat) :
    1-pRaw n = zScale n*(1-1/16) ∧ pRaw n*(1-2*dRaw n) = zScale n*(1/16) := by
  have hn := Rat.natCast_nonneg (a:=n)
  have h8 := Rat.mul_inv_cancel (8*(n:Rat)+1) (by grind)
  have h2 := Rat.mul_inv_cancel ((n:Rat)+2) (by grind)
  unfold pRaw zScale dRaw
  constructor <;> grind

theorem linear_floor (d : Rat) (h0 : 0 ≤ d) (h1 : d ≤ 1) (n : Nat) :
    1-(n:Rat)*d ≤ (1-d)^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; grind
  | succ n ih =>
    have hh := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (Rat.mul_nonneg h0 h0)
    have hm := Rat.mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ 1-d)
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem scale_unit (n : Nat) : (7:Rat)/8 < zScale n ^ n ∧ zScale n ^ n ≤ 1 := by
  have hn := Rat.natCast_nonneg (a:=n)
  have hp : 0 < 8*(n:Rat)+1 := by grind
  have hi := Rat.inv_pos.mpr hp
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have ht := Rat.mul_nonneg hn (Rat.le_of_lt hi)
  have h1 : (8*(n:Rat)+1)⁻¹ ≤ 1 := by grind
  have h := linear_floor _ (Rat.le_of_lt hi) h1 n
  unfold zScale
  exact ⟨by grind, pow_unit _ (by grind) (by grind) _⟩

def anchorError (n : Nat) : Rat := (1-(4/5)*(zScale n ^ n)⁻¹)/2

theorem anchor_ok (n : Nat) :
    0 < anchorError n ∧ anchorError n < 1/2 ∧ (1-2*anchorError n)*zScale n^n = 4/5 := by
  obtain ⟨hl,hu⟩ := scale_unit n
  have hp : 0 < zScale n ^ n := by grind
  have hi := Rat.inv_pos.mpr hp
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have ht := Rat.mul_lt_mul_of_pos_left hl hi
  unfold anchorError
  exact ⟨by grind,by grind,by grind⟩

theorem ordinary_ok {n : Nat} (h : 0 < n) :
    0 < pRaw n ∧ pRaw n < 1/2 ∧ 0 < dRaw n ∧ dRaw n < 1/2 := by
  have hn := Rat.natCast_pos.mpr h
  have hp : 0 < 8*(n:Rat)+1 := by grind
  have hd : 0 < (n:Rat)+2 := by grind
  have hi := Rat.inv_pos.mpr hp
  have hj := Rat.inv_pos.mpr hd
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)
  have hx := Rat.mul_pos hn hi
  have hy := Rat.mul_pos hn hj
  have h3 : (1:Rat) ≤ n := Rat.natCast_le_natCast.mpr h
  have ht := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hi)
  unfold pRaw dRaw
  exact ⟨by grind,by grind,by grind,by grind⟩

theorem numeric_tilt {n : Nat} (x y : Word n) (u q answer : Bool) :
    bern (pRaw n) x * noisyGain (dRaw n) (anchorError n) x y u q answer =
      (4/5) * (bern (1/16) x * gain x y u q answer) := by
  obtain ⟨h0,h1⟩ := scale_ok n
  rw [expected_tilt _ _ _ _ _ h0 h1, (anchor_ok n).2.2]


theorem ones_le {n : Nat} (x : Word n) : ones x ≤ n := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih => rw [ones]; split <;> omega

theorem bern_num {n : Nat} (x : Word n) :
    bern (1/16) x * (den n:Rat) = (num x:Rat) := by
  induction x with
  | nil => simp [bern,den,num,ones]
  | @cons n b x ih =>
    have hl := ones_le x
    unfold den num at ih ⊢
    rw [bern,ones, Nat.pow_succ 16, Rat.natCast_mul]
    cases b
    · simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      rw [show n+1-ones x = (n-ones x)+1 by omega, Nat.pow_succ 15, Rat.natCast_mul]
      grind
    · simp only [ite_true, Nat.add_sub_add_right]
      grind

theorem source_eq {n : Nat} (h : value (pascal n) (fun k => 15^(n-k)) = den n)
    (x : Word n) : (source n h).mass x = bern (1/16) x := by
  change (num x:Rat) * (den n:Rat)⁻¹ = _
  rw [← bern_num, Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (den_pos n)), Rat.mul_one]

end LateMask
