import Pin
/-!
 Binary read clock for the FIFO converse. Fixing odd masks and odd evidence
 leaves independent even masks and even evidence. Each selected load and feed
 still includes the intervening fixed bits at their original ticks.
-/
namespace LateMask
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def weave : {w : Nat} → Word w → Word w → List Bool
  | _, .nil, .nil => []
  | _, .cons a x, .cons b y => a :: b :: weave x y

theorem weave_length {w : Nat} (x y : Word w) : (weave x y).length = w+w := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      simp only [weave,List.length_cons,ih]
      omega

structure Span (w : Nat) where
  prevY : Option (Word w)
  nextX : Option (Word w)

def halfLen {w : Nat} (m : Option (Word w)) := if m.isSome then w+w else w
def leftHalf {w : Nat} (a : Span w) (x : Word w) :=
  match a.prevY with
  | some y => weave y x
  | none => bits x

def rightHalf {w : Nat} (a : Span w) (y : Word w) :=
  match a.nextX with
  | some x => weave y x
  | none => bits y

def spanLen {w : Nat} (a : Span w) := halfLen a.prevY + halfLen a.nextX

theorem left_length {w : Nat} (a : Span w) (x : Word w) :
    (leftHalf a x).length = halfLen a.prevY := by
  unfold leftHalf halfLen
  cases a.prevY <;> simp [bits_length, weave_length]

theorem right_length {w : Nat} (a : Span w) (y : Word w) :
    (rightHalf a y).length = halfLen a.nextX := by
  unfold rightHalf halfLen
  cases a.nextX <;> simp [bits_length, weave_length]

theorem span_length {w : Nat} (a : Span w) (x y : Word w) :
    (leftHalf a x ++ rightHalf a y).length = spanLen a := by
  rw [List.length_append,left_length,right_length]; rfl

abbrev Clock (M : Nat) := Nat → Fin M → Bool → Fin M

def scan {M : Nat} (δ : Clock M) : Nat → Fin M → List Bool → Fin M
  | _, s, [] => s
  | k, s, b::l => scan δ (k+1) (δ k s b) l

theorem scan_cat {M : Nat} (δ : Clock M) (k : Nat) (s : Fin M) (l r : List Bool) :
    scan δ k s (l++r) = scan δ (k+l.length) (scan δ k s l) r := by
  induction l generalizing k s with
  | nil => simp [scan]
  | cons x l ih =>
    simp only [List.cons_append, scan, ih, List.length_cons]
    rw [show k+1+l.length = k+(l.length+1) by omega]

def compile {w M : Nat} (δ : Clock M) (phase : Word w → Bool) :
    List (Span w) → Nat → List (Block w M (Fin M))
  | [], _ => []
  | a::l, k =>
    { phase := phase
      load := fun s x => scan δ k s (leftHalf a x)
      feed := fun m y => scan δ (k + halfLen a.prevY) m (rightHalf a y) } ::
      compile δ phase l (k + spanLen a)

theorem compile_len {w M : Nat} (δ : Clock M) (phase : Word w → Bool)
    (l : List (Span w)) (k : Nat) : (compile δ phase l k).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [compile, ih]

def tapeValue {w M : Nat} (d : Source w) (δ : Clock M) (phase : Word w → Bool)
    (v : Fin M → Rat) : List (Span w) → Nat → Fin M → Rat
  | [], _, s => v s
  | a::l, k, s =>
    total (words w) (fun x => d.mass x *
      E (fun y => test phase x y * tapeValue d δ phase v l (k + spanLen a)
        (scan δ k s (leftHalf a x ++ rightHalf a y))))

theorem compile_value {w M : Nat} (d : Source w) (δ : Clock M) (phase : Word w → Bool)
    (v : Fin M → Rat) (l : List (Span w)) (k : Nat) (s : Fin M) :
    tapeValue d δ phase v l k s = run d v (compile δ phase l k) s := by
  induction l generalizing k s with
  | nil => rfl
  | cons a l ih =>
    rw [tapeValue, compile,run]
    unfold step row corr
    simp only [scan_cat,left_length,ih]

theorem tape_bound {w M : Nat} (d : Source w) (a : Rat) (ha : Cap d M a) (ha0 : 0 ≤ a)
    (δ : Clock M) (phase : Word w → Bool) (v : Fin M → Rat) (hv : Bounded v 1)
    (l : List (Span w)) (k : Nat) (s : Fin M) :
    tapeValue d δ phase v l k s ≤ ((1+a)/2)^l.length := by
  rw [compile_value]
  have ht := (run_bound d a ha ha0 v hv (compile δ phase l k) s).2
  rwa [compile_len] at ht

theorem decay (d : Rat) (h : 0 ≤ d) (hu : d ≤ 1) (n : Nat) :
    (1-d)^n * (1+(n:Rat)*d) ≤ 1 := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ n ih =>
    have hn := Rat.natCast_nonneg (a:=n)
    have hh := Rat.mul_nonneg (Rat.mul_nonneg h h) hn
    have hh' := Rat.mul_nonneg h h
    have hs : (1-d)*(1+((n+1:Nat):Rat)*d) ≤ 1+(n:Rat)*d := by
      rw [Rat.natCast_add]; grind
    have hp := Rat.mul_le_mul_of_nonneg_left hs (Rat.pow_nonneg (n:=n) (by grind : 0 ≤ 1-d))
    rw [Rat.pow_succ]
    grind

theorem arithmetic512 (n : Nat) (hn : n = 512) (z : Rat)
    (hz : z ≤ ((1+1999/2000)/2)^n) : z ≤ 8/9 := by
  have ht := decay (1/4000) (by grind) (by grind) n
  have he : (1:Rat)-1/4000 = (1+1999/2000)/2 := by grind
  rw [he] at ht
  have hn' : (n:Rat) = 512 := by rw [hn]; rfl
  rw [hn'] at ht
  grind

theorem fifo40 (δ : Clock (2^40)) (phase : Word 64 → Bool)
    (v : Fin (2^40) → Rat) (hv : Bounded v 1)
    (l : List (Span 64)) (hl : l.length = 512) (k : Nat) (s : Fin (2^40)) :
    tapeValue (source 64 normal64) δ phase v l k s ≤ 8/9 :=
  arithmetic512 _ hl _ (tape_bound _ _ cap40 (by grind) δ phase v hv l k s)

/-- Correlation is normalized to the oracle. See Noise.numeric_tilt for the
    independent noise realization. clean_noisy is a scalar identity only. -/
def error (ρ gain : Rat) := (1-ρ*gain)/2

theorem clean_noisy (ρ g : Rat) :
    ρ*((1-g)/2)+(1-ρ)/2 = error ρ g := by unfold error; grind

theorem noise_target (g : Rat) : error (4/5) g ≤ 7/50 ↔ 9/10 ≤ g := by
  unfold error; grind

theorem pin_error (l : List (Bool × Bool)) (ys : Word 63) (q : Bool) :
    error (4/5) (pinAverage book (source 63 normal63) l ys q) ≤ 7/50 :=
  (noise_target _).mpr (pin_success _ _ _)

theorem fifo_error (δ : Clock (2^40)) (phase : Word 64 → Bool)
    (v : Fin (2^40) → Rat) (hv : Bounded v 1)
    (l : List (Span 64)) (hl : l.length = 512) (k : Nat) (s : Fin (2^40)) :
    7/50 < error (4/5) (tapeValue (source 64 normal64) δ phase v l k s) := by
  have h := fifo40 δ phase v hv l hl k s
  have h' : (8:Rat)/9 < 9/10 := by grind
  have hh := noise_target (tapeValue (source 64 normal64) δ phase v l k s)
  grind

end LateMask
