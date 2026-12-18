import Std

/- Bit packing, support-path accounting and exact synthetic risk certificates.
   Integers throughout. No floating point, compiler trust or external packages. -/
namespace NoisyAmortization

theorem mapDistinct {α β : Type} (f : α → β)
    (inj : ∀ x y, f x = f y → x = y)
    (l : List α) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht⟩
    intro hx
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp hx
    exact hn ((inj y x eq) ▸ hy)

/-- It already suffices to demand the k unit directions without current calls.
    The encoder can even be given the true law. -/
theorem exactUnitRowsNeedWidth {k W : Nat}
    (enc : Fin (2^k) → Fin (2^W))
    (read : Fin (2^W) → Fin k → Bool)
    (ok : ∀ t i, read (enc t) i = t.val.testBit i.val) : k ≤ W := by
  have inj : ∀ x y, enc x = enc y → x = y := by
    intro x y eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · exact (ok x ⟨i, hi⟩).symm.trans ((congrArg (fun s => read s ⟨i, hi⟩) eq).trans
        (ok y ⟨i, hi⟩))
    · have h : 2^k ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt h)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt h)).symm
  have hn := mapDistinct enc inj _ (List.nodup_finRange _)
  have bound := hn.length_le_of_subset
    (l₂ := List.finRange (2^W)) (fun {s} _ => List.mem_finRange s)
  simp only [List.length_map, List.length_finRange] at bound
  by_cases h : W < k
  · exact False.elim ((Nat.not_le_of_lt (Nat.pow_lt_pow_right (a := 2)
      (by decide) h)) bound)
  · omega

/- Each edge represents one possible root, including its charge. -/
variable {α : Type} {E : α → Nat → α → Prop}

inductive Path (E : α → Nat → α → Prop) : α → Nat → Nat → α → Prop
  | empty (x : α) : Path E x 0 0 x
  | cons {x y z : α} {n c b : Nat} : E x c y → Path E y n b z →
      Path E x (n+1) (c+b) z

theorem costPotential (v : α → Nat) (rate : Nat)
    (localBound : ∀ x c y, E x c y → c + v y ≤ rate + v x)
    {x z : α} {n cost : Nat} (run : Path E x n cost z) :
    cost + v z ≤ n*rate + v x := by
  induction run with
  | empty => simp
  | @cons x y z n c b edge _ ih =>
    have h := localBound x c y edge
    rw [Nat.succ_mul]
    omega

theorem extendLoop {s x : α} {c n b : Nat} (edge : E s c s)
    (pre : Path E x n b s) (m : Nat) : Path E x (n+m) (b+m*c) s := by
  induction pre with
  | empty y =>
    simp only [Nat.zero_add]
    induction m with
    | zero => simpa using Path.empty (E := E) y
    | succ j ih =>
      rw [Nat.succ_mul, Nat.add_comm (j*c)]
      exact Path.cons edge ih
  | @cons x y z n d b e _ ih =>
    rw [Nat.add_assoc d b, Nat.succ_add]
    exact Path.cons e (ih edge)

/-- Autonomy and support concatenation make a pathwise self-loop expensive. -/
theorem loopCap {s x : α} {c n b Q : Nat} (edge : E s c s)
    (pre : Path E x n b s) (m : Nat)
    (safe : ∀ cost, Path E x (n+m) cost s → cost ≤ Q) : b + m*c ≤ Q :=
  safe _ (extendLoop edge pre m)

/-- Empty or one signed menu entry. Six signed entries and one empty state
    fit in three bits. A nonempty entry is never changed. -/
def MenuEdge (s : Fin 7) (c : Nat) (t : Fin 7) : Prop :=
  (c = 0 ∧ s = t) ∨ (s.val = 0 ∧ c = 1 ∧ t.val ≠ 0)

def credit (s : Fin 7) : Nat := if s.val = 0 then 1 else 0

theorem menuBudget {x y : Fin 7} {n c : Nat} (r : Path MenuEdge x n c y) :
    c ≤ 1 := by
  have h := costPotential credit 0 (E := MenuEdge) (by
    intro s a t e
    rcases e with ⟨rfl, rfl⟩ | ⟨he, rfl, hf⟩
    · simp
    · simp [credit, he, hf]) r
  have small : credit x ≤ 1 := by unfold credit; split <;> decide
  rw [Nat.mul_zero] at h
  omega

/- Two-bit worlds and one-bit persistent states. The sign b and matched
   reference cancel. Four enumerates two fair bits with unit weights. -/
def four (f : Bool → Bool → Nat) : Nat :=
  f false false + f false true + f true false + f true true

def parity (a b x y : Bool) : Bool := (a && x) ^^ (b && y)
def err (x y : Bool) : Nat := if x = y then 0 else 1

def cell (code : Bool → Bool → Bool) (s x y z : Bool) : Nat :=
  four fun a b =>
    if code a b = s then err (parity a b x y) z else 0

def oracleLoss (code : Bool → Bool → Bool) : Nat :=
  four fun x y =>
    min (cell code false x y false) (cell code false x y true) +
    min (cell code true x y false) (cell code true x y true)

def tab (a b c d i j : Bool) : Bool :=
  if i then (if j then d else c) else (if j then b else a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem allPartitions : ∀ a b c d, 3 ≤ oracleLoss (tab a b c d) := by
  decide

theorem oracleFloor (code : Bool → Bool → Bool) : 3 ≤ oracleLoss code := by
  have e : code = tab (code false false) (code false true)
      (code true false) (code true true) := by
    funext i j
    cases i <;> cases j <;> rfl
  rw [e]
  apply allPartitions

/-- Two independent BSC(1/4) replies. Joint scale 32 for a fair target. -/
def voteLoss (a b c d : Bool) : Nat :=
  9*err a false + 3*err b false + 3*err c false + err d false +
  err a true + 3*err b true + 3*err c true + 9*err d true

theorem repetitionFloor :
    (∀ a b c d, 8 ≤ voteLoss a b c d) ∧ voteLoss false false true true = 8 := by
  decide

/-- F and G are independent noise bits. When y is true the second bit
    is a dummy in this probability sum. No flip is observed by the policy. -/
def noise (f : Bool → Bool → Nat) : Nat :=
  9*f false false + 3*f false true + 3*f true false + f true true

def tieUpdate (s u v : Bool) : Bool := if u = v then u else s

def oneStep (a b s x y f g : Bool) : Bool × Bool :=
  if y then (s, parity a b x y ^^ f)
  else
    let t := tieUpdate s (a ^^ f) (a ^^ g)
    (t, x && t)

def mistakes (a b s : Bool) : Nat :=
  four fun x y => noise fun f g =>
    err (oneStep a b s x y f g).2 (parity a b x y)

def nextWrong (a b s : Bool) : Nat :=
  four fun x y => noise fun f g =>
    err (oneStep a b s x y f g).1 a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem oneStepCounts : ∀ a b s,
    mistakes a b s = 9 + 6*err s a ∧
    nextWrong a b s = 2 + 44*err s a := by
  decide

/-- (mass, incorrect state mass, cumulative expected mistakes times mass).
    Every recursive step multiplies the common denominator by 64. -/
structure Totals where
  mass : Nat
  wrong : Nat
  loss : Nat

def advance (r : Totals) : Totals :=
  ⟨64*r.mass, 2*r.mass+44*r.wrong, 64*r.loss+9*r.mass+6*r.wrong⟩

theorem aggregate (u v : Nat) (a b : Bool) :
    u*mistakes a b a + v*mistakes a b (!a) = 9*(u+v) + 6*v ∧
    u*nextWrong a b a + v*nextWrong a b (!a) = 2*(u+v) + 44*v := by
  rw [(oneStepCounts a b a).1, (oneStepCounts a b (!a)).1,
      (oneStepCounts a b a).2, (oneStepCounts a b (!a)).2]
  cases a <;> simp [err] <;> omega

def totals (start : Totals) : Nat → Totals
  | 0 => start
  | n+1 => advance (totals start n)

theorem massDenom (r : Totals) (n : Nat) :
    (totals r n).mass = 64^n*r.mass := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    simp only [totals, advance, ih, Nat.pow_succ, Nat.mul_assoc]
    rw [Nat.mul_left_comm]

def smaller (n : Nat) (r : Totals) : Bool := 16*r.loss < 3*(n*r.mass)

set_option maxRecDepth 4096 in
theorem eightRootSeparation :
    (∀ a : Bool, smaller 8 (totals ⟨1, err false a, 0⟩ 8) = true) ∧
    (totals ⟨1, 1, 0⟩ 8).loss * 137438953472 = 25022900109 * (8*64^8) ∧
    (totals ⟨1, 0, 0⟩ 8).loss * 137438953472 = 20126170011 * (8*64^8) := by
  decide

theorem twoRootSeparation :
    smaller 2 (totals ⟨2, 1, 0⟩ 2) = true ∧
    (totals ⟨2, 1, 0⟩ 2).loss * 512 = 93 * (2*2*64^2) ∧
    smaller 2 (totals ⟨1, 1, 0⟩ 2) = false := by
  decide

/-- Spare-return controller. x,y are the two bits of w, b is the sign
    and z is the delivered reference. The comparison below is made after
    cancelling their known XOR on both prediction and truth. -/
def spareStep (a d s x y b z f g : Bool) : Bool × Bool :=
  let u := parity a d x y ^^ f
  let v := a ^^ g
  let rank := 4 * b.toNat + 2 * z.toNat + u.toNat
  let guess :=
    if x && (!y) && (u != v) then decide (rank < 3 + 4*s.toNat)
    else if x || y then u else false
  (v, guess)

def spareLoss (a d s : Bool) : Nat :=
  four fun x y => four fun b z => noise fun f g =>
    err (spareStep a d s x y b z f g).2 (parity a d x y)

def sparePlus (a d s : Bool) : Nat :=
  four fun x y => four fun b z => noise fun f g =>
    (spareStep a d s x y b z f g).1.toNat

/- 4 directions, 4 signs and references, noise weight 16. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem spareCounts : ∀ a d s,
    spareLoss a d s = (if a then (if s then 39 else 51)
                        else (if s then 57 else 45)) ∧
    sparePlus a d s = (if a then 192 else 64) := by
  decide +kernel

def spareBoth (a d : Bool) : Nat :=
  let t := sparePlus a d false
  256 * spareLoss a d false + (256 - t) * spareLoss a d false + t * spareLoss a d true

/-- Every law, initial zero, one persistent bit, mean denominator 2*256^2. -/
theorem deterministicTwoRoots (a d : Bool) :
    spareBoth a d * 512 = 93 * (2 * 256^2) ∧
    16 * spareBoth a d < 3 * (2 * 256^2) := by
  unfold spareBoth
  rw [(spareCounts a d false).1, (spareCounts a d false).2,
      (spareCounts a d true).1]
  cases a <;> decide

/- Weighted transition coefficient in the autonomous converse at p=1/4.
   For each reply leaf choose the best sign. The four law weights are
   (45,-16,-16,-16) on scale 16. Leaf probabilities also have scale 16. -/
def wt (a d x y r : Bool) : Nat :=
  if parity a d x y = r then 3 else 1

def absLeaf (x y u v r t : Bool) : Nat :=
  let q := fun a d => wt a d x y r * wt a d u v t
  let positive := 45 * q false false
  let negative := 16 * (q false true + q true false + q true true)
  (positive - negative) + (negative - positive)

def statScore (x y u v i j : Bool) : Nat :=
  absLeaf x y u v false false + absLeaf x y u v false true +
  absLeaf x y i j true false + absLeaf x y i j true true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem weightedTransition : ∀ x y u v i j,
    statScore x y u v i j ≤ 634 ∧
    ((x = false ∧ y = false) ∨ (u = false ∧ v = false) ∨ (x = u ∧ y = v) →
      statScore x y u v i j ≤ 506) := by
  decide +kernel

/- Direct enumeration of the homogeneous equalizer. The first row of the
   ordered basis is the nonzero request with weight 3, or a substitute
   in the zero-request case with weight 1. Six bases times four times
   sixteen gives the common denominator 384. -/
def basisSum (f : Bool → Bool → Bool → Bool → Nat) : Nat :=
  f true false false true + f true false true true +
  f false true true false + f false true true true +
  f true true true false + f true true false true

def equalizer (a d s zero x y u v f g : Bool) : Bool × Bool :=
  let b := parity a d x y ^^ f
  let c := (if zero || (s && !b) then parity a d u v else parity a d x y) ^^ g
  let predict := if zero then false else if b = c then b else !s
  (!b && !c, predict)

def equalCount (a d s label : Bool) : Nat :=
  basisSum fun x y u v =>
    noise fun f g =>
      let score := fun zero =>
        let out := equalizer a d s zero x y u v f g
        if label then out.1.toNat
        else err out.2 (if zero then false else parity a d x y)
      score true + 3 * score false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem equalizerCounts : ∀ a d s,
    equalCount a d s false =
      (if a || d then (if s then 90 else 54) else (if s then 18 else 126)) ∧
    equalCount a d s true =
      (if a || d then (if s then 56 else 80) else 216) := by
  decide +kernel

def equalizerBoth (a d : Bool) : Nat :=
  let loss := fun s => equalCount a d s false
  let plus := fun s => equalCount a d s true
  let both := fun s =>
    384 * loss s + plus s * loss true + (384 - plus s) * loss false
  101 * both true + 88 * both false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem equalizerRisk : ∀ a d,
    equalizerBoth a d * 21504 = 3739 * (2 * 189 * 384^2) ∧
    177 * 21504 < 3739 * 1024 ∧ 3739 * 512 < 93 * 21504 := by
  decide +kernel

/- Deterministic frontiers at two roots, (25e). a,d and x,y are the
   low and high bits of the law and direction. In the zero-row case
   (b,z) selects the addresses 1,2,3,1 in order. The linear successor
   (i,j) ↦ (j,i xor j) cycles the three nonzero directions. -/
def detStart (hom a d x y b z f g : Bool) : Bool × Bool :=
  let nz := x || y
  let i := if nz then x else b || !z
  let j := if nz then y else b ^^ z
  let u := parity a d i j ^^ f
  let twice := hom && nz && !b
  let r := (if twice || u then parity a d i j else parity a d j (i ^^ j)) ^^ g
  let guess := nz && (u || (twice && r))
  let next := if hom then !r || (x && !y && !b && !z && !u)
              else !r && (!u || !nz)
  (next, guess)

def detService (a d s x y f g : Bool) : Bool :=
  let t := parity a d x y
  (x || y) && tieUpdate (!s) (t ^^ f) (t ^^ g)

def detMass (hom a d countSwitch : Bool) : Nat :=
  four fun x y => four fun b z => noise fun f g =>
    let result := detStart hom a d x y b z f g
    if countSwitch then result.1.toNat else err result.2 (parity a d x y)

def detSecond (a d s : Bool) : Nat :=
  4 * four fun x y => noise fun f g =>
    err (detService a d s x y f g) (parity a d x y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem detRawCounts : ∀ hom a d,
    detMass hom a d false = (if hom then (if a || d then 42 else 66) else 48) ∧
    detMass hom a d true =
      (if hom then (if a && d then 95 else if a || d then 97 else 195)
       else (if a && d then 48 else if a || d then 50 else 156)) ∧
    detSecond a d false = (if a || d then 36 else 84) ∧
    detSecond a d true = (if a || d then 60 else 12) := by
  decide +kernel

def detSum (hom a d : Bool) : Nat :=
  let m := detMass hom a d true
  let first := detMass hom a d false
  let stay := if hom then first else detSecond a d false
  256 * first + (256-m) * stay + m * detSecond a d true

theorem detRisks (hom a d : Bool) :
    detSum hom a d =
      96*256 - (if hom then (if a && d then 1362 else if a || d then 1326 else 1314)
                else (if a && d then 1920 else if a || d then 1872 else 2016)) := by
  obtain ⟨h1, h2, h3, h4⟩ := detRawCounts hom a d
  unfold detSum
  rw [h1, h2, h3, h4]
  cases hom <;> cases a <;> cases d <;> decide

theorem detComparisons :
    (96*256-1872)*8192 = 1419 * (2 * 256^2) ∧
    (96*256-1314)*65536 = 11631 * (2 * 256^2) ∧
    177 * 8192 < 1419 * 1024 ∧ 1419 * 21504 < 3739 * 8192 ∧
    3739 * 65536 < 11631 * 21504 ∧ 11631 * 512 < 93 * 65536 := by
  decide

/- Last three boxes of the deterministic autonomous converse. d_i is
   the slack of the first-root gain below its upper cover. The box
   reduction and the origin of the transition bounds are external. -/
theorem detLastBoxes (p q r s a b c d : Int)
    (slack : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d)
    (support : 3*p - q - r - s ≤ 320)
    (joint : 3*p - q - r - s ≤ 296 ∨ 4 ≤ a+b+c+d)
    (larger :
      (1314 < -9216+48*p-256*a ∧ 1314 < 3072-18*q-256*b ∧
       1314 < 3072-18*r-256*c ∧ 1314 < 3072-12*s-256*d) ∨
      (1314 < -9216+51*p-256*a ∧ 1314 < 3072-21*q-256*b ∧
       1314 < 3072-15*r-256*c ∧ 1314 < 3072-15*s-256*d) ∨
      (1314 < -9216+54*p-256*a ∧ 1314 < 3072-18*q-256*b ∧
       1314 < 3072-18*r-256*c ∧ 1314 < 3072-18*s-256*d)) : False := by
  omega

/- Public-clock arithmetic after orienting the three coefficients.
   a,b,c,d are first gains in units of three. -/
theorem detPublicLattice (p q r s a b c d : Int)
    (balanced : a+b+c+d = 0)
    (same : (a-b)%2 = 0 ∧ (a-c)%2 = 0 ∧ (a-d)%2 = 0)
    (mass : 144 ≤ p ∧ p ≤ 195)
    (dist : 90 ≤ p-q ∧ p-q ≤ 128 ∧ 90 ≤ p-r ∧ p-r ≤ 128 ∧
            90 ≤ p-s ∧ p-s ≤ 128)
    (peak : 3*p-q-r-s = 316 ∨ (3*p-q-r-s = 320 ∧ p%3 = 0))
    (larger : 1872 < 768*a+36*(2*p-256) ∧ 1872 < 768*b+12*(256-2*q) ∧
              1872 < 768*c+12*(256-2*r) ∧ 1872 < 768*d+12*(256-2*s)) : False := by
  have l1 : -2 ≤ a+3*b := by omega
  have l2 : -2 ≤ a+3*c := by omega
  have l3 : -2 ≤ a+3*d := by omega
  have comb : (a+3*b = 0 ∧ a+3*c = 0 ∧ a+3*d = 0) ∨
        (a+3*b = -2 ∧ a+3*c = -2) ∨ (a+3*b = -2 ∧ a+3*d = -2) ∨
        (a+3*c = -2 ∧ a+3*d = -2) := by omega
  rcases comb with eq | h | h | h
  · have ub : p = 155+32*b := by omega
    have options : b = 0 ∨ b = 1 := by omega
    rcases options with e | e <;> omega
  · have h1 : 126 ≤ p-q := by omega
    have h2 : 126 ≤ p-r := by omega
    omega
  · have h1 : 126 ≤ p-q := by omega
    have h2 : 126 ≤ p-s := by omega
    omega
  · have h1 : 126 ≤ p-r := by omega
    have h2 : 126 ≤ p-s := by omega
    omega

#print axioms detRawCounts
#print axioms detRisks
#print axioms detComparisons
#print axioms detLastBoxes
#print axioms detPublicLattice

/- Depth-three pair in (49). Bool true denotes a negative sign. The
   first block has group lengths 1,1,2,4. The others have 1,1,2 and 1,1.
   A product of m independent signs of mean 1/2 has signed weights
   2^m ± 1 on denominator 2^(m+1). Each negative constraint uniquely
   determines one group. We sum the other five, with U and V fixed. -/
def prodWeight (m : Nat) (neg : Bool) : Nat :=
  if neg then 2^m - 1 else 2^m + 1

def pairAtom (u v a b c e f : Bool) : Nat :=
  let d := !(a ^^ b ^^ c)
  let g := !(a ^^ b ^^ c ^^ e ^^ f)
  let u' := !(a ^^ b ^^ e ^^ f ^^ u)
  if (a ^^ e) = v then
    prodWeight 1 a * prodWeight 1 b * prodWeight 2 c * prodWeight 4 d *
    prodWeight 1 e * prodWeight 1 f * prodWeight 2 g *
    prodWeight 1 u * prodWeight 1 u'
  else 0

def pairCount (u v : Bool) : Nat :=
  four fun a b => four fun c e =>
    pairAtom u v a b c e false + pairAtom u v a b c e true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem depthThreePair :
    let pp := pairCount false false
    let pn := pairCount false true
    let np := pairCount true false
    let nn := pairCount true true
    let mass := pp + pn + np + nn
    2048 * mass = 255 * 2^23 ∧
    4 * (pp + pn) = 3 * mass ∧
    17 * (pp + np) = 10 * mass ∧
    pp + nn = pn + np := by
  decide +kernel

/- Unnormalized two-sign gate in (50)-(51). The joint pair table is
   proportional to m + a*u + b*v, with no u*v coefficient. Given the
   desired check sign y, the fresh noise must equal y*u*v*s*t.
   The signs s,t denote fixed input products, with any known orientations. -/
def gateMass (m a b n d y s t u v : Int) : Int :=
  (m + a*u + b*v) * (n + d*y*u*v*s*t)

theorem balancedGate (m a b n d y s t : Int) (hs : s*s = 1) :
    let w := gateMass m a b n d y s t
    w 1 1 + w 1 (-1) + w (-1) 1 + w (-1) (-1) = 4*m*n ∧
    s * (w 1 1 + w 1 (-1) - w (-1) 1 - w (-1) (-1)) =
      4*(a*n*s + b*d*y*t) := by
  dsimp [gateMass]
  constructor <;> grind

/-- If a previous interval of length b did not absorb the remainder,
    the last interval is long enough even when the nominal size rises. -/
theorem lastBlockLower (b before after remaining : Nat)
    (h : b = before / 256) (hmin : 2 ≤ b)
    (hlip : after ≤ before + b) (hleft : b ≤ remaining) :
    after ≤ 512 * remaining := by
  omega

/-- The quadratic slack in the peak equation count of (59), cleared
    of denominators. Here E is the number of retained equations. -/
theorem peakEquationCount (E i n u : Int) (hi : 0 ≤ i) (hn : 0 ≤ n)
    (h : 512*E*n ≤ 4*E*u + (2*i-E)*(2*i-E)) :
    128*(i+n)*(E-i) ≤ 32*E*E + E*u := by
  have hsq : 0 ≤ (2*i-E)*(2*i-E) := by
    by_cases ht : 0 ≤ 2*i-E
    · exact Int.mul_nonneg ht ht
    · have ht' : 0 ≤ -(2*i-E) := by omega
      have hp := Int.mul_nonneg ht' ht'
      grind
  have hp := Int.mul_nonneg hi hn
  grind

/- Autonomy requires safety under repetition of an entire supported cycle.
   The premise refers to the edge relation itself, with no hidden time. -/
theorem appendPaths {x y z : α} {n c m b : Nat}
    (left : Path E x n c y) (right : Path E y m b z) :
    Path E x (n+m) (c+b) z := by
  induction left with
  | empty => simpa using right
  | @cons i j k t a u edge _ ih =>
    rw [Nat.succ_add, Nat.add_assoc a]
    exact Path.cons edge (ih right)

theorem repeatCycle {s : α} {m c : Nat} (round : Path E s m c s)
    (r : Nat) : Path E s (r*m) (r*c) s := by
  induction r with
  | zero => simpa using Path.empty (E := E) s
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact appendPaths ih round

theorem supportedCycleCap {s x : α} {m c n a Q : Nat}
    (pre : Path E x n a s) (round : Path E s m c s) (r : Nat)
    (safe : ∀ cost, Path E x (n+r*m) cost s → cost ≤ Q) :
    a+r*c ≤ Q :=
  safe _ (appendPaths pre (repeatCycle round r))

/-- Inserting delays before an expensive suffix also charges the suffix.
    In (29a) the loop is a self-loop at an intermediate owner state. -/
theorem insertedHoldingCost {s x t : α} {n m a b c N Q lo : Nat}
    (left : Path E x n a s) (right : Path E s m b t)
    (loop : E s c s) (short : 2*(n+m) ≤ N) (high : lo ≤ a+b)
    (safe : ∀ cost, Path E x N cost t → cost ≤ Q) :
    N*c ≤ 2*(Q-lo) := by
  have full := appendPaths (extendLoop loop left (N-(n+m))) right
  rw [show n+(N-(n+m))+m = N by omega] at full
  have cap := safe _ full
  have comp := Nat.mul_le_mul_right c
    (show N ≤ 2*(N-(n+m)) by omega)
  rw [Nat.mul_assoc] at comp
  omega

/-- An inserted return cycle still witnesses a high-cost path
    through every label of that cycle. -/
theorem witnessedReturn {s x t y : α} {n m a b i j c d : Nat}
    (left : Path E x n a s) (right : Path E s m b t)
    (depart : Path E s i c y) (back : Path E y j d s) :
    ∃ l r p q, Path E x l p y ∧ Path E y r q t ∧
      l+r = n+m+(i+j) ∧ a+b ≤ p+q := by
  refine ⟨_, _, _, _, appendPaths left depart, appendPaths back right, ?_, ?_⟩ <;> omega

#print axioms insertedHoldingCost
#print axioms witnessedReturn

/- One label, with the real discount for the last replenishment.
   An edge may use fewer than paid * unit calls, including zero. -/
def CreditEdge (top deposit unit : Nat) (s : Fin (top+1))
    (cost : Nat) (y : Fin (top+1)) : Prop :=
  ∃ paid, paid ≤ s.val ∧ cost ≤ paid * unit ∧
    y.val = min top (s.val - paid + deposit)

theorem creditAccounting {top deposit unit : Nat} {s y : Fin (top+1)}
    {n cost : Nat} (run : Path (CreditEdge top deposit unit) s n cost y) :
    cost + y.val*unit ≤ n*(deposit*unit) + s.val*unit := by
  apply costPotential (fun i : Fin (top+1) => i.val*unit) (deposit*unit) _ run
  intro i c j h
  obtain ⟨paid, hp, hc, hj⟩ := h
  have hstep : paid + j.val ≤ deposit + i.val := by omega
  have hm := Nat.mul_le_mul_right unit hstep
  rw [Nat.add_mul, Nat.add_mul] at hm
  exact Nat.le_trans (Nat.add_le_add_right hc _) hm

theorem positiveFinalStock {top deposit unit : Nat} (h : deposit ≤ top)
    {s y : Fin (top+1)} {n cost : Nat}
    (run : Path (CreditEdge top deposit unit) s n cost y) :
    0 < n → deposit ≤ y.val := by
  induction run with
  | empty => omega
  | @cons x u z n c b edge tail ih =>
    intro _
    by_cases hpos : 0 < n
    · exact ih hpos
    · obtain ⟨paid, _, _, hj⟩ := edge
      have hz : n = 0 := by omega
      subst n
      cases tail
      omega

theorem sixteenRootBudget {s y : Fin 8} {cost : Nat}
    (run : Path (CreditEdge 7 3 1) s 16 cost y) : cost ≤ 52 := by
  have h := creditAccounting run
  have ht := positiveFinalStock (by decide) run (by decide)
  omega

/- Backwards test certificates in (71). A traversal carries its true
   bit and the count of replies that disagree with that bit. -/
inductive Test
  | out (answer : Bool)
  | probe (zero one : Test)

def distance (cap : Nat) (truth : Bool) : Test → Nat
  | .out a => if a = truth then cap else 0
  | .probe x y => min (distance cap truth x + err false truth)
                      (distance cap truth y + err true truth)

inductive Traversal (truth : Bool) : Test → Nat → Bool → Prop
  | out (a : Bool) : Traversal truth (.out a) 0 a
  | zero {x y : Test} {f : Nat} {a : Bool} : Traversal truth x f a →
      Traversal truth (.probe x y) (f+err false truth) a
  | one {x y : Test} {f : Nat} {a : Bool} : Traversal truth y f a →
      Traversal truth (.probe x y) (f+err true truth) a

theorem distanceGuarantee {t : Test} {truth a : Bool} {f : Nat} (cap : Nat)
    (path : Traversal truth t f a) :
    f < distance cap truth t → a = truth := by
  induction path with
  | out a =>
    intro h
    by_cases he : a = truth
    · exact he
    · simp [distance, he] at h
  | zero _ ih =>
    simp only [distance]
    intro h
    apply ih
    omega
  | one _ ih =>
    simp only [distance]
    intro h
    apply ih
    omega

theorem failureAtDistance (t : Test) (truth : Bool) (cap : Nat) :
    distance cap truth t < cap →
      ∃ ans, Traversal truth t (distance cap truth t) ans ∧ ans ≠ truth := by
  induction t with
  | out a =>
    simp only [distance]
    split
    · omega
    · exact fun _ => ⟨a, Traversal.out a, by assumption⟩
  | probe x y ix iy =>
    simp only [distance]
    by_cases h : distance cap truth x + err false truth ≤ distance cap truth y + err true truth
    · rw [Nat.min_eq_left h]
      intro ht
      obtain ⟨a, path, wrong⟩ := ix (by omega)
      exact ⟨a, Traversal.zero path, wrong⟩
    · rw [Nat.min_eq_right (by omega)]
      intro ht
      obtain ⟨a, path, wrong⟩ := iy (by omega)
      exact ⟨a, Traversal.one path, wrong⟩

/-- A grid target cannot fall over a short charged path ending close
    to the next lower grid line. Apply separately to both coordinates. -/
theorem meshStability (x y a b mesh cap charge : Nat)
    (start : a*mesh ≤ x) (finish : y < b*mesh+cap)
    (loss : x ≤ y+charge) (short : charge+cap < mesh) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  have hm := Nat.mul_le_mul_right mesh (show b+1 ≤ a by omega)
  rw [Nat.succ_mul] at hm
  omega

/-- Two consecutive indispensable probes have at least mesh−cap
    intermediate cost. The two floor indices are supplied as variables. -/
theorem meshSpacing (x y u v a b c d mesh cap cost : Nat)
    (sx : a*mesh ≤ x) (sy : b*mesh ≤ y)
    (fu : u < c*mesh+cap) (fv : v < d*mesh+cap)
    (hu : x ≤ u+cost) (hv : y ≤ v+cost)
    (essential : ¬ (a ≤ c ∧ b ≤ d)) : mesh ≤ cost+cap := by
  by_cases h : cost+cap < mesh
  · exact False.elim (essential
      ⟨meshStability x u a c mesh cap cost sx fu hu h,
       meshStability y v b d mesh cap cost sy fv hv h⟩)
  omega

/- In (44b) scale potentials, the step rate and the shifted grid to
   integral units. A path omitting every start in a narrow strip cannot
   return to the marked query level. Signed heights allow negative levels. -/
def Outside (v : α → Int) (level rate : Int) (s : α) : Prop :=
  v s < level ∨ level + rate ≤ v s

def AvoidStart (E : α → Nat → α → Prop) (v : α → Int)
    (level rate : Int) (s : α) (c : Nat) (t : α) : Prop :=
  E s c t ∧ Outside v level rate s

theorem stripBarrier (v : α → Int) (level rate : Int)
    (rise : ∀ x c y, E x c y → v y ≤ v x + rate)
    {s t : α} {n b : Nat} (run : Path (AvoidStart E v level rate) s n b t)
    (first : v s < level + rate) (last : Outside v level rate t) :
    v t < level := by
  induction run with
  | empty i => unfold Outside at last; omega
  | @cons x y z n c d edge _ ih =>
    obtain ⟨step, off⟩ := edge
    have h := rise x c y step
    unfold Outside at off
    exact ih (by omega) last

theorem levelReturn (v : α → Int) (level rate unit : Int) (hu : 0 < unit)
    (bound : ∀ x c y, E x c y → v y + (c : Int)*unit ≤ v x + rate)
    {x s t : α} {j c n b : Nat} (hit : E x c s) (used : j ≤ c)
    (grid : v x - (j : Int)*unit < level)
    (tail : Path (AvoidStart E v level rate) s n b t)
    (again : level ≤ v t) : ¬ Outside v level rate t := by
  intro off
  have hj : (j : Int) ≤ c := by omega
  have huj := Int.mul_le_mul_of_nonneg_right hj (Int.le_of_lt hu)
  have he := bound x c s hit
  have first : v s < level + rate := by omega
  have rise : ∀ i l m, E i l m → v m ≤ v i + rate := by
    intro i l m e
    have hc := bound i l m e
    have hn := Int.mul_nonneg (Int.natCast_nonneg l) (Int.le_of_lt hu)
    omega
  have impossible := stripBarrier v level rate rise tail first off
  omega

/-- In (59e) the multiplicity of bases recovers l^2 of the d^2 bits.
    This includes the clipped case l=0. -/
theorem basisLoss (d l m : Int) (hd : 0 ≤ d) (h : d ≤ l + m + 3) :
    d*d - l*l ≤ 2*d*(m+3) := by
  have sq : 0 ≤ (d-l)*(d-l) := by
    by_cases ht : 0 ≤ d-l
    · exact Int.mul_nonneg ht ht
    · have ht' : 0 ≤ -(d-l) := by omega
      have hp := Int.mul_nonneg ht' ht'
      grind
  have hp := Int.mul_le_mul_of_nonneg_left h hd
  grind

/-- Exponent arithmetic for the union at one label scale in (59e).
    t=j-i, m=t+v, L is a bound for log2 d and H is the residual capacity.
    The hypotheses here use integral units. -/
theorem overflowUnion (d l m t v L H W b a : Int)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hm : m = t+v) (hl : d ≤ l+m+3)
    (hL : L ≤ v) (hc : b ≥ H + 7*t + 3 + a)
    (hw : W ≤ d*(H - 10*v - 20)) :
    W + d*d - l*l + d*(-b + 3*m + 5 + L) ≤ -d*(a + m + 3*v + 10) := by
  have hp := basisLoss d l m hd hl
  have h : H - 10*v - 20 + 2*(m+3) + (-b + 3*m + 5 + L)
      ≤ -(a + m + 3*v + 10) := by omega
  have h' := Int.mul_le_mul_of_nonneg_left h hd
  grind

/-- The two induction estimates in (59f) after clearing denominators.
    cap=2^d in scaled units, t is the new tolerance, old is the inherited
    total slack. The extension and the projection error are separated. -/
theorem projectionStep (i cap t old prev extended after current : Nat)
    (hprev : 2*prev ≤ cap + 2*old) (ht : 2*old + 2*t ≤ 2*i*t)
    (hs : 2*i*t ≤ cap)
    (he : extended ≤ 2*prev)
    (ha : current = 0 ∨ current ≤ extended ∧ extended ≤ after + 2*old + 2*t) :
    extended ≤ 2*cap ∧ current ≤ after + 2*i*t := by
  omega

#print axioms basisLoss
#print axioms overflowUnion
#print axioms projectionStep

#print axioms stripBarrier
#print axioms levelReturn

#print axioms appendPaths
#print axioms repeatCycle
#print axioms supportedCycleCap
#print axioms creditAccounting
#print axioms positiveFinalStock
#print axioms sixteenRootBudget
#print axioms distanceGuarantee
#print axioms failureAtDistance
#print axioms meshStability
#print axioms meshSpacing

#print axioms depthThreePair
#print axioms balancedGate
#print axioms lastBlockLower
#print axioms peakEquationCount

#print axioms mapDistinct
#print axioms exactUnitRowsNeedWidth
#print axioms costPotential
#print axioms extendLoop
#print axioms loopCap
#print axioms menuBudget
#print axioms allPartitions
#print axioms oracleFloor
#print axioms repetitionFloor
#print axioms oneStepCounts
#print axioms aggregate
#print axioms massDenom
#print axioms eightRootSeparation
#print axioms twoRootSeparation
#print axioms spareCounts
#print axioms deterministicTwoRoots
#print axioms weightedTransition
#print axioms equalizerCounts
#print axioms equalizerRisk

/- Two fixed laws at one incoming state. A fresh return either splits
   the laws with opposite noiseless bits or has a common input. Orient
   successors by the first law. a and b are unnormalized BSC masses.
   A stopped tree is padded with ignored replies before applying this
   calculation. Fully observed local choices can be fixed in advance. -/

def ideal (a b : Nat) : Nat → Nat → Nat → Nat
  | 0, x, y => min x y
  | h+1, x, y => ideal a b h (a*x) (b*y) + ideal a b h (b*x) (a*y)

inductive PairLoss (a b : Nat) : Nat → Nat → Nat → Nat → Prop
  | left (x y : Nat) : PairLoss a b 0 x y y
  | right (x y : Nat) : PairLoss a b 0 x y x
  | opposite {h x y r t : Nat} :
      PairLoss a b h (a*x) (b*y) r → PairLoss a b h (b*x) (a*y) t →
      PairLoss a b (h+1) x y (r+t)
  | common {h x y r t : Nat} :
      PairLoss a b h (a*x) (a*y) r → PairLoss a b h (b*x) (b*y) t →
      PairLoss a b (h+1) x y (r+t)

theorem idealScale (a b h x y c : Nat) :
    ideal a b h (c*x) (c*y) = c * ideal a b h x y := by
  induction h generalizing x y with
  | zero =>
    simp only [ideal]
    by_cases h : x ≤ y
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left c h)]
    · have hy : y ≤ x := by omega
      rw [Nat.min_eq_right hy, Nat.min_eq_right (Nat.mul_le_mul_left c hy)]
  | succ h ih =>
    simp only [ideal, Nat.mul_add]
    rw [Nat.mul_left_comm a c x, Nat.mul_left_comm b c y,
        Nat.mul_left_comm b c x, Nat.mul_left_comm a c y, ih, ih]

theorem idealSuperadd (a b h x y u v : Nat) :
    ideal a b h x y + ideal a b h u v ≤ ideal a b h (x+u) (y+v) := by
  induction h generalizing x y u v with
  | zero => simp only [ideal]; omega
  | succ h ih =>
    simp only [ideal, Nat.mul_add]
    have h₀ := ih (a*x) (b*y) (a*u) (b*v)
    have h₁ := ih (b*x) (a*y) (b*u) (a*v)
    omega

theorem directAttains (a b h x y : Nat) : PairLoss a b h x y (ideal a b h x y) := by
  induction h generalizing x y with
  | zero =>
    simp only [ideal]
    by_cases h : x ≤ y
    · rw [Nat.min_eq_left h]
      exact .right x y
    · rw [Nat.min_eq_right (by omega : y ≤ x)]
      exact .left x y
  | succ h ih =>
    rw [ideal]
    exact .opposite (ih _ _) (ih _ _)

theorem directDominates {a b h x y r : Nat} (run : PairLoss a b h x y r) :
    ideal a b h x y ≤ r := by
  induction run with
  | left => rw [ideal]; omega
  | right => rw [ideal]; omega
  | opposite _ _ ih jt =>
    rw [ideal]
    exact Nat.add_le_add ih jt
  | @common h x y r t _ _ ih jt =>
    have h₀ := idealSuperadd a b h (a*x) (b*y) (b*x) (a*y)
    rw [Nat.add_comm (b*y), ← Nat.add_mul, ← Nat.add_mul, idealScale,
        Nat.add_mul] at h₀
    rw [idealScale] at ih jt
    rw [ideal]
    exact Nat.le_trans h₀ (Nat.add_le_add ih jt)

/- An exact enumeration of the binary cube. No choice of coordinates
   or of queries is built into the half-disagreement statement. -/
def Bits : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Bits k

def rowSum : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f ()
  | k+1, f =>
    rowSum k (fun x => f (false,x)) + rowSum k (fun x => f (true,x))

def linear : (k : Nat) → Bits k → Bits k → Bool
  | 0, _, _ => false
  | k+1, (a,u), (b,w) => (a && b) ^^ linear k u w

def disagree (k : Nat) (u v w : Bits k) : Nat :=
  err (linear k u w) (linear k v w)

theorem sumConst (k c : Nat) : rowSum k (fun _ => c) = 2^k*c := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    rw [rowSum, ih, Nat.pow_succ]
    grind

theorem sumAdd (k : Nat) (f g : Bits k → Nat) :
    rowSum k (fun w => f w + g w) = rowSum k f + rowSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rowSum]
    rw [ih, ih]
    omega

theorem sumScale (k : Nat) (c : Nat) (f : Bits k → Nat) :
    rowSum k (fun w => c*f w) = c*rowSum k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rowSum]
    rw [ih, ih, Nat.mul_add]

theorem sumOrder (k : Nat) (f g : Bits k → Nat) (le : ∀ w, f w ≤ g w) :
    rowSum k f ≤ rowSum k g := by
  induction k with
  | zero => exact le ()
  | succ k ih =>
    simp only [rowSum]
    exact Nat.add_le_add (ih _ _ (fun w => le (false,w))) (ih _ _ (fun w => le (true,w)))

theorem halfDirections (k : Nat) (u v : Bits k) (ne : u ≠ v) :
    2 * rowSum k (disagree k u v) = 2^k := by
  induction k with
  | zero =>
    change Unit at u v
    cases u
    cases v
    contradiction
  | succ k ih =>
    change Bool × Bits k at u v
    obtain ⟨a,x⟩ := u
    obtain ⟨b,y⟩ := v
    rw [rowSum, ← sumAdd]
    by_cases h : a = b
    · subst b
      have hxy : x ≠ y := fun he => ne (by rw [he])
      have eq : (fun w => disagree (k+1) (a,x) (a,y) (false,w) +
          disagree (k+1) (a,x) (a,y) (true,w)) = fun w => 2*disagree k x y w := by
        funext w
        simp only [disagree, linear]
        cases a <;> cases linear k x w <;> cases linear k y w <;> decide
      rw [eq, sumScale, ih x y hxy, Nat.pow_succ, Nat.mul_comm]
    · have eq : (fun w => disagree (k+1) (a,x) (b,y) (false,w) +
          disagree (k+1) (a,x) (b,y) (true,w)) = fun _ => 1 := by
        funext w
        simp only [disagree, linear]
        cases a <;> cases b <;> try contradiction
        all_goals cases linear k x w <;> cases linear k y w <;> decide
      rw [eq, sumConst, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]

theorem mixedPairBound {a b h : Nat} (choices : List α) (mass pair : α → Nat)
    (trees : ∀ s, PairLoss a b h 1 1 (pair s)) :
    (choices.map mass).sum * ideal a b h 1 1 ≤
    (choices.map (fun s => mass s * pair s)).sum := by
  induction choices with
  | nil => simp
  | cons s choices ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (directDominates (trees s))) ih

/-- Scaled first term of (8) at a state decoded to v instead of u.
    The premise allows a weighted sum over local choices on each row.
    The minimum-error decoder implies the comparison of row sums. -/
theorem extractionFloor (k threshold : Nat) (u v : Bits k) (ne : u ≠ v)
    (L R : Bits k → Nat)
    (floor : ∀ w, linear k u w ≠ linear k v w → threshold ≤ L w + R w)
    (better : rowSum k R ≤ rowSum k L) :
    2^k * threshold ≤ 4 * rowSum k L := by
  have bound : ∀ w, threshold * disagree k u v w ≤ L w + R w := by
    intro w
    unfold disagree err
    split
    · simp
    · rename_i d
      rw [Nat.mul_one]
      exact floor w d
  have cut := sumOrder k _ _ bound
  rw [sumScale, sumAdd] at cut
  rw [← halfDirections k u v ne, Nat.mul_assoc, Nat.mul_comm (rowSum k _)]
  omega

theorem wrongDecodeCost (k a b h : Nat) (u v : Bits k) (ne : u ≠ v)
    (L R : Bits k → Nat)
    (tree : ∀ w, linear k u w ≠ linear k v w → PairLoss a b h 1 1 (L w + R w))
    (better : rowSum k R ≤ rowSum k L) :
    2^k * ideal a b h 1 1 ≤ 4 * rowSum k L :=
  extractionFloor k _ u v ne L R (fun w d => directDominates (tree w d)) better

theorem averageExtraction (states : List α) (pay mass flag : α → Nat)
    (threshold : Nat) (localCost : ∀ s, threshold * flag s ≤ 4 * pay s) :
    threshold * (states.map (fun s => mass s * flag s)).sum ≤
      4 * (states.map (fun s => mass s * pay s)).sum := by
  induction states with
  | nil => simp
  | cons s states ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [Nat.mul_left_comm threshold (mass s), Nat.mul_left_comm 4 (mass s)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (localCost s)) ih

#print axioms idealScale
#print axioms idealSuperadd
#print axioms directAttains
#print axioms directDominates
#print axioms sumConst
#print axioms sumAdd
#print axioms sumScale
#print axioms sumOrder
#print axioms halfDirections
#print axioms wrongDecodeCost
#print axioms averageExtraction

/- Relational form of the support part of (83). The blocks can have
   different policies at different indices. No exit is supplied for an
   impossible transition. -/
def Joined (A B : α → Nat → α → Prop) (s : α) (c : Nat) (t : α) : Prop :=
  ∃ u a b, A s a u ∧ B u b t ∧ c = a+b

def AtPeak (A : α → Nat → α → Prop) (s : α) (a : Nat) (t : α) : Prop :=
  A s a t ∧ ∀ b, A s b t → b ≤ a

def PeakExists (A : α → Nat → α → Prop) : Prop :=
  ∀ s b t, A s b t → ∃ a, AtPeak A s a t

theorem peakBudget (A B : α → Nat → α → Prop)
    (ha : PeakExists A) (hb : PeakExists B) (s t : α) (Q : Nat) :
    (∀ c, Joined A B s c t → c ≤ Q) ↔
      (∀ u a b, AtPeak A s a u → AtPeak B u b t → a+b ≤ Q) := by
  constructor
  · intro safe u a b pa pb
    exact safe (a+b) ⟨u, a, b, pa.1, pb.1, rfl⟩
  · intro cap c run
    obtain ⟨u, a, b, h₀, h₁, rfl⟩ := run
    obtain ⟨x, hx⟩ := ha _ _ _ h₀
    obtain ⟨y, hy⟩ := hb _ _ _ h₁
    exact Nat.le_trans (Nat.add_le_add (hx.2 a h₀) (hy.2 b h₁)) (cap u x y hx hy)

def NoCostlier (A B : α → Nat → α → Prop) : Prop :=
  ∀ s a t, A s a t → ∃ b, B s b t ∧ a ≤ b

theorem replaceJoined {A A' B B' : α → Nat → α → Prop}
    (ha : NoCostlier A' A) (hb : NoCostlier B' B) :
    NoCostlier (Joined A' B') (Joined A B) := by
  intro s c t run
  obtain ⟨u, a, b, h₀, h₁, rfl⟩ := run
  obtain ⟨x, ax, le⟩ := ha _ _ _ h₀
  obtain ⟨y, by', lt⟩ := hb _ _ _ h₁
  exact ⟨x+y, ⟨u, x, y, ax, by', rfl⟩, Nat.add_le_add le lt⟩

theorem capOverflow (Q a b : Nat) :
    min (Q+1) (min (Q+1) a + min (Q+1) b) = min (Q+1) (a+b) := by
  omega

#print axioms peakBudget
#print axioms replaceJoined
#print axioms capOverflow
#print axioms extractionFloor
#print axioms mixedPairBound

/- Public limit game (12i). The leading suffix bit is the separator.
   The program may select each virtual query after the earlier replies. -/
def zeros : (k : Nat) → Bits k
  | 0 => ()
  | k+1 => (false, zeros k)

theorem linearZero (k : Nat) (v : Bits k) : linear k v (zeros k) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Bool × Bits k at v
    obtain ⟨a, u⟩ := v
    simp [zeros, linear, ih]

def liftSuffix (m : Nat) (w : Bool × Bits m) (shift e : Bool) : Bits (m+1) :=
  ((shift && w.1) ^^ e, if shift then w.2 else zeros m)

def removed (m : Nat) (y c r : Bits (m+1)) : Bool :=
  linear (m+1) y r ^^ linear (m+1) c r

theorem ownCopy (m : Nat) (c r : Bits (m+1)) (x : Bool) :
    (x ^^ removed m c c r) = x := by
  unfold removed
  cases x <;> cases linear (m+1) c r <;> decide

theorem separator (m : Nat) (u v : Bits m) (a : Bool)
    (w : Bool × Bits m) (d e : Bool) :
    removed m (!a, u) (a, v) (liftSuffix m w d e) =
      ((d && removed m (!a, u) (a, v) w) ^^ e) := by
  obtain ⟨b, y⟩ := w
  cases d <;> simp only [liftSuffix, removed, linear, ite_true, Bool.false_eq_true,
    ite_false, linearZero] <;>
    cases a <;> cases b <;> cases e <;> cases linear m u y <;> cases linear m v y <;>
    decide

theorem outsideCopy (j m : Nat) (x row target : Bits j) (u v : Bits m)
    (a : Bool) (w : Bool × Bits m) (d c : Bool) :
    (linear j x row ^^ removed m (!a, u) (a, v)
      (liftSuffix m w d (c ^^ linear j x row ^^ (d && linear j x target)))) =
    ((d && (linear j x target ^^ removed m (!a, u) (a, v) w)) ^^ c) := by
  rw [separator]
  cases d <;> cases c <;> cases linear j x row <;> cases linear j x target <;>
    cases removed m (!a, u) (a, v) w <;> decide

theorem fairOutsideCopy (m : Nat) (u v : Bits m) (a x : Bool) :
    2 * rowSum (m+1) (fun w => err (removed m (!a,u) (a,v) w) x) = 2^(m+1) := by
  rw [rowSum, ← sumAdd]
  have eq : (fun w => err (removed m (!a,u) (a,v) (false,w)) x +
             err (removed m (!a,u) (a,v) (true,w)) x) = fun _ => 1 := by
    funext w
    simp only [removed, linear]
    cases a <;> cases x <;> cases linear m u w <;> cases linear m v w <;> decide
  rw [eq, sumConst, Nat.mul_one, Nat.pow_succ, Nat.mul_comm]

/- The sole transition that can use the exceptional budget in (89)
   crosses from the start to the absorbing label. -/
def SwitchEdge (n N : Nat) (s : Bool) (c : Nat) (t : Bool) : Prop :=
  match s, t with
  | false, false => c ≤ n
  | false, true => c ≤ N
  | true, true => c = 0
  | true, false => False

theorem absorbingBudget (n N : Nat) (hn : 0 < n) {c : Nat} {t : Bool}
    (run : Path (SwitchEdge n N) false N c t) : c ≤ 2*n*N := by
  let stock : Bool → Nat := fun x => if x then 0 else N
  have localPay : ∀ s b y, SwitchEdge n N s b y → b + stock y ≤ n + stock s := by
    intro s b y edge
    cases s <;> cases y <;> simp [SwitchEdge, stock] at * <;> omega
  have paid := costPotential stock n localPay run
  have bound := Nat.mul_le_mul_left N hn
  simp only [stock, Bool.false_eq_true, ite_false] at paid
  rw [Nat.mul_assoc, Nat.mul_comm n N]
  omega

#print axioms linearZero
#print axioms ownCopy
#print axioms separator
#print axioms outsideCopy
#print axioms fairOutsideCopy
#print axioms absorbingBudget

/- The normal-window cutoff (12i1). Each entry of the list describes
   the minimum scaled pair loss on a disagreeing direction at a later
   root. All entries and root losses use one common denominator. -/
theorem remainingPair (k : Nat) (u v : Bits k) (ne : u ≠ v)
    (idx : List α) (cut : α → Nat) (L R : α → Bits k → Nat)
    (floor : ∀ j w, linear k u w ≠ linear k v w → cut j ≤ L j w + R j w) :
    2^k * (idx.map cut).sum ≤
      2 * ((idx.map (fun j => rowSum k (L j))).sum +
           (idx.map (fun j => rowSum k (R j))).sum) := by
  induction idx with
  | nil => simp
  | cons j tail ih =>
    have localCut : ∀ w, cut j * disagree k u v w ≤ L j w + R j w := by
      intro w
      unfold disagree err
      split
      · simp
      · rename_i h
        rw [Nat.mul_one]
        exact floor j w h
    have step := sumOrder k _ _ localCut
    rw [sumScale, sumAdd] at step
    have bound : 2^k * cut j ≤ 2 * (rowSum k (L j) + rowSum k (R j)) := by
      rw [← halfDirections k u v ne, Nat.mul_assoc, Nat.mul_comm (rowSum k _)]
      omega
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem allLabelsOwned {m A C : Nat}
    (cost : Fin m → Fin m → Nat) (place : Fin m → Fin m)
    (feasible : ∀ u, cost u (place u) ≤ A)
    (apart : ∀ u v s, u ≠ v → C ≤ 2 * (cost u s + cost v s))
    (strict : 4*A < C) (s : Fin m) :
    ∃ u, place u = s ∧ cost u s ≤ A ∧ ∀ v, cost v s ≤ A → v = u := by
  have inj : ∀ u v, place u = place v → u = v := by
    intro u v he
    by_cases eq : u = v
    · exact eq
    · have h := apart u v (place u) eq
      have hu := feasible u
      have hv := feasible v
      rw [← he] at hv
      omega
  by_cases present : s ∈ (List.finRange m).map place
  · obtain ⟨u, _, hs⟩ := List.mem_map.mp present
    have hu := feasible u
    rw [hs] at hu
    refine ⟨u, hs, hu, ?_⟩
    intro v hv
    by_cases h : v = u
    · exact h
    · have bound := apart v u s h
      omega
  · have h := mapDistinct place inj _ (List.nodup_finRange _)
    have full := List.nodup_cons.mpr ⟨present, h⟩
    have bound := full.length_le_of_subset
      (l₂ := List.finRange m) (fun {v} _ => List.mem_finRange v)
    simp only [List.length_cons, List.length_map, List.length_finRange] at bound
    omega

#print axioms remainingPair
#print axioms allLabelsOwned

/- Walsh equalizer in (27d).  We use signed integers throughout, so
   common denominators in the code weights multiply in the convolution. -/
def xorRow : (k : Nat) → Bits k → Bits k → Bits k
  | 0, _, _ => ()
  | k+1, (a,u), (b,v) => (a ^^ b, xorRow k u v)

def signedSum : (k : Nat) → (Bits k → Int) → Int
  | 0, f => f ()
  | k+1, f => signedSum k (fun w => f (false,w)) +
               signedSum k (fun w => f (true,w))

def walsh (k : Nat) (f : Bits k → Int) (t : Bits k) : Int :=
  signedSum k (fun w => if linear k t w then -f w else f w)

def xorConvolution (k : Nat) (a c : Bits k → Int) (w : Bits k) : Int :=
  signedSum k (fun y => a y * c (xorRow k w y))

theorem signedSumAdd (k : Nat) (a b : Bits k → Int) :
    signedSum k (fun w => a w + b w) = signedSum k a + signedSum k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signedSum]
    rw [ih, ih]
    omega

theorem signedSumNeg (k : Nat) (a : Bits k → Int) :
    signedSum k (fun w => -a w) = -signedSum k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [signedSum, ih]; omega

theorem walshAdd (k : Nat) (a b : Bits k → Int) (t : Bits k) :
    walsh k (fun w => a w + b w) t = walsh k a t + walsh k b t := by
  unfold walsh
  rw [← signedSumAdd]
  congr 1
  funext w
  cases linear k t w <;> simp <;> omega

theorem walshButterfly (k : Nat) (a : Bits (k+1) → Int) (b : Bool) (t : Bits k) :
    walsh (k+1) a (b,t) =
      walsh k (fun w => a (false,w)) t +
      (if b then -walsh k (fun w => a (true,w)) t
       else walsh k (fun w => a (true,w)) t) := by
  unfold walsh
  rw [signedSum]
  cases b
  · simp [linear]
  · simp only [linear, Bool.and_false, Bool.false_xor, Bool.and_true, ite_true]
    rw [← signedSumNeg]
    congr 1
    congr 1
    funext w
    cases linear k t w <;> simp

theorem convolutionSplit (k : Nat) (a c : Bits (k+1) → Int) (b : Bool) :
    (fun w : Bits k => xorConvolution (k+1) a c (b,w)) =
    (fun w => xorConvolution k (fun y => a (false,y)) (fun y => c (b,y)) w +
              xorConvolution k (fun y => a (true,y)) (fun y => c (!b,y)) w) := by
  funext w
  simp [xorConvolution, signedSum, xorRow]

theorem walshConvolution (k : Nat) (a c : Bits k → Int) (t : Bits k) :
    walsh k (xorConvolution k a c) t = walsh k a t * walsh k c t := by
  induction k with
  | zero => simp [walsh, signedSum, xorConvolution, xorRow, linear]
  | succ k ih =>
    change Bool × Bits k at t
    obtain ⟨b,t⟩ := t
    rw [walshButterfly, walshButterfly k a, walshButterfly k c]
    simp only [convolutionSplit, walshAdd, ih, Bool.not_false, Bool.not_true]
    cases b <;> simp <;> grind

def puncture : (k : Nat) → (Bits k → Int) → Bits k → Int
  | 0, _, _ => 0
  | k+1, f, (false,w) => puncture k (fun v => f (false,v)) w
  | _+1, f, (true,w) => f (true,w)

theorem walshPuncture (k : Nat) (a : Bits k → Int) (t : Bits k) :
    walsh k (puncture k a) t = walsh k a t - a (zeros k) := by
  induction k with
  | zero => simp [walsh, signedSum, puncture, linear, zeros]
  | succ k ih =>
    change Bool × Bits k at t
    obtain ⟨b,t⟩ := t
    rw [walshButterfly, walshButterfly k a]
    simp only [zeros, puncture, ih]
    omega

theorem fixedLawEqualizer (k : Nat) (a c : Bits k → Int) (t : Bits k) (Z : Int)
    (diag : xorConvolution k a c (zeros k) = Z) :
    walsh k a t * walsh k c t -
      walsh k (puncture k (xorConvolution k a c)) t = Z := by
  rw [walshPuncture, diag, walshConvolution]
  omega

#print axioms signedSumAdd
#print axioms signedSumNeg
#print axioms walshAdd
#print axioms walshButterfly
#print axioms convolutionSplit
#print axioms walshConvolution
#print axioms walshPuncture
#print axioms fixedLawEqualizer

/- The noisy-row cut (12y-z).  A word of length n+1 is counted by
   folding XOR convolution, retaining its specified total.  The moment
   equality needs no positivity or parity restriction on n. -/
theorem spectrumTotal (k : Nat) (f : Bits k → Int) :
    signedSum k (walsh k f) = 2^k * f (zeros k) := by
  induction k with
  | zero => simp [walsh, signedSum, linear, zeros]
  | succ k ih =>
    rw [signedSum]
    simp only [walshButterfly, Bool.false_eq_true, ↓reduceIte, signedSumAdd,
               signedSumNeg, ih, zeros, Int.pow_succ]
    grind

def xorWord (k : Nat) (f : Bits k → Int) : Nat → Bits k → Int
  | 0 => f
  | n+1 => xorConvolution k (xorWord k f n) f

theorem walshWord (k : Nat) (f : Bits k → Int) (n : Nat) (y : Bits k) :
    walsh k (xorWord k f n) y = (walsh k f y)^(n+1) := by
  induction n with
  | zero => simp [xorWord, Int.pow_succ]
  | succ n ih => rw [xorWord, walshConvolution, ih, Int.pow_succ _ (n+1)]

theorem zeroSumMoments (k : Nat) (f : Bits k → Int) (n : Nat) :
    signedSum k (fun y => (walsh k f y)^(n+1)) = 2^k * xorWord k f n (zeros k) := by
  have h : walsh k (xorWord k f n) = (fun y => (walsh k f y)^(n+1)) :=
    funext (walshWord k f n)
  rw [← h, spectrumTotal]

theorem xorZeroLeft (k : Nat) (v : Bits k) : xorRow k (zeros k) v = v := by
  induction k with
  | zero => cases v; rfl
  | succ k ih =>
    change Bool × Bits k at v
    obtain ⟨b,v⟩ := v
    simp [xorRow, zeros, ih]
    rfl

theorem squareMoment (k : Nat) (f : Bits k → Int) :
    signedSum k (fun y => (walsh k f y)^2) =
      2^k * signedSum k (fun y => f y * f y) := by
  have h := zeroSumMoments k f 1
  simp only [xorWord, xorConvolution, xorZeroLeft] at h
  exact h

theorem signedMonotone (k : Nat) (f g : Bits k → Int) (h : ∀ y, f y ≤ g y) :
    signedSum k f ≤ signedSum k g := by
  induction k with
  | zero => exact h ()
  | succ k ih =>
    rw [signedSum, signedSum]
    exact Int.add_le_add (ih _ _ (fun w => h (false,w))) (ih _ _ (fun w => h (true,w)))

theorem signedScale (k : Nat) (d : Int) (f : Bits k → Int) :
    signedSum k (fun y => d * f y) = d * signedSum k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [signedSum, signedSum, ih, ih, Int.mul_add]

theorem heavyAddresses (k : Nat) (f : Bits k → Int) (marked : Bits k → Bool)
    (q : Int) (h : ∀ y, marked y = true → q ≤ (walsh k f y)^2) :
    q * signedSum k (fun y => if marked y then 1 else 0) ≤
      2^k * signedSum k (fun y => f y * f y) := by
  rw [← squareMoment, ← signedScale]
  apply signedMonotone
  intro y
  by_cases a : marked y = true
  · simpa [a] using h y a
  · simp [a]
    exact Int.sq_nonneg _

#print axioms spectrumTotal
#print axioms walshWord
#print axioms zeroSumMoments
#print axioms xorZeroLeft
#print axioms squareMoment
#print axioms signedMonotone
#print axioms signedScale
#print axioms heavyAddresses

/- Bisection obstruction (19d).  The coordinates of an imbalance are
   membership classes, with zero off the toggled set.  Testing every
   translate tests every Walsh coefficient. -/
theorem vanishingSpectrum (k : Nat) (a : Bits k → Int)
    (h : ∀ t, walsh k a t = 0) (w : Bits k) : a w = 0 := by
  induction k with
  | zero => cases w; simpa [walsh, signedSum, linear] using h ()
  | succ k ih =>
    have both (t : Bits k) :
        walsh k (fun u => a (false,u)) t = 0 ∧
        walsh k (fun u => a (true,u)) t = 0 := by
      have p := h (false,t)
      have n := h (true,t)
      simp only [walshButterfly, Bool.false_eq_true, ↓reduceIte] at p n
      omega
    change Bool × Bits k at w
    obtain ⟨b,w⟩ := w
    cases b
    · exact ih _ (fun t => (both t).1) w
    · exact ih _ (fun t => (both t).2) w

theorem translatedHalf (k : Nat) (size picked : Bits k → Nat)
    (h : ∀ t, walsh k (fun w => (size w : Int) - 2 * picked w) t = 0)
    (flip : Bits k → Bool) (w : Bits k) :
    size w = 2 * (if flip w then size w - picked w else picked w) := by
  have e := vanishingSpectrum k _ h w
  split <;> omega

theorem singleFlipDepth (l d count : Nat) (hc : 0 < count)
    (h : 2^d * count = 2^l) : d ≤ l := by
  have h₁ := Nat.mul_le_mul_left (2^d) hc
  rw [Nat.mul_one, h] at h₁
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁

/- Track the contributions after r links.  The first group is
   distinguished.  Earlier counts are halved at each link and a new
   nonempty group appears.  No contiguity of ancestor indices is used. -/
inductive GroupChain (l : Nat) : Nat → Nat → List Nat → Prop
  | first {a} (h : 2 * a = 2^l) : GroupChain l 1 a []
  | add {r a b tail}
      (old : GroupChain l r (2*a) (tail.map (fun v => 2*v)))
      (fresh : 0 < b) : GroupChain l (r+1) a (b :: tail)

theorem chainInvariant {l r a : Nat} {tail : List Nat} (h : GroupChain l r a tail) :
    2^r * a = 2^l ∧ tail.length+1 = r ∧ ∀ v ∈ tail, 0 < v := by
  induction h with
  | first h => simp [h]
  | @add r a b tail _ fresh ih =>
    obtain ⟨e,h₁,h₂⟩ := ih
    rw [Nat.pow_succ, Nat.mul_assoc, e]
    simp only [List.length_map] at h₁
    refine ⟨rfl, by simp [h₁], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with hb | ht
    · exact hb ▸ fresh
    · have q := h₂ (2*v) (List.mem_map.mpr ⟨v, ht, rfl⟩)
      omega

theorem groupLower (tail : List Nat) (h : ∀ v ∈ tail, 0 < v) :
    tail.length ≤ tail.sum := by
  induction tail with
  | nil => simp
  | cons v rest ih =>
    have hv := h v (by simp)
    have hr := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [List.length_cons, List.sum_cons]
    omega

theorem translateSupport {l d r a total : Nat} {tail : List Nat}
    (depth : d ≤ l) (links : r ≤ d) (trace : GroupChain l r a tail)
    (disjoint : a + tail.sum ≤ total) :
    2^(l-r) + r ≤ total+1 ∧ l ≤ total := by
  obtain ⟨e, h₁, h₂⟩ := chainInvariant trace
  have ha : a = 2^(l-r) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := r))
    rw [e, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans links depth)]
  have ht := groupLower tail h₂
  have hp := Nat.lt_two_pow_self (n := l-r)
  omega

#print axioms vanishingSpectrum
#print axioms translatedHalf
#print axioms singleFlipDepth
#print axioms chainInvariant
#print axioms groupLower
#print axioms translateSupport

/- A current binary question may split *both* target classes in arbitrary
   proportions. All quantities below are masses with common denominators
   cleared. For fixed local coins, x₀,x₁ partition the laws giving target
   zero, and y₀,y₁ those giving target one. -/

inductive SplitLoss (a b : Nat) : Nat → Nat → Nat → Nat → Prop
  | left (x y : Nat) : SplitLoss a b 0 x y y
  | right (x y : Nat) : SplitLoss a b 0 x y x
  | branch {h x₀ x₁ y₀ y₁ r t : Nat} :
      SplitLoss a b h (a*x₀+b*x₁) (a*y₀+b*y₁) r →
      SplitLoss a b h (b*x₀+a*x₁) (b*y₀+a*y₁) t →
      SplitLoss a b (h+1) (x₀+x₁) (y₀+y₁) (r+t)

def splitCost (a b h x₀ x₁ y₀ y₁ : Nat) : Nat :=
  ideal a b h (a*x₀+b*x₁) (a*y₀+b*y₁) +
  ideal a b h (b*x₀+a*x₁) (b*y₀+a*y₁)

theorem costScale (a b h x y u v c : Nat) :
    splitCost a b h (c*x) (c*y) (c*u) (c*v) = c*splitCost a b h x y u v := by
  unfold splitCost
  rw [Nat.mul_left_comm a c x, Nat.mul_left_comm b c y, Nat.mul_left_comm a c u,
      Nat.mul_left_comm b c v, Nat.mul_left_comm b c x, Nat.mul_left_comm a c y,
      Nat.mul_left_comm b c u, Nat.mul_left_comm a c v]
  simp only [← Nat.mul_add, idealScale]

theorem costSuperadd (a b h x y u v i j l n : Nat) :
    splitCost a b h x y u v + splitCost a b h i j l n ≤
      splitCost a b h (x+i) (y+j) (u+l) (v+n) := by
  have reorder (a b x y i j : Nat) :
      a*(x+i)+b*(y+j) = a*x+b*y+(a*i+b*j) := by grind
  unfold splitCost
  rw [reorder a b x, reorder a b u, reorder b a x, reorder b a u]
  have c₀ := idealSuperadd a b h (a*x+b*y) (a*u+b*v) (a*i+b*j) (a*l+b*n)
  have c₁ := idealSuperadd a b h (b*x+a*y) (b*u+a*v) (b*i+a*j) (b*l+a*n)
  omega

theorem costOneClass (a b h x u v : Nat) :
    ideal a b (h+1) x (u+v) ≤ splitCost a b h x 0 u v ∧
    ideal a b (h+1) x (u+v) ≤ splitCost a b h 0 x u v := by
  let y := u+v
  have common : ideal a b (h+1) x y ≤ ideal a b h (a*x) (a*y) + ideal a b h (b*x) (b*y) :=
    directDominates (.common (directAttains ..) (directAttains ..))
  have sep : ideal a b (h+1) x y = ideal a b h (a*x) (b*y) + ideal a b h (b*x) (a*y) := rfl
  have chord (s t : Nat)
      (e₀ : ideal a b (h+1) x y ≤ splitCost a b h s t y 0)
      (e₁ : ideal a b (h+1) x y ≤ splitCost a b h s t 0 y) :
      ideal a b (h+1) x y ≤ splitCost a b h s t u v := by
    by_cases positive : 0 < y
    · apply Nat.le_of_mul_le_mul_left _ positive
      have low := Nat.add_le_add (Nat.mul_le_mul_left u e₀) (Nat.mul_le_mul_left v e₁)
      rw [← Nat.add_mul, ← costScale, ← costScale] at low
      have high := costSuperadd a b h (u*s) (u*t) (u*y) (u*0) (v*s) (v*t) (v*0) (v*y)
      rw [← Nat.add_mul, ← Nat.add_mul, show u*y+v*0=y*u by grind,
          show u*0+v*y=y*v by grind, costScale a b h s t u v y] at high
      exact Nat.le_trans low high
    · have hu : u = 0 := by unfold y at positive; omega
      have hv : v = 0 := by unfold y at positive; omega
      simpa [y, hu, hv] using e₀
  constructor
  · apply chord
    · simpa [splitCost] using common
    · simpa [splitCost] using Nat.le_of_eq sep
  · apply chord
    · simpa [splitCost, Nat.add_comm] using Nat.le_of_eq sep
    · simpa [splitCost, Nat.add_comm] using common

theorem costMixed (a b h s t u v : Nat) :
    ideal a b (h+1) (s+t) (u+v) ≤ splitCost a b h s t u v := by
  let x := s+t
  obtain ⟨h₀,h₁⟩ := costOneClass a b h x u v
  by_cases positive : 0 < x
  · apply Nat.le_of_mul_le_mul_left _ positive
    have low := Nat.add_le_add (Nat.mul_le_mul_left s h₀) (Nat.mul_le_mul_left t h₁)
    rw [← Nat.add_mul, ← costScale, ← costScale] at low
    have high := costSuperadd a b h (s*x) (s*0) (s*u) (s*v) (t*0) (t*x) (t*u) (t*v)
    rw [← Nat.add_mul, ← Nat.add_mul, show s*x+t*0=x*s by grind,
        show s*0+t*x=x*t by grind, costScale a b h s t u v x] at high
    exact Nat.le_trans low high
  · have hs : s = 0 := by unfold x at positive; omega
    have ht : t = 0 := by unfold x at positive; omega
    simpa [x, hs, ht] using h₀

theorem splitDominates {a b h x y r : Nat} (run : SplitLoss a b h x y r) :
    ideal a b h x y ≤ r := by
  induction run with
  | left => rw [ideal]; omega
  | right => rw [ideal]; omega
  | @branch h s t u v r m _ _ ih jt =>
    exact Nat.le_trans (costMixed a b h s t u v) (Nat.add_le_add ih jt)

theorem idealFloor (a b h x y : Nat) :
    min x y * ideal a b h 1 1 ≤ ideal a b h x y := by
  let c := min x y
  have hs := idealSuperadd a b h (c*1) (c*1) (x-c) (y-c)
  rw [show c*1+(x-c)=x by unfold c; omega,
      show c*1+(y-c)=y by unfold c; omega, idealScale] at hs
  unfold c at hs
  omega

#print axioms costScale
#print axioms costSuperadd
#print axioms costOneClass
#print axioms costMixed
#print axioms splitDominates
#print axioms idealFloor

/- Unnormalized Walsh bounds. A row of the array is indexed by a
   message (or by an entire transcript) and a column by a fixed law. -/

theorem signedConst (k : Nat) (d : Int) :
    signedSum k (fun _ => d) = 2^k*d := by
  induction k with
  | zero => simp [signedSum]
  | succ k ih =>
    rw [signedSum, ih, Int.pow_succ]
    grind

theorem signedSwap (n k : Nat) (f : Bits n → Bits k → Int) :
    signedSum n (fun s => signedSum k (f s)) =
      signedSum k (fun w => signedSum n (fun s => f s w)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signedSum]
    rw [ih, ih, signedSumAdd]

theorem signedCauchy (k : Nat) (f : Bits k → Int) :
    (signedSum k f)^2 ≤ 2^k * signedSum k (fun w => (f w)^2) := by
  induction k with
  | zero => simp [signedSum]
  | succ k ih =>
    have combine (a b c d m : Int) (u : a^2 ≤ m*c) (v : b^2 ≤ m*d) :
        (a+b)^2 ≤ m*2*(c+d) := by
      have hz := Int.sq_nonneg (a-b)
      have hz' : (a+b)^2+(a-b)^2 = 2*(a^2+b^2) := by grind
      rw [show m*2*(c+d) = 2*(m*c+m*d) by grind]
      omega
    rw [signedSum, signedSum, Int.pow_succ 2 k]
    exact combine _ _ _ _ _ (ih (fun w => f (false,w))) (ih (fun w => f (true,w)))

def magnitude (x : Int) : Int := if x < 0 then -x else x

theorem magnitudeSquare (x : Int) : (magnitude x)^2 = x^2 := by
  unfold magnitude
  split <;> grind

def cubeBias (k : Nat) (a : Bits k → Int) : Int :=
  signedSum k (fun w => magnitude (walsh k a w))

theorem walshAbsSquare (k : Nat) (a : Bits k → Int) :
    (cubeBias k a)^2 ≤ (2^k * 2^k) * signedSum k (fun t => a t * a t) := by
  have q := signedCauchy k (fun w => magnitude (walsh k a w))
  simp only [magnitudeSquare, squareMoment, ← Int.mul_assoc] at q
  exact q

def arrayBias (n k : Nat) (A : Bits n → Bits k → Int) : Int :=
  signedSum n (fun s => cubeBias k (A s))

theorem arrayBiasSquare {n k : Nat} (A : Bits n → Bits k → Int) (energy : Int)
    (cap : ∀ t, signedSum n (fun s => A s t * A s t) ≤ energy) :
    (arrayBias n k A)^2 ≤ 2^n * (2^k * 2^k * (2^k * energy)) := by
  have h := signedMonotone n _ _ (fun s => walshAbsSquare k (A s))
  rw [signedScale, signedSwap] at h
  have q := signedMonotone k _ (fun _ => energy) cap
  rw [signedConst] at q
  have p : (0 : Int) ≤ 2^k := Int.pow_nonneg (by decide)
  have r : (0 : Int) ≤ 2^n := Int.pow_nonneg (by decide)
  exact Int.le_trans (signedCauchy n (fun s => cubeBias k (A s)))
    (Int.mul_le_mul_of_nonneg_left (Int.le_trans h
      (Int.mul_le_mul_of_nonneg_left q (Int.mul_nonneg p p))) r)

#print axioms signedConst
#print axioms signedSwap
#print axioms signedCauchy
#print axioms magnitudeSquare
#print axioms walshAbsSquare
#print axioms arrayBiasSquare

/- Every path of a fixed depth adaptive address program corresponds
   to exactly one realized noise word under each fixed law. -/
inductive AddressTree (k : Nat) : Nat → Type
  | stop : AddressTree k 0
  | ask {n : Nat} (row : Bits k) (lo hi : AddressTree k n) : AddressTree k (n+1)

def impliedNoise (k : Nat) :
    {n : Nat} → AddressTree k n → Bits k → Bits n → Bits n
  | 0, _, _, _ => ()
  | _+1, .ask row lo hi, theta, (y,w) =>
      (y ^^ linear k theta row, impliedNoise k (if y then hi else lo) theta w)

theorem noisePermutes {k n : Nat} (tree : AddressTree k n) (theta : Bits k)
    (f : Bits n → Int) :
    signedSum n (fun word => f (impliedNoise k tree theta word)) = signedSum n f := by
  induction tree with
  | stop => rfl
  | @ask n row lo hi i j =>
    rw [signedSum, signedSum]
    have addEq {a b c d : Int} (ac : a=c) (bd : b=d) : a+b=c+d := by rw [ac, bd]
    refine Eq.trans (addEq
      (i (fun v => f (false ^^ linear k theta row,v)))
      (j (fun v => f (true ^^ linear k theta row,v)))) ?_
    cases linear k theta row <;> simp [Int.add_comm]

theorem tapeSecondMoment {k n : Nat} (tree : AddressTree k n) (f : Bits n → Int) :
    (arrayBias n k (fun word t => f (impliedNoise k tree t word)))^2 ≤
    2^n * (2^k * 2^k * (2^k * signedSum n (fun e => f e * f e))) := by
  apply arrayBiasSquare
  intro t
  exact Int.le_of_eq (noisePermutes tree t (fun e => f e * f e))

#print axioms noisePermutes
#print axioms tapeSecondMoment

/- An arbitrary stochastic encoder with natural column sums Z. An
   encoder need not arise from a passive or even a feasible experiment. -/

theorem signedCast (k : Nat) (a : Bits k → Nat) :
    signedSum k (fun t => (a t : Int)) = (rowSum k a : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [signedSum, rowSum, ih, ih, Int.natCast_add]

theorem rowAtMost (k : Nat) (a : Bits k → Nat) (t : Bits k) :
    a t ≤ rowSum k a := by
  induction k with
  | zero =>
    change Unit at t
    cases t
    exact Nat.le_refl _
  | succ k ih =>
    change Bool × Bits k at t
    obtain ⟨b,t⟩ := t
    rw [rowSum]
    have h := ih (fun w => a (b,w)) t
    cases b <;> omega

theorem columnSquares (W : Nat) (a : Bits W → Nat) :
    signedSum W (fun s => (a s : Int) * a s) ≤ (rowSum W a : Int)^2 := by
  have h := signedMonotone W _ _ (fun s => Int.mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr (rowAtMost W a s)) (Int.natCast_nonneg (a s)))
  rw [signedScale, signedCast] at h
  simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using h

theorem linearizeBias (B M K Z : Int) (m : 0 ≤ M) (u : 0 ≤ K) (z : 0 ≤ Z)
    (sq : B^2 ≤ K * (M*M*(M*Z^2))) : 2*B ≤ (M+K)*M*Z := by
  have v := Int.sq_nonneg ((M-K)*M*Z)
  have e : ((M+K)*M*Z)^2 = ((M-K)*M*Z)^2 + 4*(K*(M*M*(M*Z^2))) := by grind
  have rhs := Int.mul_nonneg (Int.mul_nonneg (Int.add_nonneg m u) m) z
  have cmp (x y : Int) (p : x^2 ≤ y^2) (qy : 0 ≤ y) : x ≤ y := by
    by_cases ok : x ≤ y
    · exact ok
    · have hp := Int.mul_pos (show 0 < x-y by omega) (show 0 < x+y by omega)
      have eq : (x-y)*(x+y) = x^2 - y^2 := by grind
      omega
  apply cmp _ _ _ rhs
  rw [show (2*B)^2=4*B^2 by grind]
  omega

theorem messageBias {k W Z : Nat} (A : Bits W → Bits k → Nat)
    (mass : ∀ t, rowSum W (fun s => A s t) = Z) :
    2 * arrayBias W k (fun s t => A s t) ≤ (2^k+2^W)*2^k*Z := by
  apply linearizeBias _ _ _ _ (Int.pow_nonneg (by decide))
    (Int.pow_nonneg (by decide)) (Int.natCast_nonneg Z)
  apply arrayBiasSquare
  intro t
  have h := columnSquares W (fun s => A s t)
  rw [mass] at h
  exact h

#print axioms signedCast
#print axioms rowAtMost
#print axioms columnSquares
#print axioms linearizeBias
#print axioms messageBias

def targetMass (k : Nat) (A : Bits k → Nat) (w : Bits k) (b : Bool) : Nat :=
  rowSum k (fun t => if linear k w t = b then A t else 0)

theorem targetTotal (k : Nat) (A : Bits k → Nat) (w : Bits k) :
    targetMass k A w false + targetMass k A w true = rowSum k A := by
  unfold targetMass
  rw [← sumAdd]
  apply congrArg (rowSum k)
  funext t
  cases linear k w t <;> simp

theorem targetDiff (k : Nat) (A : Bits k → Nat) (w : Bits k) :
    (targetMass k A w false : Int) - targetMass k A w true =
    walsh k (fun t => A t) w := by
  unfold targetMass walsh
  rw [← signedCast, ← signedCast, Int.sub_eq_add_neg, ← signedSumNeg, ← signedSumAdd]
  apply congrArg (signedSum k)
  funext t
  cases linear k w t <;> simp

theorem targetRisk {k a b h r : Nat} (A : Bits k → Nat) (w : Bits k)
    (run : SplitLoss a b h (targetMass k A w false) (targetMass k A w true) r) :
    (ideal a b h 1 1 : Int) * rowSum k A ≤
      2*(r : Int) + (ideal a b h 1 1 : Int) * magnitude (walsh k (fun t => A t) w) := by
  have bound (x y : Nat) (trial : SplitLoss a b h x y r) :
      (ideal a b h 1 1 : Int) * ((x : Int) + y) ≤
        2*(r : Int) + (ideal a b h 1 1 : Int) * magnitude ((x : Int)-y) := by
    have q := Int.ofNat_le.mpr (Nat.le_trans (idealFloor a b h x y) (splitDominates trial))
    have e : (x : Int)+y = 2*(min x y : Nat)+magnitude ((x : Int)-y) := by
      unfold magnitude
      split <;> omega
    rw [Int.natCast_mul, Int.mul_comm] at q
    rw [e, Int.mul_add, Int.mul_left_comm _ 2]
    omega
  rw [← targetTotal k A w, Int.natCast_add, ← targetDiff]
  exact bound _ _ run

#print axioms targetTotal
#print axioms targetDiff
#print axioms targetRisk

theorem stateRisk {k a b h : Nat} (A : Bits k → Nat) (pay : Bits k → Nat)
    (run : ∀ w, SplitLoss a b h (targetMass k A w false) (targetMass k A w true) (pay w)) :
    (2^k * (ideal a b h 1 1 : Int)) * rowSum k A ≤
      2*(rowSum k pay : Int) + (ideal a b h 1 1 : Int) * cubeBias k (fun t => A t) := by
  have q := signedMonotone k _ _ (fun w => targetRisk A w (run w))
  rw [signedConst, signedSumAdd, signedScale, signedScale, signedCast, ← Int.mul_assoc] at q
  exact q

theorem totalMass {k W Z : Nat} (A : Bits W → Bits k → Nat)
    (mass : ∀ t, rowSum W (fun s => A s t) = Z) :
    signedSum W (fun s => (rowSum k (A s) : Int)) = 2^k*Z := by
  simp only [← signedCast, signedSwap W k (fun s t => A s t)]
  have e : (fun t => signedSum W (fun s => (A s t : Int))) = fun _ => (Z : Int) := by
    funext t
    rw [signedCast, mass]
  rw [e, signedConst]

/-- Equation (6), the width times local testing term. M=2^k, K=2^W.
    Divide by 4 M² Z (a+b)^h to convert to mean risk. The result applies
    separately at each incoming boundary and for every fixed local tape. -/
theorem boundedWidthFloor {k W a b h Z : Nat} (A : Bits W → Bits k → Nat)
    (mass : ∀ t, rowSum W (fun s => A s t) = Z)
    (pay : Bits W → Bits k → Nat)
    (run : ∀ s w, SplitLoss a b h (targetMass k (A s) w false)
      (targetMass k (A s) w true) (pay s w)) :
    ((2 : Int)^k-2^W)*2^k*Z*(ideal a b h 1 1 : Int) ≤
      4*(rowSum W (fun s => rowSum k (pay s)) : Int) := by
  have q := signedMonotone W _ _ (fun s => stateRisk (A s) (pay s) (run s))
  rw [signedScale, totalMass A mass, signedSumAdd, signedScale, signedScale, signedCast] at q
  have merge (M K Z B J R : Int) (j : 0 ≤ J)
      (low : (M*J)*(M*Z) ≤ 2*R+J*B) (bias : 2*B ≤ (M+K)*M*Z) :
      (M-K)*M*Z*J ≤ 4*R := by
    have e := Int.mul_le_mul_of_nonneg_left bias j
    rw [← Int.mul_assoc J 2, Int.mul_comm J 2, Int.mul_assoc] at e
    have d : (M-K)*M*Z*J = 2*((M*J)*(M*Z))-J*((M+K)*M*Z) := by grind
    omega
  exact merge _ _ _ _ _ _ (Int.natCast_nonneg _) q (messageBias A mass)

#print axioms stateRisk
#print axioms totalMass
#print axioms boundedWidthFloor

/- (24O). One spending flag, two records, k=2. The function receives
   only the nonzero indicator, the flag and possible reply bits.
   Unread bits in the finite sums are padding on the observer's tape. -/
def flagStep (nz s u v r : Bool) : Nat × Bool × Bool :=
  if !nz then (0, s, false)
  else if s then (1, true, u)
  else if u = v then (2, false, u)
  else (3, true, r)

theorem flagPath : ∀ x u v r y i j k : Bool,
    let first := flagStep x false u v r
    let last := flagStep y first.2.1 i j k
    first.1 ≤ 3 ∧ last.1 ≤ 3 ∧ first.1 + last.1 ≤ 5 := by
  decide +kernel

def flagMass (a d s next : Bool) : Nat :=
  four fun x y => noise fun f g =>
    let t := parity a d x y
    let tally := fun (h : Bool) =>
      let step := flagStep (x || y) s (t ^^ f) (t ^^ g) (t ^^ h)
      if next then step.2.1.toNat else err step.2.2 t
    3*tally false + tally true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem flagCounts : ∀ a d,
    flagMass a d false false = 30 ∧ flagMass a d true false = 48 ∧
    flagMass a d false true = 72 := by
  decide +kernel

/-- Numerator over 2 × 256². Compare to 39/256 and 3/16. -/
def flagSum (a d : Bool) : Nat :=
  let count := flagMass a d false true
  let start := flagMass a d false false
  256*start + (256-count)*start + count*flagMass a d true false

theorem flagComparison (a d : Bool) :
    8192 * flagSum a d = 1041 * (2*256^2) ∧
    256 * flagSum a d < 39 * (2*256^2) ∧
    16 * flagSum a d < 3 * (2*256^2) := by
  obtain ⟨x,y,z⟩ := flagCounts a d
  unfold flagSum
  rw [x,y,z]
  decide +kernel

#print axioms flagPath
#print axioms flagCounts
#print axioms flagComparison

/-- In (52h), the flags say whether a term matches this cell along
    each axis. Each subset has two tags. True marks odd multiplicity. -/
def gridRow (chosen : Bool) : List Bool → List Bool
  | [] => [!chosen, false]
  | f::fs =>
    let s := gridRow chosen fs
    s ++ if f == chosen then s else s.map Bool.not

theorem gridLength (chosen : Bool) (fs : List Bool) :
    (gridRow chosen fs).length = 2 * 2^fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [gridRow, List.length_append, List.length_cons, Nat.pow_succ]
    split <;> simp only [List.length_map, ih] <;> omega

theorem gridComplements (l : List Bool) :
    l.count true + (l.map Bool.not).count true = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp <;> omega

theorem gridRowCount (chosen : Bool) (fs : List Bool) :
    (gridRow chosen fs).count true =
      if chosen && fs.all id then 0 else 2^fs.length := by
  induction fs with
  | nil => cases chosen <;> rfl
  | cons f fs ih =>
    have h := gridComplements (gridRow chosen fs)
    rw [gridLength] at h
    cases chosen <;> cases f <;> cases hg : fs.all id <;>
      simp [gridRow, List.count_append, Nat.pow_succ, hg] at ih h ⊢ <;> omega

def gridHits (rows : List (Bool × List Bool)) :=
  (rows.map (fun r => r.1 && r.2.all id)).count true

def gridUsed (rows : List (Bool × List Bool)) :=
  (rows.flatMap (fun r => gridRow r.1 r.2)).count true

theorem gridIdentity (u : Nat) (rows : List (Bool × List Bool))
    (hw : ∀ r ∈ rows, r.2.length = u) :
    gridUsed rows + gridHits rows * 2^u = rows.length * 2^u := by
  induction rows with
  | nil => simp [gridUsed, gridHits]
  | cons r rs ih =>
    have hw' := hw r (by simp)
    specialize ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    unfold gridUsed gridHits at ih ⊢
    simp only [List.flatMap_cons, List.map_cons, List.length_cons, List.count_append,
      List.count_cons, gridRowCount, hw', Nat.add_mul, Nat.one_mul]
    cases he : (r.1 && r.2.all id) <;> simp <;> omega

theorem gridExponent (u : Nat) (rows : List (Bool × List Bool))
    (hw : ∀ r ∈ rows, r.2.length = u) (i : Nat) (hi : gridHits rows = i) :
    gridUsed rows = (rows.length - i) * 2^u := by
  have h := gridIdentity u rows hw
  rw [hi] at h
  rw [Nat.sub_mul]
  omega

#print axioms gridLength
#print axioms gridComplements
#print axioms gridRowCount
#print axioms gridIdentity
#print axioms gridExponent

/-- Write a/n, b/n, c/n for powers with exponents t, D-t, r-D.
    Clear the reference-moment identity following (52f). -/
theorem referenceReduction (a b c n : Int) :
    a*(n^4-b^2*c^2)*(n^4-a^2*b^2) - a*b^2*n^2*(n^2-c^2)*(n^2-a^2) =
    a*(n^2-b^2)*(n^6-a^2*b^2*c^2) := by
  grind

#print axioms referenceReduction

/-- A selected integral submeasure of flows, in units of equal mass.
    The successor event still has the same mass. -/
structure PriceFlow where
  before : Nat
  duration : Nat
  after : Nat
  paid : before + duration ≤ after

theorem flowSum (l : List PriceFlow) :
    (l.map PriceFlow.before).sum + (l.map PriceFlow.duration).sum ≤
    (l.map PriceFlow.after).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have hp := a.paid
    simp only [List.map_cons, List.sum_cons]
    omega

/-- (24AV) after choosing the old maximizing atoms. -/
theorem tailIncrement (l : List PriceFlow) (hist : List Nat)
    (m prev next : Nat)
    (hLen : l.length = m) (hOld : (l.map PriceFlow.before).sum = prev)
    (hDom : (l.map PriceFlow.after).Sublist hist)
    (hNew : ∀ v : List Nat, v.Sublist hist → v.length = m → v.sum ≤ next) :
    prev + (l.map PriceFlow.duration).sum ≤ next := by
  rw [← hOld]
  exact Nat.le_trans (flowSum l) (hNew _ hDom (by simp [hLen]))

/-- Both rational comparisons after (24AZ), cleared of denominators.
    a/b is the divergence-to-affinity exponent ratio, i the review. -/
theorem calendarPrices (a b i : Nat) (h : 7*b ≤ 2*a) :
    45*b*(i+8) + 8*a*(i+7) ≤ 24*a*(i+8) ∧
    135*b*(i+9) + 32*a*(i+7) ≤ 72*a*(i+9) := by
  have ht := Nat.mul_le_mul_right i h
  simp only [Nat.mul_add, Nat.mul_assoc] at ht ⊢
  omega

/-- Scaled clipping bound. Old and new heights have a common
    denominator. The new height is at most 3j/4. -/
theorem calendarClip (old new j den : Nat)
    (hh : new ≤ old) (hg : 4*new ≤ 3*j*den) :
    (j+8)*new ≤ j*(old+6*den) := by
  have ht := Nat.mul_le_mul_left j hh
  rw [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_left_comm j 6 den]
  rw [Nat.mul_assoc 3 j den] at hg
  omega

#print axioms flowSum
#print axioms tailIncrement
#print axioms calendarPrices
#print axioms calendarClip

/- Integer version of the separating parity lemma (12cn). -/
theorem linearXorLeft (k : Nat) (r s u : Bits k) :
    linear k (xorRow k r s) u = (linear k r u ^^ linear k s u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Bool × Bits k at r s u
    obtain ⟨b,r⟩ := r
    obtain ⟨c,s⟩ := s
    obtain ⟨d,u⟩ := u
    simp only [linear, xorRow, ih]
    cases b <;> cases c <;> cases d <;>
      cases linear k r u <;> cases linear k s u <;> rfl

theorem linearZeroLeft (k : Nat) (v : Bits k) : linear k (zeros k) v = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Bool × Bits k at v
    obtain ⟨a, v⟩ := v
    simp [zeros, linear, ih]

theorem xorDifference (k : Nat) (r s : Bits k) (h : xorRow k r s = zeros k) :
    r = s := by
  induction k with
  | zero => cases r; cases s; rfl
  | succ k ih =>
    change Bool × Bits k at r s
    obtain ⟨b,r⟩ := r
    obtain ⟨c,s⟩ := s
    change (b ^^ c, xorRow k r s) = (false, zeros k) at h
    rw [Prod.mk.injEq] at h
    rw [ih r s h.2]
    have : b = c := by have := h.1; cases b <;> cases c <;> simp_all
    rw [this]

theorem majorityCharacter (k : Nat) (s : Bits k → Bool)
    (h : ∀ u v, s (xorRow k u v) = (s u ^^ s v)) :
    ∃ r, ∀ u, s u = linear k r u := by
  induction k with
  | zero =>
    have ha := h () ()
    refine ⟨(), ?_⟩
    intro u
    cases u
    simp [xorRow, linear] at *
    exact ha
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih (fun v => s (false,v)) (fun u v => h (false,u) (false,v))
    refine ⟨(s (true,zeros k),r), ?_⟩
    intro u
    change Bool × Bits k at u
    obtain ⟨b,u⟩ := u
    cases b
    · simp [linear, hr]
    · have ha := h (true,zeros k) (false,u)
      simpa [xorRow, xorZeroLeft, linear, hr] using ha

theorem walshNegative (k : Nat) (a : Bits k → Int) (t : Bits k) :
    walsh k (fun w => -a w) t = -walsh k a t := by
  unfold walsh
  rw [← signedSumNeg]
  congr 1
  funext w
  cases linear k t w <;> simp

theorem walshInvolution (k : Nat) (a : Bits k → Int) (t : Bits k) :
    walsh k (walsh k a) t = 2^k * a t := by
  induction k with
  | zero => cases t; simp [walsh, signedSum, linear]
  | succ k ih =>
    change Bool × Bits k at t
    obtain ⟨b,t⟩ := t
    cases b <;> rw [walshButterfly] <;>
      simp only [walshButterfly, Bool.false_eq_true, ↓reduceIte, walshAdd, walshNegative,
                 ih, Int.pow_succ] <;> grind

theorem walshFlat (k : Nat) (d : Int) (t : Bits k) (h : t ≠ zeros k) :
    walsh k (fun _ => d) t = 0 := by
  induction k with
  | zero => cases t; exact (h rfl).elim
  | succ k ih =>
    change Bool × Bits k at t
    obtain ⟨b,t⟩ := t
    cases b
    · have ht : t ≠ zeros k := fun he => h (by rw [he]; rfl)
      rw [walshButterfly]
      simp [ih t ht]
    · rw [walshButterfly]
      simp
      omega

def oriented (k : Nat) (w : Bits k → Int) (u : Bits k) (b : Bool) (t : Bits k) : Int :=
  if b then -(if linear k u t then -w t else w t)
       else if linear k u t then -w t else w t

theorem orientedSum (k : Nat) (w : Bits k → Int) (u : Bits k) (b : Bool) :
    signedSum k (oriented k w u b) = if b then -walsh k w u else walsh k w u := by
  unfold oriented
  cases b <;> simp [signedSumNeg, walsh]

theorem threeSigns (x : Int) (hx : 0 ≤ x) (b c d i j : Bool)
    (bad : d ≠ (b ^^ c)) :
    (if b then -(if i then -x else x) else (if i then -x else x)) +
    (if c then -(if j then -x else x) else (if j then -x else x)) +
    (if d then -(if i ^^ j then -x else x) else (if i ^^ j then -x else x)) ≤ x := by
  cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> simp_all <;> omega

theorem largeSigns (k : Nat) (w : Bits k → Int) (hw : ∀ t, 0 ≤ w t)
    (s : Bits k → Bool) (h : ∀ u,
      signedSum k w < 3 * (if s u then -walsh k w u else walsh k w u)) :
    ∀ u v, s (xorRow k u v) = (s u ^^ s v) := by
  intro u v
  apply Classical.byContradiction
  intro bad
  have hm := signedMonotone k
    (fun t => oriented k w u (s u) t + oriented k w v (s v) t +
       oriented k w (xorRow k u v) (s (xorRow k u v)) t) w (by
        intro t
        simp only [oriented, linearXorLeft]
        exact threeSigns (w t) (hw t) _ _ _ _ _ bad)
  rw [signedSumAdd, signedSumAdd, orientedSum, orientedSum, orientedSum] at hm
  have := h (xorRow k u v)
  have := h u
  have := h v
  omega

theorem signedInterval (x m : Int) (i j : Bool) (hi : m < 3 * (if i then -x else x)) :
    3 * (if j then -x else x) + (m+1) ≤
       3 * (if i then -x else x) + (if i ^^ j then -(m+1) else (m+1)) := by
  cases i <;> cases j <;> simp_all <;> omega

theorem majorityGap (k : Nat) (w : Bits k → Int) (i j : Bits k) (ne : i ≠ j)
    (h : ∀ u, signedSum k w < 3 * (if linear k i u then -walsh k w u else walsh k w u)) :
    signedSum k w < 3 * (w i - w j) := by
  let m := signedSum k w
  have he := signedMonotone k
    (fun u => 3 * (if linear k j u then -walsh k w u else walsh k w u) + (m+1))
    (fun u => 3 * (if linear k i u then -walsh k w u else walsh k w u) +
      (if linear k (xorRow k i j) u then -(m+1) else (m+1))) (by
        intro u
        rw [linearXorLeft]
        exact signedInterval _ m _ _ (h u))
  rw [signedSumAdd, signedConst _ (m+1), signedSumAdd, signedScale, signedScale] at he
  change 3 * walsh k (walsh k w) j + 2^k * (m+1) ≤
    3 * walsh k (walsh k w) i + walsh k (fun _ => m+1) (xorRow k i j) at he
  rw [walshInvolution, walshInvolution, walshFlat _ _ _ (fun h0 => ne (xorDifference _ _ _ h0))] at he
  have h2 : (0 : Int) < 2^k := Int.pow_pos (by decide)
  change m < _
  apply Classical.byContradiction
  intro bad
  have h3 := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt bad) (Int.le_of_lt h2)
  grind

theorem separatingParity (k : Nat) (w : Bits k → Int) (hw : ∀ t, 0 ≤ w t)
    (pos : 0 < signedSum k w)
    (gap : ∀ i, ∃ j, i ≠ j ∧ 3 * (w i - w j) ≤ signedSum k w) :
    ∃ u, u ≠ zeros k ∧ 3 * magnitude (walsh k w u) ≤ signedSum k w := by
  apply Classical.byContradiction
  intro bad
  have hh : ∀ u, signedSum k w < 3 * magnitude (walsh k w u) := by
    intro u
    by_cases hz : u = zeros k
    · rw [hz]
      have hzero : walsh k w (zeros k) = signedSum k w := by simp [walsh, linearZeroLeft]
      rw [hzero, magnitude]
      split <;> omega
    · exact Int.lt_of_not_ge (fun h => bad ⟨u,hz,h⟩)
  let s := fun u => decide (walsh k w u < 0)
  have h : ∀ u, signedSum k w < 3 * (if s u then -walsh k w u else walsh k w u) := by
    intro u
    simpa [s, magnitude] using hh u
  obtain ⟨i,hi⟩ := majorityCharacter k s (largeSigns k w hw s h)
  obtain ⟨j,ne,he⟩ := gap i
  exact Int.not_le_of_gt (majorityGap k w i j ne (by intro u; rw [← hi]; exact h u)) he

/- For positive integral weights z (e.g. after clearing a common
   denominator), D is twice the elementary symmetric polynomial U.
   The weights used in separatingParity will be 3 Z D times the gradient. -/
theorem signedRemainder (k : Nat) (i : Bits k) (f g : Bits k → Int)
    (h : ∀ t, t ≠ i → f t ≤ g t) :
    signedSum k f - f i ≤ signedSum k g - g i := by
  induction k with
  | zero => cases i; simp [signedSum]
  | succ k ih =>
    change Bool × Bits k at i
    obtain ⟨b,i⟩ := i
    rw [signedSum, signedSum]
    cases b
    · have h₁ := ih i (fun u => f (false,u)) (fun u => g (false,u))
        (fun u hu => h (false,u) (fun he => hu (congrArg Prod.snd he)))
      have h₂ := signedMonotone k (fun u => f (true,u)) (fun u => g (true,u))
        (fun u => h (true,u) (by intro he; cases he))
      omega
    · have h₁ := ih i (fun u => f (true,u)) (fun u => g (true,u))
        (fun u hu => h (true,u) (fun he => hu (congrArg Prod.snd he)))
      have h₂ := signedMonotone k (fun u => f (false,u)) (fun u => g (false,u))
        (fun u => h (false,u) (by intro he; cases he))
      omega

theorem signedTerm (k : Nat) (f : Bits k → Int) (hf : ∀ t, 0 ≤ f t) (i : Bits k) :
    f i ≤ signedSum k f := by
  have h := signedRemainder k i (fun _ => 0) f (fun t _ => hf t)
  rw [signedConst, Int.mul_zero] at h
  omega

theorem signedDistinct (k : Nat) (f : Bits k → Int) (hf : ∀ t, 0 ≤ f t)
    (i j : Bits k) (h : i ≠ j) : f i + f j ≤ signedSum k f := by
  classical
  let g := fun t => if t = j then f t else 0
  have h₁ := signedRemainder k i g f (by intro t _; unfold g; split <;> simp [hf])
  have h₂ := signedTerm k g (by intro t; unfold g; split <;> simp [hf]) j
  have hi : g i = 0 := ite_eq_right h
  have hj : g j = f j := ite_eq_left rfl
  rw [hi] at h₁
  rw [hj] at h₂
  omega

theorem signedArgmax (k : Nat) (f : Bits k → Int) : ∃ i, ∀ j, f j ≤ f i := by
  induction k with
  | zero => exact ⟨(), fun j => by cases j; exact Int.le_refl _⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih (fun t => f (false,t))
    obtain ⟨j,hj⟩ := ih (fun t => f (true,t))
    by_cases h : f (true,j) ≤ f (false,i)
    · refine ⟨(false,i), ?_⟩
      intro t
      change Bool × Bits k at t
      obtain ⟨b,t⟩ := t
      cases b
      · exact hi t
      · exact Int.le_trans (hj t) h
    · refine ⟨(true,j), ?_⟩
      intro t
      change Bool × Bits k at t
      obtain ⟨b,t⟩ := t
      cases b
      · exact Int.le_trans (hi t) (by omega)
      · exact hj t

theorem signedRunner (k : Nat) (f : Bits (k+1) → Int) (hf : ∀ t, 0 < f t)
    (i : Bits (k+1)) : ∃ j, i ≠ j ∧ ∀ t, t ≠ i → f t ≤ f j := by
  classical
  obtain ⟨j,hj⟩ := signedArgmax (k+1) (fun t => if t = i then 0 else f t)
  have ne : j ≠ i := by
    change Bool × Bits k at i
    obtain ⟨b,i⟩ := i
    have hne : ((!b,i) : Bits (k+1)) ≠ (b,i) := by cases b <;> intro he <;> cases he
    intro e
    have h := hj (!b,i)
    split at h
    · contradiction
    · exact Int.not_le_of_gt (hf _) h
  refine ⟨j,Ne.symm ne,?_⟩
  intro t ht
  have := hj t
  simpa [ht,ne] using this

def doublePair (k : Nat) (z : Bits k → Int) : Int :=
  signedSum k (fun i => z i * (signedSum k z - z i))

def cutWeight (k : Nat) (z : Bits k → Int) (i : Bits k) : Int :=
  4 * signedSum k z * (z i * (signedSum k z - z i)) + -(doublePair k z) * z i

theorem cutTotal (k : Nat) (z : Bits k → Int) :
    signedSum k (cutWeight k z) = 3 * (signedSum k z * doublePair k z) := by
  unfold cutWeight
  rw [signedSumAdd, signedScale, signedScale]
  unfold doublePair
  grind

theorem pairBounds (k : Nat) (z : Bits k → Int) (hz : ∀ i, 0 < z i)
    (i j : Bits k) (hj : ∀ t, t ≠ i → z t ≤ z j) :
    (signedSum k z - z i) * (signedSum k z + z i - z j) ≤ doublePair k z ∧
    doublePair k z ≤ 2 * signedSum k z * (signedSum k z - z i) := by
  let Z := signedSum k z
  have h := signedRemainder k i (fun t => (Z - z j) * z t)
    (fun t => z t * (Z - z t)) (by
      intro t ht
      rw [Int.mul_comm]
      exact Int.mul_le_mul_of_nonneg_left (by have := hj t ht; omega) (Int.le_of_lt (hz t)))
  have g := signedRemainder k i (fun t => z t * (Z - z t)) (fun t => Z * z t) (by
      intro t _
      rw [Int.mul_comm _ (z t)]
      exact Int.mul_le_mul_of_nonneg_left (by have := hz t; omega) (Int.le_of_lt (hz t)))
  rw [signedScale] at h g
  have hZ := signedTerm k z (fun t => Int.le_of_lt (hz t)) i
  have hx := Int.mul_nonneg (Int.sub_nonneg_of_le hZ) (Int.sub_nonneg_of_le hZ)
  unfold doublePair
  unfold Z at h g
  grind

theorem weightGap (Z D a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : a+b ≤ Z)
    (hd : 0 ≤ D) (lo : (Z-a)*(Z+a-b) ≤ D) :
    (4 * Z * (a * (Z - a)) + -D * a) - (4 * Z * (b * (Z - b)) + -D * b) ≤ Z*D := by
  have hZ : 0 ≤ Z := by omega
  by_cases h : a ≤ b
  · have g := Int.mul_nonneg (Int.mul_nonneg hZ (show 0 ≤ b-a by omega))
                              (show 0 ≤ Z-a-b by omega)
    have h1 := Int.mul_nonneg hd (show 0 ≤ Z+a-b by omega)
    grind
  · have e := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ Z+a-b by omega)
    have g := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ Z-(a-b) by omega)
                       (show 0 ≤ Z-(a-b) by omega)) (show 0 ≤ Z-a by omega)
    have h1 := Int.mul_nonneg (Int.mul_nonneg hZ (show 0 ≤ a-b by omega)) hb
    grind

theorem gradientParity (k : Nat) (z : Bits (k+1) → Int) (hz : ∀ i, 0 < z i) :
    ∃ u, u ≠ zeros (k+1) ∧
      magnitude (walsh (k+1) (cutWeight (k+1) z) u) ≤
        signedSum (k+1) z * doublePair (k+1) z := by
  let Z := signedSum (k+1) z
  let D := doublePair (k+1) z
  have nn := fun t => Int.le_of_lt (hz t)
  have nz : 0 < Z := Int.lt_of_lt_of_le (hz _) (signedTerm _ z nn (zeros _))
  have nd : 0 < D := by
    let i := zeros (k+1)
    obtain ⟨j,ne,hj⟩ := signedRunner k z hz i
    have ht : z i + z j ≤ Z := signedDistinct _ z nn i j ne
    have hx := hz i
    have hy := hz j
    exact Int.lt_of_lt_of_le (Int.mul_pos (show 0 < Z-z i by omega)
          (show 0 < Z+z i-z j by omega)) (pairBounds _ z hz i j hj).1
  have pos : 0 < signedSum (k+1) (cutWeight (k+1) z) := by
    rw [cutTotal]
    exact Int.mul_pos (by decide) (Int.mul_pos nz nd)
  have hn : ∀ i, 0 ≤ cutWeight (k+1) z i := by
    intro i
    obtain ⟨j,_,hj⟩ := signedRunner k z hz i
    have hb : D ≤ 2*Z*(Z-z i) := (pairBounds _ z hz i j hj).2
    have hp := Int.mul_nonneg (show 0 ≤ 4*Z*(Z-z i)-D by
                                have he : 4*Z*(Z-z i) = 2*(2*Z*(Z-z i)) := by grind
                                omega) (nn i)
    change 0 ≤ 4*Z*(z i*(Z-z i)) + -D*z i
    grind
  have gap : ∀ i, ∃ j, i ≠ j ∧
      3 * (cutWeight (k+1) z i - cutWeight (k+1) z j) ≤
      signedSum (k+1) (cutWeight (k+1) z) := by
    intro i
    obtain ⟨j,ne,hj⟩ := signedRunner k z hz i
    refine ⟨j,ne,?_⟩
    rw [cutTotal]
    exact Int.mul_le_mul_of_nonneg_left
      (weightGap Z D (z i) (z j) (nn i) (nn j) (signedDistinct _ z nn i j ne)
        (Int.le_of_lt nd) (pairBounds _ z hz i j hj).1) (by decide)
  obtain ⟨u,hu,hv⟩ := separatingParity _ _ hn pos gap
  rw [cutTotal] at hv
  exact ⟨u,hu,by omega⟩

/- Two ordinary uses, three equiprobable messages, p=1/4.
   Success is the sum over received words of the largest likelihood.
   The last two inequalities use 36/25 < the positive cube root of 3. -/
def lengthTwoLikelihood (s y : Nat) : Nat :=
  (if s%2 = y%2 then 3 else 1) * (if s/2 = y/2 then 3 else 1)

def lengthTwoCorrect (y : Nat) :=
  max (lengthTwoLikelihood 0 y) (max (lengthTwoLikelihood 1 y) (lengthTwoLikelihood 2 y))

theorem lengthTwoPrefactor :
    8 * (48 - (lengthTwoCorrect 0 + lengthTwoCorrect 1 +
              lengthTwoCorrect 2 + lengthTwoCorrect 3)) = 3*48 ∧
    36^3 < 3*25^3 ∧ (36*25 + 36^2)^2 > 12*25^4 := by decide

#print axioms linearXorLeft
#print axioms linearZeroLeft
#print axioms xorDifference
#print axioms majorityCharacter
#print axioms walshNegative
#print axioms walshInvolution
#print axioms walshFlat
#print axioms orientedSum
#print axioms threeSigns
#print axioms largeSigns
#print axioms signedInterval
#print axioms majorityGap
#print axioms separatingParity
#print axioms signedRemainder
#print axioms signedTerm
#print axioms signedDistinct
#print axioms signedArgmax
#print axioms signedRunner
#print axioms cutTotal
#print axioms pairBounds
#print axioms weightGap
#print axioms gradientParity
#print axioms lengthTwoPrefactor

/- (12cp). After the first discard keep the third account at m.
   P is the running maximum of the sum of all three accounts. -/
inductive LastPair (m : Int) : Int → Int → Int → Prop where
  | start {x y P : Int} (hx : x ≤ m) (hy : y ≤ m) (hp : x+y+m ≤ P) :
      LastPair m x y P
  | left {x y P a : Int} (h : LastPair m x y P) (order : x ≤ y) (step : a ≤ 1) :
      LastPair m (x+a) y (max P (x+a+y+m))
  | right {x y P a : Int} (h : LastPair m x y P) (order : y ≤ x) (step : a ≤ 1) :
      LastPair m x (y+a) (max P (x+y+a+m))

theorem pairBarrier {m x y P : Int} (h : LastPair m x y P) :
    x+y+m ≤ P ∧ 2*x ≤ max (2*m) (P-m+2) ∧ 2*y ≤ max (2*m) (P-m+2) := by
  induction h <;> omega

theorem survivorScores {m x y P w u : Int} (h : LastPair m x y P)
    (endSum : w = x+y+m) (large : 3*m ≤ w) (peak : P ≤ w+u) :
    m-u-2 ≤ w-2*x ∧ m-u-2 ≤ w-2*y := by
  have := pairBarrier h
  omega

/- (12dh). The crossing clock is erased on finishing the first date.
   Intermediate labels store three rounded digits and no position. -/
def releaseLabel (a b c : Nat) := 1+a+101*b+10201*c

theorem releasePacking (a b c : Nat) (ha : a ≤ 100) (hb : b ≤ 100) (hc : c ≤ 100) :
    let r := releaseLabel a b c
    1 ≤ r ∧ r < 1030302 ∧ (r-1)%101 = a ∧ ((r-1)/101)%101 = b ∧
    (r-1)/10201 = c ∧ 1030302+4 ≤ 2^20 := by
  simp only [releaseLabel]
  omega

theorem releaseSpend (t : Nat) (hit : 8000 ≤ t) (timeout : t ≤ 60000) :
    60000-t ≤ 50*1040 ∧ t+(60000-t)+40000 = 100000 ∧ 40000 ≤ (60000 : Nat) := by
  omega

def roundingError (unit r : Int) (b : Bool) := if b then unit-r else -r

theorem roundingSpread (unit x y : Int) (a b : Bool) (hx : 0 ≤ x) (ix : x < unit)
    (iy : y < unit) (rank : a = true → b = false → y ≤ x) :
    roundingError unit x a - roundingError unit y b ≤ unit := by
  cases a <;> cases b <;> simp [roundingError] at * <;> omega

#print axioms pairBarrier
#print axioms survivorScores
#print axioms releasePacking
#print axioms releaseSpend
#print axioms roundingSpread

/- (24BD), (24BJ) and the break implementation, after clearing
   denominators. The order on labels enforces the prefix restriction.
   Each nonempty attempt supplies the price column of its estimate. -/
def admissibleRank {K : Nat} (p : Fin K → Nat) (i j : Fin K) : Prop :=
  i ≤ j ∧ ∀ l, i ≤ l → p l ≤ p j

def breakRun {K : Nat}
    (choose : (Fin K → Nat) → Fin K → Fin K) (i : Fin K) :
    List (Option (Fin K → Nat)) → Fin K
  | [] => i
  | none :: rest => breakRun choose i rest
  | some p :: rest => breakRun choose (choose p i) rest

theorem breakOrder {K : Nat} (choose : (Fin K → Nat) → Fin K → Fin K)
    (ok : ∀ p i, admissibleRank p i (choose p i))
    (i : Fin K) (xs : List (Option (Fin K → Nat))) :
    i ≤ breakRun choose i xs := by
  induction xs generalizing i with
  | nil => simp [breakRun]
  | cons h xs ih =>
    cases h with
    | none => exact ih i
    | some p =>
      have h := (ok p i).1
      have r := ih (choose p i)
      simp only [breakRun]
      omega

theorem breakBest {K : Nat} (choose : (Fin K → Nat) → Fin K → Fin K)
    (ok : ∀ p i, admissibleRank p i (choose p i))
    (p : Fin K → Nat) (i : Fin K) (xs : List (Option (Fin K → Nat)))
    (valid : ∀ q, some q ∈ xs → q = p) (hit : some p ∈ xs) :
    admissibleRank p i (breakRun choose i xs) := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons h xs ih =>
    have tail : ∀ q, some q ∈ xs → q = p :=
      fun q hq => valid q (List.mem_cons_of_mem _ hq)
    cases h with
    | none =>
      simp at hit
      exact ih i tail hit
    | some q =>
      have same := valid q (by simp)
      subst q
      refine ⟨breakOrder choose ok i _, ?_⟩
      intro l hl
      have best := (ok p i).2 l hl
      simp only [breakRun]
      by_cases again : some p ∈ xs
      · exact Nat.le_trans best ((ih (choose p i) tail again).2 (choose p i) (by omega))
      · have misses : ∀ j, breakRun choose j xs = j := by
          clear ih hit valid
          induction xs with
          | nil => intro j; rfl
          | cons h ys hys =>
            cases h with
            | none =>
              exact hys (fun r hr => tail r (by simp [hr])) (by simpa using again)
            | some q =>
              have e := tail q (by simp)
              subst q
              exact False.elim (again (by simp))
        rw [misses]
        exact best

theorem priceRepair (raw rounded guide paid gate eta gamma : Nat)
    (positive : 0 < gamma)
    (small : gamma ≤ eta)
    (close : rounded ≤ raw + 2*eta)
    (isolated : 0 < rounded → 2*gamma ≤ raw)
    (approximation : raw ≤ guide + gamma)
    (restored : guide ≤ paid - 3*eta ∨ guide + 3*eta ≤ gate + paid) :
    rounded ≤ gate + paid := by omega

inductive PriceChain : Nat → Nat → Nat → Prop where
  | nil (a : Nat) : PriceChain a a 0
  | step {a b c d e : Nat} : a ≤ b + d → PriceChain b c e → PriceChain a c (d+e)

theorem chainService {a b cost : Nat} (path : PriceChain a b cost) :
    a ≤ b + cost := by
  induction path with
  | nil => omega
  | step h _ ih => omega

theorem chainMistake {a b cost localCost : Nat} (path : PriceChain a b cost)
    (miss : b ≤ localCost) : a ≤ cost + localCost := by
  have := chainService path
  omega

#print axioms breakOrder
#print axioms breakBest
#print axioms priceRepair
#print axioms chainService
#print axioms chainMistake

end NoisyAmortization
