import Std

abbrev IQ := Int × Int
abbrev Panel := IQ × IQ

def add (u v : IQ) : IQ := (u.1+v.1,u.2+v.2)
def sub (u v : IQ) : IQ := (u.1-v.1,u.2-v.2)
def quarter (u : IQ) : IQ := (-u.2,u.1)
def normSq (u : IQ) : Int := u.1*u.1+u.2*u.2
def rotateAll (p : Panel) : Panel := (quarter p.1,quarter p.2)

-- H numerator: its physical global factor 1/sqrt(2) is public.
def h (p : Panel) : Panel := (add p.1 p.2,sub p.1 p.2)
def d (p : Panel) : Panel := (quarter p.1,p.2)

theorem addRotate (u v : IQ) : quarter (add u v) = add (quarter u) (quarter v) := by
  simp [quarter,add]
  omega

theorem subRotate (u v : IQ) : quarter (sub u v) = sub (quarter u) (quarter v) := by
  simp [quarter,sub]
  omega

theorem normRotate (u : IQ) : normSq (quarter u) = normSq u := by
  simp [normSq,quarter,Int.neg_mul,Int.mul_neg,Int.add_comm]

theorem hCommutes (p : Panel) : h (rotateAll p) = rotateAll (h p) := by
  simp [h,rotateAll,addRotate,subRotate]

theorem dCommutes (p : Panel) : d (rotateAll p) = rotateAll (d p) := by rfl

def step (b : Bool) (p : Panel) : Panel := if b then d p else h p
def word (ops : List Bool) (p : Panel) : Panel := ops.foldl (fun p b => step b p) p

theorem allWordCovariance (ops : List Bool) (p : Panel) :
    word ops (rotateAll p) = rotateAll (word ops p) := by
  induction ops generalizing p with
  | nil => rfl
  | cons b rest ih =>
    simp only [word,List.foldl_cons]
    cases b
    · rw [show step false (rotateAll p) = rotateAll (step false p) from hCommutes p]
      exact ih (step false p)
    · rw [show step true (rotateAll p) = rotateAll (step true p) from dCommutes p]
      exact ih (step true p)

theorem allWordPower (ops : List Bool) (p : Panel) :
    normSq (word ops (rotateAll p)).1 = normSq (word ops p).1 := by
  rw [allWordCovariance]
  exact normRotate _

def z (k : Fin 4) : IQ :=
  if k=0 then (3,4) else if k=1 then (-4,3) else if k=2 then (-3,-4) else (4,-3)
def panel (s : Bool) (k : Fin 4) : Panel :=
  let w := quarter (z k)
  (z k,if s then w else (-w.1,-w.2))

def before (p : Panel) : Int := normSq (h (d p)).1
def after (p : Panel) : Int := normSq (d (h p)).1
def anchor : IQ := (5,0)
def replace (j : Bool) (p : Panel) : Panel := if j then (p.1,anchor) else (anchor,p.2)
def locate (f : Panel → Int) (p : Panel) (j : Bool) : Bool :=
  decide (35 < (f (replace j p) - f p).natAbs)

theorem sourceOrbit : ∀ s : Bool, ∀ k : Fin 4,
    rotateAll (panel s k) = panel s (k+1) := by decide

theorem trueOrderNumeric : ∀ s : Bool, ∀ k : Fin 4,
    after (panel s k) = 50 ∧ before (panel s k) = (if s then 100 else 0) := by decide

theorem replacementNeverNull : ∀ s : Bool, ∀ k : Fin 4, ∀ j : Bool,
    replace j (panel s k) ≠ panel s k := by decide

theorem unitBeforeAndAfter : ∀ s : Bool, ∀ k : Fin 4, ∀ j : Bool,
    let p := replace j (panel s k)
    normSq p.1 = 25 ∧ normSq p.2 = 25 := by decide

theorem afterParity : ∀ s : Bool, ∀ k : Fin 4,
    locate after (panel s k) false = decide (k.val%2=0) ∧
    locate after (panel s k) true = decide (k.val%2=1) := by decide

theorem beforeSigns : ∀ s : Bool, ∀ k : Fin 4,
    locate before (panel s k) false = decide ((panel s k).1.1<0) ∧
    locate before (panel s k) true = decide ((panel s k).2.1<0) := by decide

def mask (f : Panel → Int) (p : Panel) : Bool × Bool :=
  (locate f p false,locate f p true)

theorem beforeSignatureInjective : ∀ s t : Bool, ∀ k l : Fin 4,
    before (panel s k) = before (panel t l) →
    mask before (panel s k) = mask before (panel t l) → s=t ∧ k=l := by decide

theorem dualReportMargin : ∀ s : Bool, ∀ k : Fin 4, ∀ j : Bool,
    let p := panel s k
    5 ≤ ((Int.ofNat (after (replace j p) - after p).natAbs)-35).natAbs ∧
    15 ≤ ((Int.ofNat (before (replace j p) - before p).natAbs)-35).natAbs := by decide

def realTenths (k : Fin 4) : Int := 2*(z k).1
def nColor (e : Nat) : Nat := if e<1 then 1 else if e<7 then 2 else if e<8 then 3 else 4
def color (e : Nat) (k : Fin 4) : Nat :=
  if e<1 then 0 else if e<7 then (if k=1 ∨ k=0 then 0 else 1)
  else if e<8 then (if k=1 ∨ k=3 then 0 else if k=2 then 1 else 2) else k.val

theorem colorsPreregistered : ∀ e : Fin 9, ∀ i j : Fin 4, i≠j →
    (realTenths i-realTenths j).natAbs ≤ 2*e.val → color e.val i ≠ color e.val j := by decide

theorem rangePreregistered : ∀ e : Fin 9, ∀ i : Fin 4, color e.val i<nColor e.val := by decide

theorem closestAndTripleSpan :
    (realTenths 0-realTenths 3).natAbs = 2 ∧
    (realTenths 1-realTenths 0).natAbs = 14 ∧
    (realTenths 1-realTenths 3).natAbs = 16 := by decide

#print axioms addRotate
#print axioms subRotate
#print axioms normRotate
#print axioms hCommutes
#print axioms dCommutes
#print axioms allWordCovariance
#print axioms allWordPower
#print axioms sourceOrbit
#print axioms trueOrderNumeric
#print axioms replacementNeverNull
#print axioms unitBeforeAndAfter
#print axioms afterParity
#print axioms beforeSigns
#print axioms beforeSignatureInjective
#print axioms dualReportMargin
#print axioms colorsPreregistered
#print axioms rangePreregistered
#print axioms closestAndTripleSpan
