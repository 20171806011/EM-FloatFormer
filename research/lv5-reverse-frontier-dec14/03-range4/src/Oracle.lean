/-! Exact finite lower-bound checker for RANGE-4. No arithmetic external to the kernel. -/
namespace RF4

inductive Cut where | lo | mid | hi deriving DecidableEq
inductive Digit where | a | b | c | d deriving DecidableEq
open Cut Digit

def observed : Cut → Digit → Bool
  | lo, a => false
  | lo, _ => true
  | mid, a | mid, b => false
  | mid, _ => true
  | hi, d => true
  | hi, _ => false

structure V where
  k0 : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat
  z1 : Nat
  z2 : Nat
  deriving DecidableEq

def plus (u v : V) : V :=
  ⟨u.k0+v.k0, u.k1+v.k1, u.k2+v.k2, u.k3+v.k3, u.z1+v.z1, u.z2+v.z2⟩
def meet (u v : V) : V :=
  ⟨min u.k0 v.k0, min u.k1 v.k1, min u.k2 v.k2, min u.k3 v.k3,
   min u.z1 v.z1, min u.z2 v.z2⟩
def test (u v : V) : Bool :=
  u.k0 ≤ v.k0 && u.k1 ≤ v.k1 && u.k2 ≤ v.k2 && u.k3 ≤ v.k3 &&
    u.z1 ≤ v.z1 && u.z2 ≤ v.z2

def liftV (a0 a1 a2 a3 : Nat) : V := ⟨a0,a1,a2,a3,64*a0+a1,64*a0+a2⟩

def charge : Nat → V
  | 0 => liftV 1 3 3 1
  | 1 => liftV 0 1 2 1
  | 2 => liftV 0 0 1 1
  | _ => liftV 0 0 0 1

def flip (x : Digit) (i : Cut) (r : Bool) : Nat := if observed i x == r then 0 else 1
def cost (i j k : Cut) (r s t : Bool) (x : Digit) : V :=
  charge (flip x i r + flip x j s + flip x k t)

structure Quad where
  q0 : V
  q1 : V
  q2 : V
  q3 : V

def prediction (m : Digit → V) : Quad :=
  let p := plus (m a) (m d)
  let q := plus (m b) (m c)
  ⟨plus q (plus (m d) (m d)), plus p (plus (m c) (m c)),
   plus p (plus (m b) (m b)), plus q (plus (m a) (m a))⟩

def Quad.read (f : Quad) : Digit → V
  | a => f.q0
  | b => f.q1
  | c => f.q2
  | d => f.q3

def Quad.merge (f g : Quad) : Quad :=
  ⟨plus f.q0 g.q0, plus f.q1 g.q1, plus f.q2 g.q2, plus f.q3 g.q3⟩

inductive Book where
  | one (w : Digit)
  | two (w e : Digit)
  | three (w e f : Digit)
  | all
  deriving DecidableEq

def Book.minimize : Book → Quad → V
  | .one i, f => f.read i
  | .two i j, f => meet (f.read i) (f.read j)
  | .three i j k, f => meet (f.read i) (meet (f.read j) (f.read k))
  | .all, f => meet (meet f.q0 f.q1) (meet f.q2 f.q3)

abbrev Cell := Cut → Bool → Quad

def line (i j : Cut) (r s : Bool) : Cell := fun k t => prediction (cost i j k r s t)
def merge (f g : Cell) : Cell := fun k t => (f k t).merge (g k t)

def rule (u : Cell) (D : Book) (k : Cut) : V :=
   plus (D.minimize (u k false)) (D.minimize (u k true))

def localCost (D : Book) (mode : Option Cut) (u : Cell) : V :=
   match mode with
   | none => meet (rule u D lo) (meet (rule u D mid) (rule u D hi))
   | some k => rule u D k

def freeCost (g : Cell → V) (p q r s : Cell) : V :=
   plus (plus (g p) (g q)) (plus (g r) (g s))

def binaryCost (g : Cell → V) (p q r s : Cell) : V :=
   let pq := merge p q
   let rs := merge r s
   let pr := merge p r
   let qs := merge q s
   let ps := merge p s
   let qr := merge q r
   meet (meet (plus (g p) (g (merge q rs))) (plus (g q) (g (merge p rs))))
    (meet (meet (plus (g r) (g (merge pq s))) (plus (g s) (g (merge pq r))))
     (meet (meet (plus (g pq) (g rs)) (plus (g pr) (g qs))) (plus (g ps) (g qr))))

def cuts (f : Cut → Bool) : Bool := f lo && f mid && f hi

def eval3 (D : Book) (mode : Option Cut) (t2 t4 : V) (i j k : Cut) : Bool :=
   let g := localCost D mode
   let p := line i j false false
   let q := line i j false true
   let r := line i k true false
   let s := line i k true true
   test t2 (binaryCost g p q r s) && test t4 (freeCost g p q r s)

def act3 (D : Book) (t2 t4 : V) : Bool :=
   cuts (fun i => cuts (fun j => cuts (eval3 D none t2 t4 i j)))
def fixed3 (D : Book) (t2 t4 : V) : Bool :=
   cuts (fun i => cuts (fun j => cuts (fun k => eval3 D (some k) t2 t4 i j j)))

def small (x y z : Nat) : V := ⟨x,y,z,32,0,0⟩


inductive Width where | w1 | w2 | w3 | w4 deriving DecidableEq
open Width

def Book.width : Book → Width
  | .one _ => w1
  | .two _ _ => w2
  | .three _ _ _ => w3
  | .all => w4

def books : List Book :=
 [.one a, .one b, .one c, .one d,
  .two a b, .two a c, .two a d, .two b c, .two b d, .two c d,
  .three a b c, .three a b d, .three a c d, .three b c d, .all]

def Book.accept (B : Book) (x : Digit) : Bool :=
  match B with
  | .one i => decide (x=i)
  | .two i j => decide (x=i ∨ x=j)
  | .three i j k => decide (x=i ∨ x=j ∨ x=k)
  | .all => true

def alone : Width → V
  | w1 => small 4 24 48
  | _ => small 2 16 40

def forgot : Width → V
  | w1 => small 4 24 48
  | w2 => small 2 16 40
  | w3 => small 1 13 38
  | w4 => small 0 10 36

def narrow : Width → V
  | w1 => small 4 24 48
  | w2 => small 2 14 38
  | w3 => small 1 11 36
  | w4 => small 0 10 36

def wide : Width → V
  | w1 => small 4 24 48
  | w2 => small 2 12 36
  | w3 => small 1 10 35
  | w4 => small 0 8 34

def specialForgot : V := small 1 12 36
def specialNarrow : V := ⟨0,11,36,32,14,40⟩
def specialWide : V := ⟨0,10,34,32,10,36⟩

def merged1 (D : Book) (i j k : Cut) : Bool :=
   let p := line i j false false
   let q := line i j false true
   let r := line i k true false
   let s := line i k true true
   test (alone D.width) (localCost D none (merge (merge p q) (merge r s)))

def merged2 (D : Book) (mode : Option Cut) (target : V) (i j : Cut) : Bool :=
   let g := localCost D mode
   let p := line i j false false
   let q := line i j false true
   let r := line i j true false
   let s := line i j true true
   test target (plus (g (merge p r)) (g (merge q s)))

def verifyBook (D : Book) : Bool :=
  (act3 D (narrow D.width) (wide D.width) &&
    cuts (fun i => cuts (merged2 D none (forgot D.width) i))) &&
    cuts (fun i => cuts (fun j => cuts (merged1 D i j)))

def verifySpecial : Bool :=
  fixed3 .all specialNarrow specialWide &&
  cuts (fun i => cuts (fun j => cuts (fun k => merged2 .all (some k) specialForgot i j)))

structure Tail where
  cut : Cut
  neg : Digit
  pos : Digit
  deriving DecidableEq

structure Tree where
  first : Cut
  left : Cut
  right : Cut
  p : Tail
  q : Tail
  r : Tail
  s : Tail

def single (u : Cell) (h : Tail) : V :=
  plus ((u h.cut false).read h.neg) ((u h.cut true).read h.pos)

def score (T : Tree) : V :=
  plus (plus (single (line T.first T.left false false) T.p)
             (single (line T.first T.left false true) T.q))
       (plus (single (line T.first T.right true false) T.r)
             (single (line T.first T.right true true) T.s))

def twoGroups (p q r s : Tail) : Bool :=
  decide ((q=r ∧ r=s) ∨ (p=r ∧ r=s) ∨ (p=q ∧ q=s) ∨ (p=q ∧ q=r)
            ∨ (p=q ∧ r=s) ∨ (p=r ∧ q=s) ∨ (p=s ∧ q=r))

def holds (W : Width) (p q r s : Tail) : Bool :=
  match W with
  | w1 => decide (p=q ∧ q=r ∧ r=s)
  | w2 => twoGroups p q r s
  | w3 => decide (p=q ∨ p=r ∨ p=s ∨ q=r ∨ q=s ∨ r=s)
  | w4 => true

def approved (B : Book) (t : Tail) : Prop :=
  B.accept t.neg = true ∧ B.accept t.pos = true

instance (B : Book) (t : Tail) : Decidable (approved B t) := by unfold approved; infer_instance

def fits (keep : Bool) (K L : Width) (active : Bool) (B : Book) (T : Tree) : Prop :=
  B ∈ books ∧ B.width = L ∧
  approved B T.p ∧ approved B T.q ∧ approved B T.r ∧ approved B T.s ∧
  holds K T.p T.q T.r T.s = true ∧
  (keep = false → T.left=T.right ∧ T.p=T.r ∧ T.q=T.s) ∧
  (active = false → T.left=T.right ∧ T.p.cut=T.q.cut ∧ T.q.cut=T.r.cut ∧ T.r.cut=T.s.cut)

instance (keep : Bool) (K L : Width) (active : Bool) (B : Book) (T : Tree) :
  Decidable (fits keep K L active B T) := by unfold fits; infer_instance

def regular (keep : Bool) (K L : Width) : V :=
   match K with
   | w1 => alone L
   | w2 => if keep then narrow L else forgot L
   | _ => if keep then wide L else forgot L

def special (keep : Bool) (K : Width) : V :=
   match K with
   | w1 => alone w4
   | w2 => if keep then specialNarrow else specialForgot
   | _ => if keep then specialWide else specialForgot

def bound (keep : Bool) (K L : Width) (active : Bool) : V :=
   if active = false ∧ L=w4 then special keep K else regular keep K L

def candidate (keep : Bool) (K L : Width) (active high : Bool) : V :=
   if active=false ∧ L=w4 ∧ keep=true ∧ K≠w1 then
     if K=w2 then
       if high then small 1 11 36 else small 0 14 40
     else
       if high then small 1 10 34 else small 0 10 36
   else bound keep K L active

end RF4
