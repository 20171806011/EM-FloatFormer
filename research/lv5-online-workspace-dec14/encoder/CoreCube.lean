import Std

/-! Noisy late thresholds. Cost is posterior excess in quarter units. -/
namespace Late
set_option maxHeartbeats 2000000

structure V where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq, Repr

def parity (x : V) := (x.a ^^ x.b) ^^ x.c

def on (p : Bool) : Nat := if p then 1 else 0

def toll (f : Bool) : Nat := if f then 3 else 4

def fee (x f y : Bool) : Nat := if x == y then 0 else toll f

def bill (x f y : V) : Nat :=
  fee x.a f.a y.a + fee x.b f.b y.b + fee x.c f.c y.c

def low (f : V) : Nat := toll (f.a || f.b || f.c)

abbrev Book := V → Bool

def floorFee (s : Book) (x f : V) : Nat :=
  if s x then 0 else low f

def regret (s : Book) (x f y : V) : Nat :=
  bill x f y - floorFee s x f

def alternate (e : Bool) : Book := fun x => parity x == e

theorem each_toll (f : Bool) : 3 ≤ toll f ∧ toll f ≤ 4 := by
  cases f <;> decide

theorem mismatch {x f y : V} (h : x ≠ y) : low f ≤ bill x f y := by
  have h' : x.a ≠ y.a ∨ x.b ≠ y.b ∨ x.c ≠ y.c := by
    cases x; cases y; grind
  unfold bill fee low toll
  grind

theorem optimal_floor (s : Book) (x f y : V) (hy : s y) :
    floorFee s x f ≤ bill x f y := by
  unfold floorFee
  split
  · omega
  · apply mismatch; grind

theorem split_bill (s : Book) (x f y : V) (hy : s y) :
    bill x f y = floorFee s x f + regret s x f y := by
  have := optimal_floor s x f y hy
  unfold regret; omega

theorem omitted_edge (s : Book) (x y : V) (hy : s y)
    (ho : s x = false) (hf : s ⟨!x.a, x.b, x.c⟩ = false) :
    1 ≤ regret s x ⟨true,false,false⟩ y := by
  have h : x.b ≠ y.b ∨ x.c ≠ y.c := by
    have hx : y ≠ x := by grind
    have hx' : y ≠ ⟨!x.a,x.b,x.c⟩ := by grind
    rcases x with ⟨a,b,c⟩; rcases y with ⟨d,e,f⟩; cases a <;> cases d <;> grind
  simp [regret, bill, floorFee, ho, low, fee, toll]
  grind

theorem represented_miss (s : Book) (x f y : V) (hx : s x) (h : x ≠ y) :
    3 ≤ regret s x f y := by
  have := mismatch (f:=f) h
  have := each_toll (f.a || f.b || f.c)
  unfold low at *
  simp [regret, floorFee, hx]; omega

theorem retained_split (s : Book) (x f z g y : V) (hx : s x) (hz : s z)
    (h : x ≠ z) : 1 ≤ regret s x f y + regret s z g y := by
  by_cases h' : x = y
  · have := represented_miss s z g y hz (by grind)
    omega
  · have := represented_miss s x f y hx h'
    omega

theorem hard_split (s : Book) (x f z g y : V) (hx : s x = false) (hz : s z)
    (ha : x.a ≠ z.a) (hf : f.a = false) (hg : f.b) :
    1 ≤ regret s x f y + regret s z g y := by
  by_cases h' : z = y
  · subst y
    have : fee x.a f.a z.a = 4 := by simp [fee, ha, hf, toll]
    have h1 : floorFee s x f = 3 := by simp [floorFee, hx, low, hg, toll]
    unfold regret bill
    omega
  · have := represented_miss s z g y hz h'
    omega

def k (s : Book) :=
  on (s ⟨false,false,false⟩) + on (s ⟨false,false,true⟩) +
  on (s ⟨false,true,false⟩) + on (s ⟨false,true,true⟩) +
  on (s ⟨true,false,false⟩) + on (s ⟨true,false,true⟩) +
  on (s ⟨true,true,false⟩) + on (s ⟨true,true,true⟩)

def has (s : Book) (x y : V) := s x && s y

def edgeA (s : Book) :=
  has s ⟨false,false,false⟩ ⟨true,false,false⟩ ||
  has s ⟨false,false,true⟩ ⟨true,false,true⟩ ||
  has s ⟨false,true,false⟩ ⟨true,true,false⟩ ||
  has s ⟨false,true,true⟩ ⟨true,true,true⟩

def swapB (x : V) : V := ⟨x.b,x.a,x.c⟩
def swapC (x : V) : V := ⟨x.c,x.b,x.a⟩
def directions (s : Book) := on (edgeA s) +
  on (edgeA (s ∘ swapB)) + on (edgeA (s ∘ swapC))
def misses (s : Book) := fun x => !(s x)

def tab (a b c d e f g h : Bool) : Book
  | ⟨false,false,false⟩ => a
  | ⟨false,false,true⟩ => b
  | ⟨false,true,false⟩ => c
  | ⟨false,true,true⟩ => d
  | ⟨true,false,false⟩ => e
  | ⟨true,false,true⟩ => f
  | ⟨true,true,false⟩ => g
  | ⟨true,true,true⟩ => h

theorem table_rep (s : Book) :
    ∃ a b c d e f g h, s = tab a b c d e f g h := by
  refine ⟨s ⟨false,false,false⟩,s ⟨false,false,true⟩,
          s ⟨false,true,false⟩,s ⟨false,true,true⟩,
          s ⟨true,false,false⟩,s ⟨true,false,true⟩,
          s ⟨true,true,false⟩,s ⟨true,true,true⟩,?_⟩
  funext x
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def isAlt (s : Book) : Bool :=
  let a := s ⟨false,false,false⟩
  (s ⟨false,false,true⟩ == !a) && (s ⟨false,true,false⟩ == !a) &&
  (s ⟨false,true,true⟩ == a) && (s ⟨true,false,false⟩ == !a) &&
  (s ⟨true,false,true⟩ == a) && (s ⟨true,true,false⟩ == a) &&
  (s ⟨true,true,true⟩ == !a)

def diagA (s : Book) : Bool :=
  let a := s ⟨false,false,false⟩
  (s ⟨false,false,true⟩ == !a) && (s ⟨false,true,false⟩ == !a) &&
  (s ⟨false,true,true⟩ == a) && (s ⟨true,false,false⟩ == a) &&
  (s ⟨true,false,true⟩ == !a) && (s ⟨true,true,false⟩ == !a) &&
  (s ⟨true,true,true⟩ == a)

theorem cube_cases (s : Book) (h : k s = 4) :
    isAlt s ∨
    (0 < directions (misses s) ∧
      (2 ≤ directions s ∨
        (edgeA s ∧ diagA s) ∨
        (edgeA (s ∘ swapB) ∧ diagA (s ∘ swapB)) ∨
        (edgeA (s ∘ swapC) ∧ diagA (s ∘ swapC)))) := by
  have htab : ∀ a b c d e f g h : Bool,
    let t := tab a b c d e f g h
    k t = 4 → (isAlt t ∨
    (0 < directions (misses t) ∧
      (2 ≤ directions t ∨
        (edgeA t ∧ diagA t) ∨
        (edgeA (t ∘ swapB) ∧ diagA (t ∘ swapB)) ∨
        (edgeA (t ∘ swapC) ∧ diagA (t ∘ swapC))))) := by
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,h',rfl⟩ := table_rep s
  exact htab a b c d e f g h' h

theorem alt_form (s : Book) (h : isAlt s) :
    s = alternate (!s ⟨false,false,false⟩) := by
  funext x
  rcases x with ⟨a,b,c⟩
  simp [isAlt] at h
  cases a <;> cases b <;> cases c <;> simp [alternate,parity] <;> grind

theorem diag_form (s : Book) (h : diagA s) (x : V) :
    s x = ((x.b ^^ x.c) == !s ⟨false,false,false⟩) := by
  rcases x with ⟨a,b,c⟩
  simp [diagA] at h
  cases a <;> cases b <;> cases c <;> simp <;> grind

theorem edge_form (s : Book) (h : edgeA s) :
    ∃ u v, s ⟨false,u,v⟩ ∧ s ⟨true,u,v⟩ := by
  simp [edgeA,has] at h
  rcases h with ((h|h)|h)|h
  · exact ⟨false,false,h⟩
  · exact ⟨false,true,h⟩
  · exact ⟨true,false,h⟩
  · exact ⟨true,true,h⟩

end Late
