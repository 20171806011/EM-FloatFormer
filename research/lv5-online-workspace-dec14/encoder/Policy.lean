import Witness

/-! Two explicit transducers. Random selectors are used only at the final seal. -/
namespace Late
set_option maxHeartbeats 2000000

inductive Axis where
  | A | B | C
deriving DecidableEq

def atBit (i : Axis) (w : V) :=
  match i with
  | .A => w.a
  | .B => w.b
  | .C => w.c

def force (i : Axis) (x : V) : V :=
  match i with
  | .A => ⟨x.b ^^ x.c,x.b,x.c⟩
  | .B => ⟨x.a,x.a ^^ x.c,x.c⟩
  | .C => ⟨x.a,x.b,x.a ^^ x.b⟩

theorem force_even (i : Axis) (x : V) : alternate false (force i x) := by
  rcases x with ⟨a,b,c⟩
  cases i <;> cases a <;> cases b <;> cases c <;> rfl

theorem force_cost (i : Axis) (x f : V) :
    bill x f (force i x) = if parity x then toll (atBit i f) else 0 := by
  rcases x with ⟨a,b,c⟩
  cases i <;> cases a <;> cases b <;> cases c <;>
    simp [bill,force,fee,parity,atBit]

def light (f : V) (i : Axis) := (atBit i f = true ∨ f = ⟨false,false,false⟩)

theorem light_cost (i : Axis) (x f : V) (h : light f i) :
    regret (alternate false) x f (force i x) = 0 := by
  have ht : toll (atBit i f) = low f := by
    unfold light at h
    rcases h with h|h
    · cases i <;> simp [atBit] at h <;> simp [low,atBit,h]
    · subst f; cases i <;> decide
  simp only [regret,force_cost,ht,floorFee,alternate]
  by_cases h1 : parity x <;> simp [h1]

def splitOne (a t : Nat) := decide (t = a+1)
def mixed (a t : Nat) := decide (t = a ∨ t = a+2)

def steer (s d fb fc u : Bool) (j : Axis) :=
  if s then Axis.A
  else if fb && fc then (if u then Axis.B else Axis.C)
  else if fb then Axis.B
  else if fc then Axis.C
  else if d then Axis.A
  else j

theorem steer_light (f : V) (s d u : Bool) (j : Axis)
    (hs : s → f.a) (hd : f.a → s ∨ d) :
    light f (steer s d f.b f.c u j) := by
  rcases f with ⟨a,b,c⟩
  simp only at hs hd
  unfold steer light
  simp only
  cases j <;> grind [atBit]

def pairAnswer (a t : Nat) (b c fb fc u : Bool) (j : Axis) : V :=
  force (steer (splitOne a t) (mixed a t) fb fc u j) ⟨bit a t,b,c⟩

theorem pair_visible {a x t : Nat} (hx : x = a ∨ x = a + 1) :
    (splitOne a t → soft x t) ∧
    (soft x t → splitOne a t ∨ mixed a t) ∧
    (splitOne a t = false → bit a t = bit x t) := by
  simp [splitOne,soft,mixed,bit]; omega

theorem pair_rule {a x t : Nat} (hx : x = a ∨ x = a + 1)
    (b c fb fc u : Bool) (j : Axis) :
    let y := pairAnswer a t b c fb fc u j
    alternate false y ∧ regret (alternate false)
      ⟨bit x t,b,c⟩ ⟨soft x t,fb,fc⟩ y = 0 := by
  obtain ⟨hs,hd,hb⟩ := pair_visible (t:=t) hx
  have light' := steer_light ⟨soft x t,fb,fc⟩ _ _ u j hs hd
  have alg := light_cost _ ⟨bit x t,b,c⟩ _ light'
  refine ⟨force_even _ _,?_⟩
  dsimp only [pairAnswer]
  cases he : splitOne a t
  · rw [hb he]; rw [he] at alg; exact alg
  · rw [he] at alg; exact alg

def active (a g t : Nat) := decide (a ≤ t ∧ t ≤ a+g)

theorem interval_ok {a g x t : Nat} (h : a ≤ x ∧ x < a+g)
    (h0 : active a g t = false) : bit x t = bit a t ∧ soft x t = false := by
  simp [active] at h0
  simp [bit,soft]; omega

def special (u : V) (j : Axis) :=
  if u.a then Axis.A else if u.b then Axis.B else if u.c then Axis.C else j

def frequency (u : V) := on u.a + on u.b + on u.c

def outside (u x f z : V) :=
  (u.a = false → x.a=z.a ∧ f.a=false) ∧
  (u.b = false → x.b=z.b ∧ f.b=false) ∧
  (u.c = false → x.c=z.c ∧ f.c=false)

theorem coarse_rule (x f z u : V) (j : Axis) (hu : frequency u ≤ 1)
    (h : outside u x f z) :
    let y := force (special u j) z
    alternate false y ∧ regret (alternate false) x f y = 0 := by
  have h1 : force (special u j) z = force (special u j) x := by
    rcases u with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> cases j <;>
      simp [outside,frequency,special,force,on] at * <;> grind
  have h2 : light f (special u j) := by
    rcases u with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> cases j <;>
      simp [outside,frequency,special,light,atBit,on] at * <;> cases f <;> grind
  exact ⟨force_even _ _,h1.symm ▸ light_cost _ x f h2⟩

end Late
