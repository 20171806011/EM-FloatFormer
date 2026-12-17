import Std

/-! Five-cycle storage inequalities in INTEGER units. These characterize the
    prefix inventory program at every width, not only a limiting rate. -/
namespace Receipt
set_option maxHeartbeats 3000000

structure Stock where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def turn (x : Stock) : Stock := ⟨x.b,x.c,x.d,x.e,x.a⟩
def mass (x : Stock) := x.a+x.b+x.c+x.d+x.e
def cost (x y : Stock) := (y.a-x.a)+(y.b-x.b)+(y.c-x.c)+(y.d-x.d)+(y.e-x.e)

def OK (B M : Nat) (x : Stock) : Prop :=
  mass x ≤ M ∧ x.a ≤ B ∧ x.b ≤ B ∧ x.c ≤ B ∧ x.d ≤ B ∧ x.e ≤ B

def around (P : Stock → Prop) (x : Stock) : Prop :=
  P x ∧ P (turn x) ∧ P (turn (turn x)) ∧ P (turn (turn (turn x))) ∧
  P (turn (turn (turn (turn x))))

def edge (B : Nat) (P : Stock → Prop) (x : Stock) : Prop :=
  ∃ y, y.a = B ∧ y.b = B ∧ cost x y ≤ B ∧ P y

def Fit (B M : Nat) : Nat → Stock → Prop
  | 0, x => OK B M x
  | t+1, x => OK B M x ∧ around (edge B (Fit B M t)) x

variable {B M t : Nat} {x : Stock}

theorem fit_ok (h : Fit B M t x) : OK B M x := by
  cases t with
  | zero => exact h
  | succ t => exact h.1

theorem around_map {P Q : Stock → Prop} (h : around P x)
    (imp : ∀ z, P z → Q z) : around Q x :=
  ⟨imp _ h.1,imp _ h.2.1,imp _ h.2.2.1,imp _ h.2.2.2.1,imp _ h.2.2.2.2⟩

theorem need_pair {P : Stock → Prop} (h : edge B P x) : B ≤ x.a+x.b := by
  obtain ⟨y,ha,hb,hc,_⟩ := h
  unfold cost at hc
  omega

theorem pairs_all (h : Fit B M (t+1) x) : around (fun u => B ≤ u.a+u.b) x :=
  around_map h.2 (fun _ he => need_pair he)

theorem one_lower (h : Fit B M (t+1) x) : 5*B ≤ 2*M := by
  have hp := pairs_all h
  have hm := h.1.1
  simp only [around,turn] at hp
  unfold mass at hm
  omega

theorem reserves (h : Fit B M (t+1) x) (ha : x.a=B) (hb : x.b=B) :
    4*B ≤ M+x.d ∧ x.c+3*B ≤ M ∧ x.e+3*B ≤ M := by
  have hp := pairs_all h
  have hm := h.1.1
  simp only [around,turn] at hp
  unfold mass at hm
  omega

theorem need_triplet (h : edge B (Fit B M (t+1)) x) : 5*B ≤ M+x.a+x.b+x.d := by
  obtain ⟨y,ha,hb,hc,hy⟩ := h
  have hr := reserves hy ha hb
  unfold cost at hc
  omega

theorem two_lower (h : Fit B M (t+2) x) : 25*B ≤ 8*M := by
  have hp : around (fun u => 5*B ≤ M+u.a+u.b+u.d) x :=
    around_map h.2 (fun _ he => need_triplet he)
  have hm := h.1.1
  simp only [around,turn] at hp
  unfold mass at hm
  omega

theorem stable_lower (h : Fit B M (t+3) x) : 10*B ≤ 3*M := by
  obtain ⟨y,ha,hb,_,hy⟩ := h.2.1
  have hr := reserves hy ha hb
  have hs := need_triplet hy.2.2.1
  simp only [turn] at hs
  omega

def onlyPair (B : Nat) : Stock := ⟨B,B,0,0,0⟩

theorem last_turn (hm : 2*B ≤ M) (h : B ≤ x.a+x.b) :
    edge B (Fit B M 0) x := by
  refine ⟨onlyPair B,rfl,rfl,?_,?_⟩
  · simp only [cost,onlyPair]
    omega
  · simp only [Fit,OK,mass,onlyPair]
    omega

theorem one_realize (h : OK B M x) (hp : around (fun y => B ≤ y.a+y.b) x)
    (hm : 2*B ≤ M) : Fit B M 1 x :=
  ⟨h,around_map hp (fun _ hi => last_turn hm hi)⟩

def once (B : Nat) : Stock :=
  ⟨(B+1)/2,B/2,(B+1)/2,B/2,(B+1)/2⟩

theorem one_upper (h : 5*B ≤ 2*M) : Fit B M 1 (once B) := by
  apply one_realize
  · simp only [OK,mass,once]
    omega
  · simp only [around,once,turn]
    omega
  · omega

def key (B b : Nat) : Stock := ⟨B,B,b,B-b,b⟩
def steady (B : Nat) := key B ((B+2)/3)

theorem steady_ok (h : 10*B ≤ 3*M) : OK B M (steady B) := by
  simp only [OK,mass,steady,key]
  omega

theorem self_move (h : Fit B M t (steady B)) :
    around (edge B (Fit B M t)) (steady B) := by
  unfold around
  refine ⟨⟨steady B,rfl,rfl,?_,h⟩,⟨steady B,rfl,rfl,?_,h⟩,
          ⟨steady B,rfl,rfl,?_,h⟩,⟨steady B,rfl,rfl,?_,h⟩,⟨steady B,rfl,rfl,?_,h⟩⟩ <;>
    simp only [cost,turn,steady,key] <;> omega

theorem stable_upper (h : 10*B ≤ 3*M) (t : Nat) : Fit B M t (steady B) := by
  induction t with
  | zero => exact steady_ok h
  | succ t ih => exact ⟨steady_ok h,self_move ih⟩

def diagonal (q : Nat) : Stock :=
  ⟨q/5,4*q/5-3*q/5,2*q/5-q/5,q-4*q/5,3*q/5-2*q/5⟩

def twoStart (B : Nat) := diagonal (3*B + (B+7)/8)
def twoNext (B : Nat) := key B ((B+7)/8)

theorem two_start_ok (h : 25*B ≤ 8*M) : OK B M (twoStart B) := by
  simp only [OK,mass,twoStart,diagonal]
  omega

theorem two_next_ok (h : 25*B ≤ 8*M) : Fit B M 1 (twoNext B) := by
  apply one_realize
  · simp only [OK,mass,twoNext,key]
    omega
  · simp only [around,turn,twoNext,key]
    omega
  · omega

def gate (B : Nat) (x : Stock) : Prop :=
  x.a ≤ B ∧ x.b ≤ B ∧ B ≤ x.a+x.b ∧
  2*B ≤ x.a+x.b+x.d+(B+7)/8 ∧ (B+7)/8 ≤ x.c ∧ (B+7)/8 ≤ x.e

theorem via_gate (h : gate B x) : cost x (twoNext B) ≤ B := by
  simp only [gate] at h
  simp only [cost,twoNext,key]
  omega

theorem two_gates (hb : 2 ≤ B) : around (gate B) (twoStart B) := by
  simp only [around,gate,turn,twoStart,diagonal]
  repeat' apply And.intro
  all_goals omega

theorem two_upper (h : 25*B ≤ 8*M) : ∃ z, Fit B M 2 z := by
  by_cases hb : 2 ≤ B
  · refine ⟨twoStart B,two_start_ok h,?_⟩
    exact around_map (two_gates hb) (fun _ hg =>
      ⟨twoNext B,rfl,rfl,via_gate hg,two_next_ok h⟩)
  · exact ⟨steady B,stable_upper (by omega) 2⟩

theorem cycle_frontier (B M : Nat) :
    ((∃ x, Fit B M 1 x) ↔ 5*B ≤ 2*M) ∧
    ((∃ x, Fit B M 2 x) ↔ 25*B ≤ 8*M) ∧
    (∀ t, (∃ x, Fit B M (t+3) x) ↔ 10*B ≤ 3*M) := by
  refine ⟨⟨?_,fun h => ⟨_,one_upper h⟩⟩,⟨?_,two_upper⟩,?_⟩
  · rintro ⟨x,hx⟩
    exact one_lower (t:=0) hx
  · rintro ⟨x,hx⟩
    exact two_lower (t:=0) hx
  · intro t
    constructor
    · rintro ⟨x,hx⟩
      exact stable_lower hx
    · exact fun h => ⟨_,stable_upper h _⟩

end Receipt
