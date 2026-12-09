import Std
namespace CompositionDepth

def digit (b : Bool) : Nat := if b then 1 else 0

def addr : List Bool → Nat
  | [] => 0
  | b::bs => digit b+2*addr bs

theorem digit_le (b : Bool) : digit b≤1 := by cases b <;> decide

theorem address_bound (w : List Bool) : addr w<2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    have h := digit_le b
    simp only [addr,List.length_cons,Nat.pow_succ]
    omega

theorem realize_address (d n : Nat) (h : n<2^d) :
    ∃ w : List Bool, w.length=d ∧ addr w=n := by
  induction d generalizing n with
  | zero =>
    have hn : n=0 := by simpa using h
    subst n
    exact ⟨[],rfl,rfl⟩
  | succ d ih =>
    have h' : n/2<2^d := by rw [Nat.pow_succ] at h; omega
    obtain ⟨w,hw,ha⟩ := ih _ h'
    have v : digit (n%2==1) = n%2 := by
      by_cases hn : n%2=1
      · simp [hn,digit]
      · have e : n%2=0 := by omega
        simp [e,digit]
    refine ⟨(n%2==1)::w, by simp [hw], ?_⟩
    simp only [addr,v,ha]
    omega

def pull (m : Nat) : List Bool → Nat → Nat
  | [], k => k
  | b::bs,k => (2*pull m bs k+digit b)%m

theorem reduce_inner_mod (m z b : Nat) : (2*(z%m)+b)%m = (2*z+b)%m := by
  rw [Nat.add_mod (2*(z%m)) b m, Nat.mul_mod 2 (z%m) m,
      Nat.mod_mod, ← Nat.mul_mod 2 z m, ← Nat.add_mod (2*z) b m]

theorem pull_at_zero (m : Nat) (w : List Bool) : pull m w 0=addr w%m := by
  induction w with
  | nil => simp [pull,addr]
  | cons b bs ih =>
    simp only [pull,addr,ih]
    rw [reduce_inner_mod,Nat.add_comm]

theorem reach_small (m d n : Nat) (h : n<2^d) (hm : n<m) :
    ∃ w : List Bool, w.length=d ∧ pull m w 0=n := by
  obtain ⟨w,l,a⟩ := realize_address d n h
  exact ⟨w,l,by rw [pull_at_zero,a,Nat.mod_eq_of_lt hm]⟩

def route (m : Nat) (b : Bool) (x : Nat → Int) (k : Nat) : Int :=
  x ((2*k+digit b)%m)

def run {X : Type} (op : Bool→X→X) : List Bool→X→X
  | [], x => x
  | b::bs,x => run op bs (op b x)

theorem emitted_coordinate (m : Nat) (w : List Bool) (x : Nat→Int) (k : Nat) :
    run (route m) w x k = x (pull m w k) := by
  induction w generalizing x k with
  | nil => rfl
  | cons b bs ih => simp only [run,ih,route,pull]

theorem odd_has_inverse (m : Nat) (hm : m%2=1) (hn : 1<m) :
    (2*(m/2+1))%m = 1 := by
  rw [show 2*(m/2+1)=1+m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hn]

theorem disjoint_fixed_tolerance (A e y : Int) (he : e<A) :
    ¬ (A-e≤y ∧ y≤A+e ∧ -A-e≤y ∧ y≤-A+e) := by omega

theorem closure_propagates {X C : Type} (op : Bool→X→X) (c : X→C)
    (stable : ∀ a x y, c x=c y → c (op a x)=c (op a y))
    (w : List Bool) (x y : X) (same : c x=c y) :
    c (run op w x)=c (run op w y) := by
  induction w generalizing x y with
  | nil => exact same
  | cons b bs ih => exact ih _ _ (stable b x y same)

/-- Equality of exact terminal vocabulary on all words of length at most d. -/
def depthEq {X Y : Type} (op : Bool→X→X) (f : X→Y) : Nat→X→X→Prop
  | 0, x,y => f x=f y
  | d+1, x,y => f x=f y ∧ ∀ b, depthEq op f d (op b x) (op b y)

/-- If one refinement step does not split a class, no later step can split it. -/
theorem no_new_split {X Y : Type} (op : Bool→X→X) (f : X→Y) (d : Nat)
    (h : ∀ x y, depthEq op f d x y ↔ depthEq op f (d+1) x y) :
    ∀ k x y, depthEq op f (d+k) x y ↔ depthEq op f (d+k+1) x y := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro x y
    constructor
    · intro q
      exact ⟨q.1,fun b => (ih _ _).mp (q.2 b)⟩
    · intro q
      exact ⟨q.1,fun b => (ih _ _).mpr (q.2 b)⟩

theorem nonexpansive_words {X : Type} (op : Bool→X→X) (dist : X→X→Nat)
    (small : ∀ b x y, dist (op b x) (op b y)≤dist x y)
    (w : List Bool) (x y : X) :
    dist (run op w x) (run op w y)≤dist x y := by
  induction w generalizing x y with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.le_trans (ih _ _) (small b x y)

#print axioms no_new_split
#print axioms nonexpansive_words

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap (fun w => [false::w,true::w])

def orbitSize (m d : Nat) :=
  (((words d).map (fun w => pull m w 0)).eraseDups).length

theorem nine_mode_depths : (List.range 6).map (orbitSize 9) = [1,2,4,8,9,9] := by decide

#print axioms digit_le
#print axioms address_bound
#print axioms realize_address
#print axioms reduce_inner_mod
#print axioms pull_at_zero
#print axioms reach_small
#print axioms emitted_coordinate
#print axioms odd_has_inverse
#print axioms disjoint_fixed_tolerance
#print axioms closure_propagates
#print axioms nine_mode_depths
end CompositionDepth
