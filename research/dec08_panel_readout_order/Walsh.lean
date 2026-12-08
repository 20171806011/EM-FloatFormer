import Lean
namespace WalshPanel

inductive Cube : Nat → Type where
  | leaf : Int → Cube 0
  | fork : Cube n → Cube n → Cube (n+1)

def add : Cube n → Cube n → Cube n
  | .leaf a, .leaf b => .leaf (a+b)
  | .fork a b, .fork c d => .fork (add a c) (add b d)

def sub : Cube n → Cube n → Cube n
  | .leaf a, .leaf b => .leaf (a-b)
  | .fork a b, .fork c d => .fork (sub a c) (sub b d)

def smul (c : Int) : Cube n → Cube n
  | .leaf a => .leaf (c*a)
  | .fork a b => .fork (smul c a) (smul c b)

def wf : Cube n → Cube n
  | .leaf a => .leaf a
  | .fork a b => .fork (add (wf a) (wf b)) (sub (wf a) (wf b))

theorem interchange (a b c d : Cube n) :
    add (add a b) (add c d) = add (add a c) (add b d) ∧
    sub (add a b) (add c d) = add (sub a c) (sub b d) ∧
    add (sub a b) (sub c d) = sub (add a c) (add b d) ∧
    sub (sub a b) (sub c d) = sub (sub a c) (sub b d) := by
  induction n with
  | zero =>
      cases a; cases b; cases c; cases d
      simp only [add,sub,Cube.leaf.injEq]
      omega
  | succ n ih =>
      cases a; cases b; cases c; cases d
      simp only [add,sub,Cube.fork.injEq]
      exact ⟨⟨(ih _ _ _ _).1,(ih _ _ _ _).1⟩,
             ⟨((ih _ _ _ _).2.1),(ih _ _ _ _).2.1⟩,
             ⟨(ih _ _ _ _).2.2.1,(ih _ _ _ _).2.2.1⟩,
             ⟨(ih _ _ _ _).2.2.2,(ih _ _ _ _).2.2.2⟩⟩

theorem linear (a b : Cube n) :
    wf (add a b) = add (wf a) (wf b) ∧
    wf (sub a b) = sub (wf a) (wf b) := by
  induction n with
  | zero => cases a; cases b; simp [wf,add,sub]
  | succ n ih =>
      cases a; cases b
      simp only [add,sub,wf,Cube.fork.injEq]
      rw [(ih _ _).1, (ih _ _).1, (ih _ _).2, (ih _ _).2]
      exact ⟨⟨(interchange _ _ _ _).1,(interchange _ _ _ _).2.1⟩,
             ⟨(interchange _ _ _ _).2.2.1,(interchange _ _ _ _).2.2.2⟩⟩

theorem recover (a b : Cube n) (k : Int) :
    add (add (smul k a) (smul k b)) (sub (smul k a) (smul k b)) = smul (k*2) a ∧
    sub (add (smul k a) (smul k b)) (sub (smul k a) (smul k b)) = smul (k*2) b := by
  induction n with
  | zero =>
      cases a; cases b
      simp only [smul,sub,add,Cube.leaf.injEq,Int.mul_comm k 2,Int.mul_assoc]
      omega
  | succ n ih =>
      cases a; cases b
      simp only [smul,sub,add,Cube.fork.injEq]
      exact ⟨⟨(ih _ _).1,(ih _ _).1⟩,⟨(ih _ _).2,(ih _ _).2⟩⟩

theorem involution (a : Cube n) : wf (wf a) = smul (2^n) a := by
  induction n with
  | zero => cases a; simp [wf,smul]
  | succ n ih =>
      cases a
      simp only [wf,smul,Cube.fork.injEq,Int.pow_succ]
      rw [(linear _ _).1,(linear _ _).2, ih _, ih _]
      exact recover _ _ _

theorem missing_same_sign (a b c d t : Int) (h : a = c) (i : b = d) :
    (a+t)-(b+t) = c-d := by omega

theorem missing_opposite (a b t : Int) :
    (a+t)-(b-t) = a-b+2*t := by omega

theorem exact_scalar_width (base lo hi : Int) (h : lo ≤ hi) :
    (base + 2*hi) - (base + 2*lo) = 2*(hi-lo) ∧ 0 ≤ 2*(hi-lo) := by omega

def entry : Cube n → List Bool → Int
  | .leaf a, [] => a
  | .fork a _, false :: w => entry a w
  | .fork _ b, true :: w => entry b w
  | _, _ => 0

def row (a b c d e f g h : Int) : Cube 3 :=
  .fork (.fork (.fork (.leaf a) (.leaf b)) (.fork (.leaf c) (.leaf d)))
        (.fork (.fork (.leaf e) (.leaf f)) (.fork (.leaf g) (.leaf h)))

def evenMixed := row 3 4 4 3 4 3 3 0
def oddMixed  := row 0 7 7 0 7 0 0 3

theorem strict_three :
    let m := wf evenMixed
    let p := wf oddMixed
    (entry m [false,false,false] = 24) ∧
    (entry m [false,false,true] = 4) ∧
    (entry m [false,true,false] = 4) ∧
    (entry m [true,false,false] = 4) ∧
    ([ [false,false,false], [false,false,true], [false,true,false], [false,true,true],
       [true,false,false], [true,false,true], [true,true,false] ].all
       (fun a => entry m a == entry p a) = true) ∧
    (entry evenMixed [true,true,true] - entry evenMixed [false,false,false] = -3) ∧
    (entry oddMixed [true,true,true] - entry oddMixed [false,false,false] = 3) := by decide

def minOf (a : Int) : List Int → Int
  | [] => a
  | x :: xs => min a (minOf x xs)

theorem le_minOf_iff (z a : Int) (xs : List Int) :
    z ≤ minOf a xs ↔ z ≤ a ∧ ∀ x ∈ xs, z ≤ x := by
  induction xs generalizing a with
  | nil => simp [minOf]
  | cons x xs ih =>
    rw [minOf, Int.le_min, ih]
    simp

-- Keep one term in each nonempty parity class explicit.
theorem feasible_interval (a b t : Int) (even odd : List Int) :
    ((∀ x ∈ a :: even, 0 ≤ x+t) ∧ (∀ x ∈ b :: odd, 0 ≤ x-t)) ↔
      -minOf a even ≤ t ∧ t ≤ minOf b odd := by
  have h : -minOf a even ≤ t ↔ -t ≤ minOf a even := by omega
  rw [h, le_minOf_iff (-t), le_minOf_iff t]
  constructor
  · intro c
    rcases c with ⟨hp,hm⟩
    exact ⟨⟨by have k := hp a (by simp); omega,
             by intro x hx; have k := hp x (by simp [hx]); omega⟩,
           ⟨by have k := hm b (by simp); omega,
             by intro x hx; have k := hm x (by simp [hx]); omega⟩⟩
  · rintro ⟨⟨ha,hs⟩,⟨hb,ht⟩⟩
    constructor
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      · omega
      · have k := hs x hx; omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      · omega
      · have k := ht x hx; omega

#print axioms interchange
#print axioms linear
#print axioms recover
#print axioms involution
#print axioms missing_same_sign
#print axioms missing_opposite
#print axioms exact_scalar_width
#print axioms strict_three
#print axioms le_minOf_iff
#print axioms feasible_interval
end WalshPanel
