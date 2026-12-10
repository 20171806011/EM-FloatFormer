import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DAGMarginal

theorem prereqMonotone {V : Type*} {required present holding : Set V}
    (hle : required ⊆ present) : required ⊆ present ∪ holding :=
  fun _ h => Or.inl (hle h)

/-- A distinct toggle commutes with keeping a single Boolean register alive. -/
theorem keepCommutes {V : Type*} [DecidableEq V] (b : V → Bool) (w v : V) (h : w ≠ v) :
    (fun k => if k = v then true else if k = w then !(b k) else b k)
    = (fun k => if k = w then !(if k = v then true else b k)
                else if k = v then true else b k) := by
  funext k
  by_cases hk : k = w
  · subst k
    simp [h]
  · simp [hk]

theorem oneLifetimeInterval {a b childOn childOff goal : ℕ}
    (st : a ≤ childOn) (en : childOff ≤ b)
    (before : childOn ≤ goal) (after : goal ≤ childOff) :
    a ≤ goal ∧ goal ≤ b :=
  ⟨st.trans before,after.trans en⟩

theorem inversePair (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    4/(x+y) ≤ 1/x+1/y := by
  have hs : 0<x+y := add_pos hx hy
  have h : 0 ≤ (x-y)^2 / (x*y*(x+y)) := by positivity
  have hid : 1/x+1/y-4/(x+y) = (x-y)^2 / (x*y*(x+y)) := by
    field_simp [hx.ne',hy.ne',hs.ne']
    ring
  linarith

theorem scalarGain (d : ℝ) (hd : 0<d) :
    2*Real.sqrt 10 ≤ 4/d + (5/2)*d := by
  have hq := Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
  have h := sq_nonneg ((Real.sqrt 10)*d-4)
  have hf : 2*Real.sqrt 10*d ≤ 4 + ((5/2:ℝ)*d)*d := by
    nlinarith [show ((Real.sqrt 10)*d)^2=10*d^2 by rw [mul_pow,hq]]
  calc
    2*Real.sqrt 10 ≤ (4 + ((5/2:ℝ)*d)*d)/d := (le_div_iff₀ hd).2 hf
    _ = 4/d + (5/2)*d := by field_simp

theorem deletionSavings (x y m₁ m₂ rest D : ℝ) (hx : 0<x) (hy : 0<y)
    (hm₁ : (3/2:ℝ)≤m₁) (hm₂ : (3/2:ℝ)≤m₂) (hrest : rest+x+y<D) :
    2*Real.sqrt 10-D < (1/x+m₁*x)+(1/y+m₂*y)-rest := by
  have hp := inversePair x y hx hy
  have hg := scalarGain (x+y) (add_pos hx hy)
  have ha := mul_le_mul_of_nonneg_right hm₁ hx.le
  have hb := mul_le_mul_of_nonneg_right hm₂ hy.le
  linarith

theorem deadlineStrict (D gain : ℝ) (hd : D ≤ 2*Real.sqrt 10)
    (hg : 2*Real.sqrt 10-D < gain) : 0 < gain := by linarith

def valid (parents : List Nat) (cap : Nat) (s i : Nat) : Bool :=
  let p := parents[i]!
  let t := Nat.xor s (2^i)
  ((Nat.land s p) == p) && ((List.range parents.length).countP fun k => t.testBit k) ≤ cap

def steps (ps : List Nat) (cap : Nat) (s : Nat) (p : List Nat) : Bool :=
  match p with
  | [] => s == 2^(ps.length-1)
  | i::tail => i<ps.length && valid ps cap s i && steps ps cap (Nat.xor s (2^i)) tail

def tiny : List Nat := [0,1,3,4,8,24]
def four : List Nat := [0, 1, 2, 1, 0, 3, 4, 5, 4, 3, 0, 1, 2, 1, 0]
def five : List Nat := [0, 1, 2, 1, 3, 4, 5, 4, 3, 1, 2, 1, 0]
def six : List Nat := [0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0]

theorem routes : steps tiny 4 0 four = true ∧ steps tiny 5 0 five = true ∧
    steps tiny 6 0 six = true := by decide

theorem smallGainGap {a b c : ℤ}
    (ha : a ≤45152468041620) (hb : 42414214609941≤b) (hc : c≤37987176035716) :
    (1000000000000:ℤ) < 2*b-a-c := by omega

theorem bigGainRatio {a b c : ℤ}
    (ha : a ≤96853289977184) (hb : 95827794198439≤b) (hc : c≤88916132454680) :
    6*(a-b) < b-c := by omega

inductive WalkCost {V : Type*} (edge : V → V → ℤ → Prop) : V → V → ℤ → Prop
  | refl (s) : WalkCost edge s s 0
  | extend {u v w x y} : WalkCost edge u v x → edge v w y → WalkCost edge u w (x+y)

theorem bellmanPotential {V : Type*} {edge : V → V → ℤ → Prop} (potential : V → ℤ)
    (hm : ∀ {v w y}, edge v w y → potential w≤potential v+y)
    {s t e} (h : WalkCost edge s t e) : potential t ≤ potential s+e := by
  induction h with
  | refl => simp
  | extend hp he ih => linarith [hm he]

end DAGMarginal
#print axioms DAGMarginal.prereqMonotone
#print axioms DAGMarginal.keepCommutes
#print axioms DAGMarginal.oneLifetimeInterval
#print axioms DAGMarginal.inversePair
#print axioms DAGMarginal.scalarGain
#print axioms DAGMarginal.deletionSavings
#print axioms DAGMarginal.deadlineStrict
#print axioms DAGMarginal.routes
#print axioms DAGMarginal.smallGainGap
#print axioms DAGMarginal.bigGainRatio
#print axioms DAGMarginal.bellmanPotential
