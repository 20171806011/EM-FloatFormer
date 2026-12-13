import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Gate

structure Game (I A : Type) where
  u : ℝ
  pos : 0 < u
  interior : u < 1/2
  hit : Bool → A → I → Bool
  key : Bool → I → A
  exclusive : ∀ r i h, hit r (key r i) h = true ↔ h=i

structure Quote (A : Type) where
  start : ℝ
  price : Bool → A → ℝ
  first : 0 ≤ start
  fee : ∀ r a, 0 ≤ price r a

inductive Arm (A : Type)
  | stop (d : ℝ)
  | use (a : A) (x y : ℝ)

inductive Plan (A : Type)
  | stop (d : ℝ)
  | buy (f : Bool → Arm A)

-- Reports and posterior means are centered at 1/2.
def brier (p d : ℝ) := (1/2-p)*(1/2+d)^2+(1/2+p)*(1/2-d)^2

def reward (p x y : ℝ) := 1/4 - (brier p x+brier (-p) y)/2

theorem forecast (p x y : ℝ) :
    reward p x y = p*(x-y)-(x^2+y^2)/2 := by unfold reward brier;ring

theorem best_forecast (p x y : ℝ) : reward p x y ≤ p^2 := by
  rw [forecast]
  linarith [sq_nonneg (x-p),sq_nonneg (y+p)]

variable {I A : Type} (G : Game I A) (c : Quote A)
def U := G.u^2

theorem positive : 0 < U G := pow_pos G.pos _
theorem less_quarter : U G < 1/4 := by
  unfold U
  nlinarith [G.pos,G.interior]

def level (r : Bool) (a : A) (i : I) := if G.hit r a i then G.u else 0

def branch (i : I) (r : Bool) : Arm A → ℝ
  | .stop d => -d^2
  | .use a x y => reward (level G r a i) x y-c.price r a

def net (i : I) : Plan A → ℝ
  | .stop d => -d^2
  | .buy f => (branch G c i false (f false)+branch G c i true (f true))/2-c.start

variable [Fintype A]

theorem exists_cheapest (i : I) (r : Bool) :
    ∃ a, G.hit r a i=true ∧ ∀ b, G.hit r b i=true → c.price r a ≤ c.price r b := by
  let T := Finset.univ.filter (fun a => G.hit r a i=true)
  have p : T.Nonempty := ⟨G.key r i,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (G.exclusive r i i).mpr rfl⟩⟩
  obtain ⟨a,b,e⟩ := Finset.exists_min_image T (c.price r) p
  exact ⟨a,(Finset.mem_filter.mp b).2,
    fun j m => e j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)⟩

def sensor (i : I) (r : Bool) := Classical.choose (exists_cheapest G c i r)

def tagFee (i : I) (r : Bool) := c.price r (sensor G c i r)

def V (i : I) (r : Bool) := max 0 (U G-tagFee G c i r)
def W (i : I) := max 0 ((V G c i false+V G c i true)/2-c.start)

theorem informative (i : I) (r : Bool) : G.hit r (sensor G c i r) i=true :=
  (Classical.choose_spec (exists_cheapest G c i r)).1

theorem cheap (i : I) (r : Bool) (b : A) (h : G.hit r b i=true) :
    tagFee G c i r ≤ c.price r b :=
  (Classical.choose_spec (exists_cheapest G c i r)).2 b h

theorem fee_nonneg (i : I) (r : Bool) : 0 ≤ tagFee G c i r := c.fee _ _

theorem V_bounds (i : I) (r : Bool) : 0 ≤ V G c i r ∧ V G c i r ≤ U G :=
  ⟨le_max_left _ _,max_le (positive G).le (sub_le_self _ (fee_nonneg G c i r))⟩

theorem W_bounds (i : I) : 0 ≤ W G c i ∧ W G c i ≤ U G := by
  refine ⟨le_max_left _ _,max_le (positive G).le ?_⟩
  linarith [(V_bounds G c i false).2,(V_bounds G c i true).2,c.first]

theorem branch_opt (i : I) (r : Bool) (f : Arm A) : branch G c i r f ≤ V G c i r := by
  cases f with
  | stop d => rw [branch]; exact (neg_nonpos.mpr (sq_nonneg d)).trans (V_bounds G c i r).1
  | use a x y =>
    rw [branch,level]
    by_cases h : G.hit r a i=true
    · rw [ite_eq_left h]
      apply le_trans _ (le_max_right _ _)
      exact sub_le_sub (best_forecast _ _ _) (cheap G c i r a h)
    rw [ite_eq_right h]
    linarith [best_forecast 0 x y,c.fee r a,(V_bounds G c i r).1]

theorem informed_upper (i : I) (p : Plan A) : net G c i p ≤ W G c i := by
  cases p with
  | stop d => rw [net]; exact (neg_nonpos.mpr (sq_nonneg d)).trans (W_bounds G c i).1
  | buy f =>
    rw [net,W]
    apply le_trans _ (le_max_right _ _)
    linarith [branch_opt G c i false (f false),branch_opt G c i true (f true)]

def pure (ε : ℝ) := ∀ c, ∃ p, ∀ i, W G c i-net G c i p ≤ ε

structure Lottery (A : Type) where
  Ω : Type
  [finite : Fintype Ω]
  w : Ω → ℝ
  p : Ω → Plan A
  nonneg : ∀ j, 0 ≤ w j
  total : ∑ j,w j=1

attribute [instance] Lottery.finite

def expected (L : Lottery A) (i : I) := ∑ j, L.w j*net G c i (L.p j)
def mixed (ε : ℝ) := ∀ c, ∃ L, ∀ i, W G c i - expected G c L i ≤ ε

theorem include_pure {ε : ℝ} (h : pure G ε) : mixed G ε := by
  intro d
  obtain ⟨p,q⟩ := h d
  refine ⟨⟨Unit,fun _ => 1, fun _ => p,fun _ => zero_le_one,by simp⟩,?_⟩
  intro i
  simpa [expected] using q i

theorem immediate : pure G (U G) := by
  intro d
  refine ⟨.stop 0,fun i => ?_⟩
  simpa [net] using (W_bounds G d i).2

end Gate
end

#print axioms Gate.forecast
#print axioms Gate.best_forecast
#print axioms Gate.positive
#print axioms Gate.less_quarter
#print axioms Gate.exists_cheapest
#print axioms Gate.informative
#print axioms Gate.cheap
#print axioms Gate.fee_nonneg
#print axioms Gate.V_bounds
#print axioms Gate.W_bounds
#print axioms Gate.branch_opt
#print axioms Gate.informed_upper
#print axioms Gate.include_pure
#print axioms Gate.immediate
