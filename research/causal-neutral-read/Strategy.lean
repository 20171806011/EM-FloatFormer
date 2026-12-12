import Market

noncomputable section
namespace Gate
variable {I A : Type} [Fintype A] (G : Game I A) (c : Quote A)

def buyAs (i : I) (p : ℝ) (r : Bool) : Arm A :=
  .use (sensor G c i r) (p*G.u) (-(p*G.u))

def ticket (i : I) (r : Bool) : ℝ := if 0 < V G c i r then 1 else 0
def conditional (i : I) (p : ℝ) (r : Bool) : Arm A :=
  if 0 < V G c i r then buyAs G c i p r else .stop 0

def count (i : I) :=
  if 0 < W G c i then (ticket G c i false+ticket G c i true)/2 else 0

def serve (i : I) (p : ℝ) : Plan A :=
  if 0 < W G c i then .buy (conditional G c i p) else .stop 0

theorem cost_identity (i : I) (r : Bool) (h : 0 < V G c i r) :
    V G c i r=U G-tagFee G c i r := by
  unfold V at *
  exact max_eq_right (lt_of_not_ge (fun b => h.not_ge (max_le le_rfl b))).le

theorem W_identity (i : I) (h : 0 < W G c i) :
    W G c i=(V G c i false+V G c i true)/2-c.start := by
  unfold W at *
  exact max_eq_right (lt_of_not_ge (fun b => h.not_ge (max_le le_rfl b))).le

theorem ticket_bound (i : I) (r : Bool) :
    0 ≤ ticket G c i r ∧ ticket G c i r ≤ 1 ∧ V G c i r ≤ U G*ticket G c i r := by
  unfold ticket
  split
  · rw [mul_one]; exact ⟨zero_le_one,le_rfl,(V_bounds G c i r).2⟩
  next h => rw [mul_zero]; exact ⟨le_rfl,zero_le_one,le_of_not_gt h⟩

theorem count_bound (i : I) :
    0 ≤ count G c i ∧ count G c i ≤ 1 ∧ W G c i ≤ U G*count G c i := by
  unfold count
  split
  next h =>
    obtain ⟨a,b,d⟩ := ticket_bound G c i false
    obtain ⟨u,v,w⟩ := ticket_bound G c i true
    rw [W_identity G c i h]
    constructor
    · linarith
    constructor <;>linarith [c.first]
  next h => rw [mul_zero]; exact ⟨le_rfl,zero_le_one,le_of_not_gt h⟩

theorem match_gain (i : I) (r : Bool) (p : ℝ) :
    branch G c i r (buyAs G c i p r)=(2*p-p^2)*U G-tagFee G c i r := by
  rw [buyAs,branch,level,ite_eq_left (informative G c i r),forecast,U,tagFee]
  ring

theorem safe_gain (i h : I) (r : Bool) {p : ℝ} (z : 0 ≤ p) :
    -p^2*U G-tagFee G c i r ≤ branch G c h r (buyAs G c i p r) := by
  rw [buyAs,branch,level,forecast,U,tagFee]
  split
  · linarith [mul_nonneg z (sq_nonneg G.u)]
  exact le_of_eq (by ring)

variable [DecidableEq I]

def bonus (i h : I) (p : ℝ) := (if i=h then 2*p else 0)-(1+p^2)

theorem bonus_bound (i h : I) (r : Bool) {p : ℝ} (z : 0 ≤ p) :
    V G c i r+ticket G c i r*U G*bonus i h p ≤
      branch G c h r (conditional G c i p r) := by
  unfold ticket conditional
  by_cases e : 0 < V G c i r
  · rw [ite_eq_left e,ite_eq_left e,cost_identity G c i r e,bonus]
    by_cases m : i=h
    · subst h;rw [ite_eq_left rfl,match_gain]; exact le_of_eq (by ring)
    rw [ite_eq_right m]
    linarith only [safe_gain G c i h r z]
  rw [ite_eq_right e,ite_eq_right e,branch]
  linarith [le_of_not_gt e]

theorem transfer (i h : I) {p : ℝ} (z : 0 ≤ p) :
    W G c i + count G c i*U G*bonus i h p ≤ net G c h (serve G c i p) := by
  unfold count serve
  by_cases e : 0 < W G c i
  · rw [ite_eq_left e,ite_eq_left e,net,W_identity G c i e]
    linarith only [bonus_bound G c i h true z,bonus_bound G c i h false z]
  rw [ite_eq_right e,ite_eq_right e,net]
  linarith [le_of_not_gt e]

theorem informed_equal (i : I) : net G c i (serve G c i 1)=W G c i := by
  apply le_antisymm (informed_upper G c i _)
  have q := transfer G c i i zero_le_one
  norm_num [bonus] at q
  exact q

end Gate
end

#print axioms Gate.cost_identity
#print axioms Gate.W_identity
#print axioms Gate.ticket_bound
#print axioms Gate.count_bound
#print axioms Gate.match_gain
#print axioms Gate.safe_gain
#print axioms Gate.bonus_bound
#print axioms Gate.transfer
#print axioms Gate.informed_equal
