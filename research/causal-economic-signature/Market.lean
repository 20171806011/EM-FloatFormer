import Peak
noncomputable section
namespace Recovery

variable {H A O W : Type}

structure Desk (H W : Type) where
  p : H → ℝ
  lo : ∀ h, 0 ≤ p h
  hi : ∀ h, p h ≤ 1
  valid : H → W → Prop
  possible : ∀ h, ∃ w, valid h w

structure Law (H A O : Type) [Fintype O] where
  q : H → A → O → ℝ
  pos : ∀ h a o, 0 < q h a o
  total : ∀ h a, ∑ o, q h a o=1

inductive Tree (H A O W : Type) [Fintype O]
  | endAt (r : Desk H W)
  | ask (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

abbrev Script (A O B : Type) := List (A × O) → B
abbrev Tariff (A O : Type) := Script A O (A → ℝ)

def child {B : Type} (P : Script A O B) (a : A) (o : O) : Script A O B :=
  fun w => P ((a,o)::w)
def stitch {B : Type} (root : B) (Q : A → O → Script A O B) : Script A O B
  | [] => root
  | (a,o)::w => Q a o w

def price (P : Tariff A O) (a : A) := max 0 (P [] a)
def free : Tariff A O := fun _ _ => 0
def top (t : ℝ) : Tariff A O := stitch (fun _ => t) (fun _ _ => free)

theorem price_free (a : A) : price (free (O:=O)) a=0 := by simp [price,free]
theorem price_top {t : ℝ} (p : 0 ≤ t) (a : A) : price (top (O:=O) t) a=t := max_eq_right p

theorem below {B : Type} (f : B) (Q : A → O → Script A O B) (a : A) (o : O) :
    child (stitch f Q) a o=Q a o := rfl

def brier (p d : ℝ) := (1-p)*d^2+p*(1-d)^2
def risk (r : Desk H W) (h : H) := r.p h*(1-r.p h)

theorem floor_score (r : Desk H W) (h : H) (d : ℝ) :
    brier (r.p h) d=risk r h+(d-r.p h)^2 := by unfold brier risk; ring

theorem strict_score (r : Desk H W) (h : H) (d : ℝ) :
    brier (r.p h) d=risk r h ↔ d=r.p h := by
  rw [floor_score,add_eq_left,sq_eq_zero_iff,sub_eq_zero]

theorem risk_pos (r : Desk H W) (h : H) : 0 ≤ risk r h :=
  mul_nonneg (r.lo h) (sub_nonneg.mpr (r.hi h))

theorem risk_small (r : Desk H W) (h : H) : risk r h < 1 := by
  unfold risk
  nlinarith [sq_nonneg (r.p h-1/2)]

variable [Fintype O]

def desk : Tree H A O W → Desk H W
  | .endAt r => r
  | .ask r _ _ => r

theorem prob_le (l : Law H A O) (h : H) (a : A) (o : O) : l.q h a o ≤ 1 :=
  (Finset.single_le_sum (f:=l.q h a) (fun t _ => (l.pos h a t).le)
    (Finset.mem_univ o)).trans_eq (l.total h a)

variable [Fintype A]

def gain (h : H) : Tree H A O W → Tariff A O → ℝ
  | .endAt _, _ => 0
  | .ask r l n, P => best fun a =>
      risk r h - (∑ o, l.q h a o * (risk (desk (n a o)) h -
        gain h (n a o) (child P a o))) - price P a

def amount (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (h : H) (P : Tariff A O) (a : A) :=
  risk r h - ∑ o, l.q h a o * (risk (desk (n a o)) h - gain h (n a o) (child P a o))

def bid (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (h : H) (P : Tariff A O) (a : A) :=
  amount r l n h P a-price P a

def opt (h : H) (t : Tree H A O W) (P : Tariff A O) :=
  risk (desk t) h - gain h t P

theorem bellman (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)
    (h : H) (P : Tariff A O) : gain h (.ask r l n) P = best (bid r l n h P) := rfl

end Recovery

#print axioms Recovery.price_free
#print axioms Recovery.price_top
#print axioms Recovery.below
#print axioms Recovery.floor_score
#print axioms Recovery.strict_score
#print axioms Recovery.risk_pos
#print axioms Recovery.risk_small
#print axioms Recovery.prob_le
#print axioms Recovery.bellman
