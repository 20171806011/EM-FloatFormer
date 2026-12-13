import Perturb
noncomputable section
namespace Recovery

variable {H A O W : Type}


inductive Label (A O : Type)
  | endAt (p : ℝ)
  | ask (p : ℝ) (quote : A → ℝ) (live : A → O → ℝ) (n : A → O → Label A O)

variable [Fintype O] [Fintype A]

def label (h : H) : Tree H A O W → Label A O
  | .endAt r => .endAt (r.p h)
  | .ask r l n => .ask (r.p h) (cap r l n h) (gate r l n h) (fun a o => label h (n a o))

def potential : Label A O → ℝ
  | .endAt _ => 0
  | .ask _ b _ _ => best b

def value : Label A O → Tariff A O → ℝ
  | .endAt _, _ => 0
  | .ask _ b q n, P => best fun a =>
      b a-(∑ o, q a o*(potential (n a o)-value (n a o) (child P a o)))-price P a

def predict (s : Label A O) : ℝ :=
  match s with
  | .endAt d => d
  | .ask d _ _ _ => d

def elective (s : Label A O) (P : Tariff A O) (a : A) : ℝ :=
  match s with
  | .endAt _ => 0
  | .ask _ b q n =>
    max 0 (b a-(∑ o, q a o*(potential (n a o)-value (n a o) (child P a o)))-price P a)

theorem right_forecast (t : Tree H A O W) (h : H) :
    predict (label h t)=(desk t).p h := by cases t <;> rfl

theorem right_potential (t : Tree H A O W) (h : H) :
    potential (label h t)=gain h t free := by
  cases t with
  | endAt r => rfl
  | ask r l n => exact (free_cap r l n h).symm

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

def recover (h : H) (P : Tariff A O) (a : A) :=
  cap r l n h a-(∑ o, gate r l n h a o*(gain h (n a o) free-
    gain h (n a o) (child P a o)))-price P a

theorem alive_credit (h : H) (P : Tariff A O) (a : A) (o : O)
    (g : 0 < cap r l n h a) :
    gate r l n h a o*(gain h (n a o) free-gain h (n a o) (child P a o))=
    l.q h a o*(gain h (n a o) free-gain h (n a o) (child P a o)) := by
  unfold gate
  by_cases v : 0 < gain h (n a o) free
  · rw [ite_eq_left (And.intro g v)]
  have z := le_antisymm (gain_max h (n a o) (child P a o))
    ((le_of_not_gt v).trans (gain_nonneg _ _ _))
  rw [z,sub_self,mul_zero,mul_zero]

theorem live_bid (h : H) (P : Tariff A O) (a : A)
    (g : 0 < cap r l n h a) :
    recover r l n h P a=bid r l n h P a := by
  have f := clip_pos g
  rw [recover,bid,cap,max_eq_right f.le]
  simp only [fun o => alive_credit r l n h P a o g]
  unfold amount
  rw [sub_left_inj,sub_sub,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  have no : child (free : Tariff A O) a o=free := rfl
  rw [no]; ring

theorem clip_recover (h : H) (P : Tariff A O) (a : A) :
    max 0 (recover r l n h P a)=max 0 (bid r l n h P a) := by
  by_cases g : 0 < cap r l n h a
  · rw [live_bid _ _ _ h P a g]
  have u : amount r l n h P a ≤ 0 :=
    ((amount_max _ _ _ h P a).trans (le_max_right _ _)).trans (le_of_not_gt g)
  have v : 0 ≤ price P a := le_max_left _ _
  have e (o : O) : gate r l n h a o=0 := by
    simp [gate,g]
  rw [recover,bid]
  simp only [e,zero_mul,Finset.sum_const_zero,sub_zero]
  rw [max_eq_left ((sub_le_self _ v).trans (le_of_not_gt g)),
      max_eq_left ((sub_le_self _ v).trans u)]

end Recovery

#print axioms Recovery.right_forecast
#print axioms Recovery.right_potential
#print axioms Recovery.alive_credit
#print axioms Recovery.live_bid
#print axioms Recovery.clip_recover
