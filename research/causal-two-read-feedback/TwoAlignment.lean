import TwoExperiment

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Swap

variable {M K L : Type}

/-- Readdressing the first receipt and the first answer requires editing
the device. One device cannot generally carry out these edits history by history. -/
def reflected (D : Device M K L) : Device M K L where
  first := D.first
  hand m z := D.hand m (!z)
  second := D.second
  save := D.save
  reply l := (!(D.reply l).1,(D.reply l).2)

theorem sg_neg (z : Bool) : sg (!z)= -sg z := by cases z <;> norm_num [sg]

theorem swap_probe (P : Model) (x : ℝ) (e z : Bool) (b : Probe) :
    P.toll x (!e) z b=P.toll x e (!z) b := by
  rw [Model.toll,Model.toll,sg_neg,sg_neg,mul_neg,neg_mul]

theorem reflected_price (P : Model) (x : ℝ) (e : Bool)
    (D : Device M K L) (m : M) (z y : Bool) :
    price P x (!e) (row (reflected D) m) z y=price P x e (row D m) (!z) y := by
  simp only [price,debit,row,reflected,via,sg_neg,Model.gain,swap_probe]
  ring

theorem reflected_regret (P : Model) (x : ℝ) (e : Bool)
    (D : Device M K L) (m : M) :
    regret P x (!e) (row (reflected D) m)=regret P x e (row D m) := by
  simp only [regret,branchPair,fair,reflected_price,Bool.not_false,Bool.not_true]
  ring

theorem reflected_twice (D : Device M K L) : reflected (reflected D)=D := by
  simp [reflected]

theorem route_split (P : Model) (x : ℝ) (e z : Bool) (b : Probe) :
    P.toll x e z b=P.β*(b.focus-P.shape x)^2+(b.route^2+1)-2*b.route*sg e*sg z := by
  unfold Model.toll
  rw [sub_sq b.route (sg e*sg z),mul_pow,sg_sq,sg_sq]
  ring

def feedbackWork (P : Model) (x : ℝ) (a : Action) (b : Bool → Probe) :=
  fair fun z => fixedValue P x a (b z)

theorem assignment (P : Model) (x : ℝ) (e : Bool) (a : Action) (b : Bool → Probe) :
    regret P x e (truth a b)=feedbackWork P x a b-sg e*((b true).route-(b false).route) := by
  simp only [truth_regret,feedbackWork,fair,fixedValue,route_split,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem shared_before (P : Model) {x : ℝ} (hx : unitPt x) (T : Tree) :
    1≤max (regret P x false T) (regret P x true T) := by
  have hm (z : Bool) : 1≤fixedValue P x T.first (T.branch z) := by
    unfold fixedValue
    linarith only [sq_nonneg (T.first.val-x),sq_nonneg (T.branch z).route,
      mul_nonneg P.weight.le (sq_nonneg ((T.branch z).focus-P.shape x))]
  have h (e : Bool) :
      feedbackWork P x T.first T.branch-sg e*((T.branch true).route-(T.branch false).route)
       ≤regret P x e T := by
    rw [←assignment,truth_regret]
    exact regret_lower P hx e T
  have hf := h false
  have ht := h true
  rw [show sg false= -1 by rfl] at hf
  rw [show sg true=1 by rfl] at ht
  linarith only [hf,ht,show 1≤feedbackWork P x T.first T.branch from le_fair hm,
    le_max_left (regret P x false T) (regret P x true T),
    le_max_right (regret P x false T) (regret P x true T)]

end Swap

section LossLanes

variable {M K L : Type} {P : Model} {x : ℝ} {e : Bool} {T : Tree}

def firstOK (T : Tree) := ∀ z y,(T.leaf z y).1=z

def laneOK (T : Tree) (z : Bool) := ∀ y,T.leaf z y=(z,y)

def fullLane (D : Device M K L) (z : Bool) := ∀ y,∃ l,D.reply l=(z,y)

def expenses (P : Model) (x : ℝ) (e : Bool) (T : Tree) (z : Bool) :=
  P.toll x e z (T.branch z)+fair (surcharge P x e T z)

theorem regret_lanes (P : Model) (x : ℝ) (e : Bool) (T : Tree) :
    regret P x e T=(T.first.val-x)^2+fair (expenses P x e T) := by
  simp only [regret_eq,tax,branchPair,fair,expenses]
  ring

theorem fair_reindex (f : Bool → ℝ) (z : Bool) :
    fair f=(f z+f (!z))/2 := by cases z <;> simp only [fair,Bool.not_false,Bool.not_true]; ring

theorem expenses_faithful (P : Model) (x : ℝ) (e : Bool) {z : Bool} (hl : laneOK T z) :
    expenses P x e T z=P.toll x e z (T.branch z) := by
  unfold laneOK at hl
  simp [expenses,fair,surcharge,hl,lossBit]

theorem expenses_lower (P : Model) (hx : unitPt x) (e : Bool) (T : Tree) (z : Bool) :
    P.toll x e z (T.branch z)≤expenses P x e T z :=
  le_add_of_nonneg_right (le_fair (surcharge_nonneg P hx e T z))

theorem expenses_one (P : Model) (hx : unitPt x) (e : Bool) (T : Tree) (z y : Bool) :
    P.toll x e z (T.branch z)+surcharge P x e T z y/2≤expenses P x e T z := by
  unfold expenses
  rw [fair_reindex _ y]
  linarith only [surcharge_nonneg P hx e T z (!y)]

theorem miss_first (P : Model) (hx : unitPt x) (e : Bool)
    {z y : Bool} (hw : (T.leaf z y).1≠z) :
    63≤expenses P x e T z := by
  have he := expenses_one P hx e T z y
  rw [surcharge,show lossBit z (T.leaf z y).1=1 by simp [lossBit,Ne.symm hw]] at he
  have hg := (gain_range P hx e z (T.branch z)).1
  linarith only [he,(alpha_control hx T.first).1,toll_nonneg P x e z (T.branch z),
    mul_nonneg (show 0≤P.gain x e z (T.branch z) by linarith only [hg])
      (loss_nonneg y (T.leaf z y).2)]

theorem miss_leaf (P : Model) (hx : unitPt x) (e : Bool)
    {z y : Bool} (hw : T.leaf z y≠(z,y)) :
    32≤expenses P x e T z := by
  by_cases hu : (T.leaf z y).1=z
  · have hne : (T.leaf z y).2≠y := fun h => hw (Prod.ext hu h)
    have he := expenses_one P hx e T z y
    rw [surcharge,hu,Model.gain] at he
    simp only [lossBit,ite_true,show (y=(T.leaf z y).2)=False from eq_false (Ne.symm hne),
      ite_false] at he
    linarith only [he]
  linarith only [miss_first P hx e hu]

theorem missing_lane (P : Model) (hx : unitPt x) (e : Bool)
    {D : Device M K L} {z : Bool} (hn : ¬fullLane D z) (m : M) :
    32≤expenses P x e (row D m) z := by
  by_contra! h
  apply hn
  intro y
  refine ⟨D.save (D.hand m z) y,?_⟩
  by_contra he
  exact h.not_ge (miss_leaf P hx e (T:=row D m) (z:=z) (y:=y) he)

end LossLanes

section HardLanes

variable {M K L : Type} {P : Model} {x : ℝ} {e : Bool} {T : Tree} {D : Device M K L}

theorem expense_budget (P : Model) (hx : unitPt x) (e : Bool)
    (T : Tree) (z : Bool) : expenses P x e T z≤2*regret P x e T := by
  rw [regret_lanes,fair_reindex _ z]
  linarith only [expenses_lower P hx e T (!z),toll_nonneg P x e (!z) (T.branch (!z)),
    sq_nonneg (T.first.val-x)]

theorem force_first (hx : unitPt x) (h : regret P x e T<31) : firstOK T := by
  intro z y
  by_contra hw
  linarith only [h,expense_budget P hx e T z,miss_first P hx e hw]

theorem force_truth (hx : unitPt x) (h : regret P x e T<16) : faithful T := by
  intro z y
  by_contra hw
  linarith only [h,expense_budget P hx e T z,miss_leaf P hx e hw]

theorem force_on_one (hx : unitPt x) {z : Bool} {m : M} (hn : ¬fullLane D (!z))
    (h : regret P x e (row D m)<32) : laneOK (row D m) z := by
  intro y
  by_contra hw
  rw [regret_lanes,fair_reindex _ z] at h
  linarith only [h,sq_nonneg ((row D m).first.val-x),miss_leaf P hx e hw,missing_lane P hx e hn m]

theorem missing_fee (P : Model) (hx : unitPt x) (e : Bool)
    {z : Bool} (hn : ¬fullLane D (!z)) (m : M) :
    16+((D.first m).val-x)^2+P.toll x e z (D.second (D.hand m z))/2≤
      regret P x e (row D m) := by
  rw [regret_lanes,fair_reindex _ z]
  change 16+((row D m).first.val-x)^2+P.toll x e z ((row D m).branch z)/2≤_
  linarith only [expenses_lower P hx e (row D m) z,missing_lane P hx e hn m]

theorem first_distinct {m n : M} {z t : Bool} (hm : firstOK (row D m))
    (hn : firstOK (row D n)) (he : D.hand m z=D.hand n t) : z=t :=
  (hm z false).symm.trans ((congrArg (fun j => (via D j false).1) he).trans (hn t false))

theorem not_full [Fintype L] (D : Device M K L) (hL : Fintype.card L<4) :
    ∃ z,¬fullLane D (!z) := by
  by_contra! h
  have hs : Function.Surjective D.reply := by
    rintro ⟨z,y⟩
    simpa only [Bool.not_not] using h (!z) y
  have hc := Fintype.card_le_of_surjective _ hs
  simp only [Answer,Fintype.card_prod,Fintype.card_bool] at hc
  omega

end HardLanes

section ShortAnswers

variable {M K L : Type} {P : Model} {x : ℝ} {e : Bool} {T : Tree} {D : Device M K L}

theorem erase_two (P : Model) (x : ℝ) (e : Bool) {r : Answer}
    (h : ∀ z y,T.leaf z y=r) : regret P x e T=96 := by
  simp only [regret,branchPair,fair,price,debit,h,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem single_output [Subsingleton L] (P : Model) (x : ℝ) (e : Bool)
    (D : Device M K L) (m : M) : regret P x e (row D m)=96 := by
  apply erase_two (r:=D.reply (D.save (D.hand m false) false))
  exact fun _ _ => congrArg D.reply (Subsingleton.elim _ _)

theorem full_blocks [Fintype L] (hL : Fintype.card L=2) {z : Bool} (hf : fullLane D z) :
    ∀ l,(D.reply l).1=z := by
  unfold fullLane at hf
  choose s hs using hf
  have hi : Function.Injective s := by
    intro y t h
    have he := congrArg D.reply h
    rw [hs,hs,Prod.mk.injEq] at he
    exact he.2
  have hb : Function.Bijective s :=
    (Fintype.bijective_iff_injective_and_card s).mpr ⟨hi,by rw [Fintype.card_bool,hL]⟩
  intro l
  obtain ⟨y,rfl⟩ := hb.surjective l
  rw [hs]

theorem no_answer (P : Model) (hx : unitPt x) (e : Bool)
    {z : Bool} (hm : ∀ y, (T.leaf z y).1≠z) : 126≤expenses P x e T z := by
  have hl (y : Bool) : 126≤surcharge P x e T z y := by
    rw [surcharge,show lossBit z (T.leaf z y).1=1 by simp [lossBit,Ne.symm (hm y)]]
    have hg := (gain_range P hx e z (T.branch z)).1
    linarith only [(alpha_control hx T.first).1,
      mul_nonneg (show 0≤P.gain x e z (T.branch z) by linarith only [hg])
        (loss_nonneg y (T.leaf z y).2)]
  exact (le_fair hl).trans (le_add_of_nonneg_left (toll_nonneg _ _ _ _ _))

theorem two_outputs [Fintype L] (hL : Fintype.card L=2)
    (P : Model) (hx : unitPt x) (e : Bool) (D : Device M K L) (m : M) :
    32+((D.first m).val-x)^2≤regret P x e (row D m) := by
  rw [regret_lanes,add_comm]
  apply add_le_add le_rfl
  by_cases h : ∃ z,fullLane D z
  · obtain ⟨z,hf⟩ := h
    have hm : ∀ y,((row D m).leaf (!z) y).1≠ !z := by
      intro y
      exact Bool.not_eq_not.mpr (full_blocks hL hf _)
    rw [fair_reindex _ z]
    linarith only [no_answer P hx e hm,expenses_lower P hx e (row D m) z,
      toll_nonneg P x e z ((row D m).branch z)]
  push Not at h
  exact le_fair fun z => missing_lane P hx e (h z) m

theorem only_first (P : Model) (x : ℝ) (e : Bool) {r : Bool → Bool}
    (h : ∀ z y,T.leaf z y=(z,r z)) : regret P x e T=32+(T.first.val-x)^2 := by
  simp only [regret,branchPair,fair,price,debit,h,alpha,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

end ShortAnswers

section ShortHand

variable {M K L : Type} {P : Model} {x : ℝ} {e : Bool} {T : Tree} {D : Device M K L}

def singleCost (P : Model) (x : ℝ) (b : Probe) :=
  65+P.β*(b.focus-P.shape x)^2+b.route^2

theorem only_second (P : Model) (x : ℝ) (e : Bool) {r : Bool → Bool} {b : Probe}
    (hb : ∀ z,T.branch z=b) (h : ∀ z y,T.leaf z y=(r y,y)) :
    regret P x e T=singleCost P x b := by
  simp only [regret,branchPair,fair,price,debit,h,hb,Model.gain,route_split,singleCost,
    show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem no_hand (P : Model) (hx : unitPt x) (e : Bool) {r : Bool → Answer} {b : Probe}
    (hb : ∀ z,T.branch z=b) (h : ∀ z y,T.leaf z y=r y) :
    singleCost P x b≤regret P x e T := by
  have hs (z y : Bool) : -sg y*sg (r y).2*P.gain x e z b≥ -P.gain x e z b := by
    have hg := (gain_range P hx e z b).1
    rw [neg_mul,sign_cross]
    linarith only [mul_nonneg (loss_nonneg y (r y).2)
      (show 0≤P.gain x e z b by linarith only [hg])]
  have hf (z : Bool) : 96-P.gain x e z b≤
      fair (price P x e T z)+sg z*fair (fun y => sg (r y).1)*alpha x T.first := by
    simp only [fair,price,debit,h,hb]
    linarith only [hs z false,hs z true]
  have h₀ := hf false
  have h₁ := hf true
  rw [show sg false= -1 by rfl] at h₀
  rw [show sg true=1 by rfl] at h₁
  have he : P.gain x e false b+P.gain x e true b=192-2*singleCost P x b := by
    simp only [Model.gain,route_split,singleCost,
      show sg false= -1 by rfl,show sg true=1 by rfl]
    ring
  change singleCost P x b≤(fair (price P x e T false)+fair (price P x e T true))/2
  linarith only [h₀,h₁,he]

theorem single_hand [Subsingleton K] (P : Model) (hx : unitPt x) (e : Bool)
    (D : Device M K L) (m : M) (j : K) :
    singleCost P x (D.second j)≤regret P x e (row D m) :=
  no_hand P hx e (r:=via D j) (fun _ => congrArg D.second (Subsingleton.elim _ _))
    (fun z y => congrArg (fun t => via D t y) (Subsingleton.elim (D.hand m z) j))

end ShortHand

section Protocol

/-- A profile specifies either two active signs or just one, s. -/
structure Profile where
  both : Bool
  s : Bool

def double : Profile := ⟨true,true⟩

def mono (z : Bool) : Profile := ⟨false,z⟩

def Profile.lane (d : Profile) (i : Bool) := if d.both then i else d.s

def Profile.mass (d : Profile) : ℝ := if d.both then 1 else 1/2

def Profile.offset (d : Profile) : ℝ := if d.both then 0 else 16

def compatible {M K L : Type} (D : Device M K L) (d : Profile) :=
  d.both=true ∨ ¬fullLane D (!d.s)

def charge (P : Model) (d : Profile) (x : ℝ) (e : Bool)
    (a : Action) (b : Bool → Probe) :=
  d.offset+(a.val-x)^2+d.mass*fair (fun i => P.toll x e (d.lane i) (b (d.lane i)))

theorem mass_pos (d : Profile) : 0<d.mass ∧ d.mass≤1 ∧ 1≤2*d.mass := by
  unfold Profile.mass
  split <;> norm_num

theorem single_charge (P : Model) (z : Bool) (x : ℝ) (e : Bool)
    (a : Action) (b : Bool → Probe) :
    charge P (mono z) x e a b=16+(a.val-x)^2+P.toll x e z (b z)/2 := by
  simp only [charge,mono,Profile.mass,Profile.offset,Profile.lane,
    Bool.false_eq_true,ite_false,fair]
  ring

theorem double_charge (P : Model) (x : ℝ) (e : Bool)
    (a : Action) (b : Bool → Probe) :
    charge P double x e a b=(a.val-x)^2+fair (fun z => P.toll x e z (b z)) := by
  simp [charge,double,Profile.mass,Profile.offset,Profile.lane]

theorem allowed_charge {M K L : Type} (P : Model) {d : Profile} {x : ℝ}
    (hx : unitPt x) (e : Bool) {D : Device M K L} (hd : compatible D d) (m : M) :
    charge P d x e (D.first m) (row D m).branch≤regret P x e (row D m) := by
  rcases d with ⟨b,z⟩
  cases b
  · rw [show (⟨false,z⟩ : Profile)=mono z by rfl,single_charge]
    exact missing_fee P hx e (hd.resolve_left Bool.false_ne_true) m
  · change charge P double x e (D.first m) (row D m).branch≤_
    rw [double_charge]
    exact regret_lower P hx e (row D m)

theorem muted_expense (P : Model) (x : ℝ) (e : Bool) {T : Tree} {z r : Bool}
    (hs : ∀ y,T.leaf z y=(z,r)) : expenses P x e T z=32 := by
  cases r <;> simp [expenses,surcharge,fair,hs,lossBit,Model.gain]

theorem muted_charge (P : Model) (x : ℝ) (e : Bool) {T : Tree} {z r : Bool}
    (ha : laneOK T z) (hs : ∀ y,T.leaf (!z) y=(!z,r)) :
    regret P x e T=charge P (mono z) x e T.first T.branch := by
  rw [single_charge,regret_lanes,fair_reindex _ z,expenses_faithful P x e ha,
    muted_expense P x e hs]
  ring

end Protocol

section Pairing

variable {M K L : Type} {P : Model} {x x' : ℝ} {e e' : Bool} {D : Device M K L}
    {d : Profile}

def center (x y : ℝ) := (x+y)/2

def splitSq (x y : ℝ) := ((x-y)/2)^2

def bottleneck (P : Model) (d : Profile) (x : ℝ) (e : Bool) (x' : ℝ) (e' : Bool) :=
  d.offset+splitSq x x'+d.mass*(P.β*splitSq (P.shape x) (P.shape x')+lossBit e e')

theorem split_bound (x y w : ℝ) : 2*splitSq x y≤(w-x)^2+(w-y)^2 := by
  unfold splitSq
  nlinarith only [sq_nonneg (2*w-x-y)]

theorem route_bit (e e' z : Bool) :
    splitSq (sg e*sg z) (sg e'*sg z)=lossBit e e' := by
  cases e <;> cases e' <;> cases z <;> norm_num [splitSq,sg,lossBit]

theorem two_tolls (P : Model) (x : ℝ) (e : Bool) (x' : ℝ) (e' z : Bool) (b : Probe) :
    2*(P.β*splitSq (P.shape x) (P.shape x')+lossBit e e')≤
      P.toll x e z b+P.toll x' e' z b := by
  rw [←route_bit e e' z,Model.toll,Model.toll]
  linarith only [mul_le_mul_of_nonneg_left (split_bound (P.shape x) (P.shape x') b.focus)
    P.weight.le,split_bound (sg e*sg z) (sg e'*sg z) b.route]

theorem two_charges (P : Model) (d : Profile) (x : ℝ) (e : Bool) (x' : ℝ)
    (e' : Bool) (a : Action) (b : Bool → Probe) :
    2*bottleneck P d x e x' e'≤charge P d x e a b+charge P d x' e' a b := by
  have hh (i : Bool) := mul_le_mul_of_nonneg_left
    (two_tolls P x e x' e' (d.lane i) (b (d.lane i))) (mass_pos d).1.le
  unfold bottleneck charge fair
  linarith only [split_bound x x' a.val,hh true,hh false]

theorem merged_lower (P : Model) (hx : unitPt x) (e : Bool) (hy : unitPt x') (e' : Bool)
    (hd : compatible D d) (m : M) :
    bottleneck P d x e x' e'≤max (regret P x e (row D m)) (regret P x' e' (row D m)) := by
  have h₁ := (allowed_charge P hx e hd m).trans
    (le_max_left _ (regret P x' e' (row D m)))
  have h₂ := (allowed_charge P hy e' hd m).trans
    (le_max_right (regret P x e (row D m)) _)
  linarith only [h₁,h₂,two_charges P d x e x' e' (D.first m) (row D m).branch]

theorem forget_bound (P : Model) (d : Profile)
    (x : ℝ) (e : Bool) (x' : ℝ) (e' : Bool) :
    d.offset+splitSq x x'+d.mass*lossBit e e'≤bottleneck P d x e x' e' := by
  unfold bottleneck
  have hw := P.weight
  have hm := (mass_pos d).1
  unfold splitSq
  linarith only [mul_nonneg hm.le
    (mul_nonneg hw.le (sq_nonneg ((P.shape x-P.shape x')/2)))]

end Pairing

section Notebook

/-- A compiled second-read line has one first sign, one focus, one route. -/
structure Book (M K : Type) where
  start : M → Action
  put : M → Bool → K
  act : K → Probe
  tag : K → Bool

def readable {M K : Type} (B : Book M K) (m : M) := ∀ z,B.tag (B.put m z)=z

abbrev Final (d : Profile) := {a : Answer // d.both=true ∨ a.1=d.s ∨ a.2=false}

def record (d : Profile) (z y : Bool) : Final d :=
  if h : d.both=true ∨ z=d.s then ⟨(z,y),h.imp_right Or.inl⟩
  else ⟨(z,false),Or.inr (Or.inr rfl)⟩

theorem final_card (d : Profile) : Fintype.card (Final d)=if d.both then 4 else 3 := by
  rcases d with ⟨b,z⟩
  cases b <;> cases z <;> decide

theorem record_double (z y : Bool) : (record double z y).val=(z,y) := by
  simp [record,double]

theorem record_active (z y : Bool) : (record (mono z) z y).val=(z,y) := by
  simp [record,mono]

theorem record_muted (z y : Bool) : (record (mono z) (!z) y).val=(!z,false) := by
  cases z <;> simp [record,mono]

variable {M K L : Type}

def deploy (d : Profile) (B : Book M K) : Device M K (Final d) where
  first := B.start
  hand := B.put
  second := B.act
  save j y := record d (B.tag j) y
  reply := Subtype.val

def extract (D : Device M K L) : Book M K :=
  ⟨D.first,D.hand,D.second,fun j => (via D j false).1⟩

def Book.bill (B : Book M K) (P : Model) (d : Profile) (x : ℝ) (e : Bool) (m : M) :=
  charge P d x e (B.start m) (fun z => B.act (B.put m z))

theorem deploy_leaf (d : Profile) {B : Book M K} {m : M}
    (h : readable B m) (z y : Bool) :
    (row (deploy d B) m).leaf z y=(record d z y).val := by
  unfold readable at h
  simp only [row,deploy,via,h]

theorem deploy_bill (P : Model) (d : Profile) (x : ℝ) (e : Bool)
    {B : Book M K} {m : M} (h : readable B m) :
    regret P x e (row (deploy d B) m)=B.bill P d x e m := by
  rcases d with ⟨b,z⟩
  cases b
  · have h₁ : laneOK (row (deploy (mono z) B) m) z :=
      fun y => (deploy_leaf (mono z) h z y).trans (record_active z y)
    exact muted_charge P x e h₁ fun y =>
      (deploy_leaf (mono z) h (!z) y).trans (record_muted z y)
  · let d : Profile := ⟨true,z⟩
    have h₁ : faithful (row (deploy d B) m) := by
      intro z' y
      rw [deploy_leaf d h z' y]
      simp [record,d]
    rw [trusted P x e h₁]
    simp [tax,row,deploy,Book.bill,charge,Profile.offset,Profile.mass,Profile.lane]

theorem extract_bill (P : Model) {d : Profile} {x : ℝ} {e : Bool}
    (hx : unitPt x) {D : Device M K L} (hd : compatible D d) {m : M}
    (h : regret P x e (row D m)<31) :
    readable (extract D) m ∧ (extract D).bill P d x e m≤regret P x e (row D m) :=
  ⟨fun z => force_first hx h z false,allowed_charge P hx e hd m⟩

end Notebook

section PairController

variable {x y : ℝ}

theorem center_in (hx : unitPt x) (hy : unitPt y) : unitPt (center x y) := by
  unfold unitPt center
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem center_bounded (hx : bounded x) (hy : bounded y) : bounded (center x y) := by
  unfold bounded center
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

def between (P : Model) (hx : unitPt x) (e : Bool) (hy : unitPt y) (f z : Bool) : Probe :=
  ⟨center (P.shape x) (P.shape y),center (sg (polarity e z)) (sg (polarity f z)),
    center_bounded (shape_range P hx) (shape_range P hy),
    center_bounded (sg_bounds _) (sg_bounds _)⟩

def sharing (P : Model) (hx : unitPt x) (e : Bool) (hy : unitPt y) (f : Bool) :
    Book Unit Bool where
  start _ := ⟨center x y,center_in hx hy⟩
  put _ z := z
  tag z := z
  act := between P hx e hy f

theorem center_left (a b : ℝ) : (center a b-a)^2=splitSq a b := by
  unfold center splitSq
  ring

theorem center_right (a b : ℝ) : (center a b-b)^2=splitSq a b := by
  unfold center splitSq
  ring

theorem merged_exact (P : Model) (d : Profile)
    (hx : unitPt x) (e : Bool) (hy : unitPt y) (f : Bool) :
    let Q:=row (deploy d (sharing P hx e hy f)) ()
    regret P x e Q=bottleneck P d x e y f ∧
    regret P y f Q=bottleneck P d x e y f := by
  have hr : readable (sharing P hx e hy f) () := fun _ => rfl
  dsimp only
  rw [deploy_bill P d x e hr,deploy_bill P d y f hr]
  simp only [Book.bill,sharing,charge,Model.toll,between,sg_polarity,center_left,
    center_right,route_bit,fair_const,bottleneck,and_self]

end PairController

end Feedback

#print axioms Feedback.sg_neg
#print axioms Feedback.swap_probe
#print axioms Feedback.reflected_price
#print axioms Feedback.reflected_regret
#print axioms Feedback.reflected_twice
#print axioms Feedback.route_split
#print axioms Feedback.assignment
#print axioms Feedback.shared_before
#print axioms Feedback.regret_lanes
#print axioms Feedback.fair_reindex
#print axioms Feedback.expenses_faithful
#print axioms Feedback.expenses_lower
#print axioms Feedback.expenses_one
#print axioms Feedback.miss_first
#print axioms Feedback.miss_leaf
#print axioms Feedback.missing_lane
#print axioms Feedback.expense_budget
#print axioms Feedback.force_first
#print axioms Feedback.force_truth
#print axioms Feedback.force_on_one
#print axioms Feedback.missing_fee
#print axioms Feedback.first_distinct
#print axioms Feedback.not_full
#print axioms Feedback.erase_two
#print axioms Feedback.single_output
#print axioms Feedback.full_blocks
#print axioms Feedback.no_answer
#print axioms Feedback.two_outputs
#print axioms Feedback.only_first
#print axioms Feedback.only_second
#print axioms Feedback.no_hand
#print axioms Feedback.single_hand
#print axioms Feedback.mass_pos
#print axioms Feedback.single_charge
#print axioms Feedback.double_charge
#print axioms Feedback.allowed_charge
#print axioms Feedback.muted_expense
#print axioms Feedback.muted_charge
#print axioms Feedback.split_bound
#print axioms Feedback.route_bit
#print axioms Feedback.two_tolls
#print axioms Feedback.two_charges
#print axioms Feedback.merged_lower
#print axioms Feedback.forget_bound
#print axioms Feedback.final_card
#print axioms Feedback.record_double
#print axioms Feedback.record_active
#print axioms Feedback.record_muted
#print axioms Feedback.deploy_leaf
#print axioms Feedback.deploy_bill
#print axioms Feedback.extract_bill
#print axioms Feedback.center_in
#print axioms Feedback.center_bounded
#print axioms Feedback.center_left
#print axioms Feedback.center_right
#print axioms Feedback.merged_exact
