import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

-- OneRead
noncomputable section
namespace Rare

variable {H O : Type} [Fintype O]


/-- Means and reports are centered at 1/2. -/
structure Read (H O : Type) [Fintype O] where
  q : H → O → ℝ
  prob : ∀ i o, 0 ≤ q i o
  total : ∀ i, ∑ o, q i o=1
  μ : H → O → ℝ
  bounded : ∀ i o, |μ i o| ≤ 1/2
  fair : ∀ i, ∑ o, q i o * μ i o=0
  U : ℝ
  common : ∀ i, ∑ o, q i o * (μ i o)^2=U

inductive Plan (O : Type)
  | stop (d : ℝ)
  | take (f : O → ℝ)

def score (p d : ℝ) := (1/2-p)*(1/2+d)^2+(1/2+p)*(1/2-d)^2

theorem proper (p d : ℝ) : score p d=1/4-p^2+(d-p)^2 := by unfold score; ring

variable (R : Read H O) {S : Finset H} {ε : ℝ}

def radius (i : H) (f : O → ℝ) := ∑ o, R.q i o * (f o-R.μ i o)^2

def loss (i : H) (c : ℝ) : Plan O → ℝ
  | .stop d => score 0 d
  | .take f => c + ∑ o, R.q i o * score (R.μ i o) (f o)

def oracle (c : ℝ) := min (1/4) (1/4-R.U+c)
def regret (i : H) (c : ℝ) (p : Plan O) := loss R i c p-oracle R c

def feasible (S : Finset H) (ε : ℝ) :=
  ∃ f, ∀ h ∈ S, radius R h f ≤ ε

def pure (S : Finset H) (ε : ℝ) :=
  ∀ c : ℝ, 0 ≤ c → ∃ p, ∀ i ∈ S, regret R i c p ≤ ε

theorem radius_nonneg (i : H) (f : O → ℝ) : 0 ≤ radius R i f :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (R.prob _ _) (sq_nonneg _))

theorem value_nonneg (i : H) : 0 ≤ R.U := by
  rw [← R.common i]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (R.prob _ _) (sq_nonneg _))

theorem pay (i : H) (c : ℝ) (f : O → ℝ) :
    loss R i c (.take f)=(1/4-R.U+c)+radius R i f := by
  rw [loss,radius]
  simp only [proper,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [R.common,← Finset.sum_mul,R.total]
  ring

theorem halt (i : H) (c d : ℝ) : loss R i c (.stop d)=1/4+d^2 := by
  rw [loss,proper]; ring

theorem informed (i : H) (c : ℝ) (p : Plan O) : oracle R c ≤ loss R i c p := by
  cases p with
  | stop d => rw [halt]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (sq_nonneg _))
  | take f => rw [pay]; exact (min_le_right _ _).trans (le_add_of_nonneg_right (radius_nonneg ..))

theorem attainment (i : H) (c : ℝ) : ∃ p, loss R i c p=oracle R c := by
  rcases le_total c R.U with e|e
  · refine ⟨.take (R.μ i),?_⟩
    rw [pay,oracle,min_eq_right (by linarith)]
    simp [radius]
  refine ⟨.stop 0,?_⟩
  rw [halt,oracle,min_eq_left (by linarith)]
  norm_num

def asReport : Plan O → O → ℝ
  | .stop _ => fun _ => 0
  | .take f => f

theorem zero_price (i : H) (p : Plan O) : radius R i (asReport p) ≤ regret R i 0 p := by
  have q := value_nonneg R i
  rw [regret,oracle,min_eq_right (by linarith)]
  cases p with
  | stop d =>
    rw [halt,asReport]
    have e : radius R i (fun _ => 0)=R.U := by
      simpa [radius] using R.common i
    rw [e]; linarith [sq_nonneg d]
  | take f =>
    rw [asReport,pay]; linarith

theorem pure_iff : pure R S ε ↔ feasible R S ε := by
  constructor
  · intro p
    obtain ⟨d,v⟩ := p 0 le_rfl
    exact ⟨asReport d,fun h m => (zero_price R h d).trans (v h m)⟩
  rintro ⟨f,r⟩ c _
  rcases le_total c R.U with u|u
  · refine ⟨.take f,?_⟩
    intro h m
    rw [regret,pay,oracle,min_eq_right (by linarith)]
    linarith [r h m]
  refine ⟨.stop 0,?_⟩
  intro h m
  rw [regret,halt,oracle,min_eq_left (by linarith)]
  linarith [radius_nonneg R h f,r h m]

end Rare
end

-- Mixtures
noncomputable section
namespace Rare

variable {H O : Type} [Fintype O]
variable (R : Read H O) {S : Finset H} {ε : ℝ}


structure Mix (O : Type) where
  n : ℕ
  m : Fin n → ℝ
  p : Fin n → Plan O
  nonneg : ∀ j, 0 ≤ m j
  total : ∑ j, m j=1

def lottery (i : H) (c : ℝ) (L : Mix O) := ∑ j, L.m j*regret R i c (L.p j)

def random (S : Finset H) (ε : ℝ) :=
  ∀ c : ℝ, 0 ≤ c → ∃ L, ∀ i ∈ S, lottery R i c L ≤ ε

def bary (L : Mix O) (o : O) := ∑ j, L.m j*asReport (L.p j) o

omit [Fintype O] in
theorem sq_avg (L : Mix O) (o : O) (x : ℝ) :
    (bary L o-x)^2 ≤ ∑ j, L.m j*(asReport (L.p j) o-x)^2 := by
  have e : (∑ j, L.m j*(asReport (L.p j) o-bary L o)^2) =
      (∑ j, L.m j*(asReport (L.p j) o-x)^2) +
      (∑ j, L.m j*asReport (L.p j) o) * (2*x-2*bary L o) +
      (∑ j, L.m j) * ((bary L o)^2-x^2) := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [L.total,← bary] at e
  have y : 0 ≤ ∑ j, L.m j*(asReport (L.p j) o-bary L o)^2 :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (L.nonneg _) (sq_nonneg _))
  linarith

theorem derandomize (L : Mix O) (i : H) : radius R i (bary L) ≤ lottery R i 0 L := by
  have a : radius R i (bary L) ≤ ∑ o, R.q i o * ∑ j, L.m j*(asReport (L.p j) o-R.μ i o)^2 :=
    Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (sq_avg L o (R.μ i o)) (R.prob _ _)
  simp only [Finset.mul_sum] at a
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)] at a
  refine a.trans (Finset.sum_le_sum fun j _ => ?_)
  have y := mul_le_mul_of_nonneg_left (zero_price R i (L.p j)) (L.nonneg j)
  rw [radius,Finset.mul_sum] at y
  convert y using 1
  apply Finset.sum_congr rfl
  intro o _
  ring

theorem purified (u : pure R S ε) : random R S ε := by
  intro c p
  obtain ⟨d,b⟩ := u c p
  refine ⟨⟨1,fun _ => 1,fun _ => d,fun _ => zero_le_one,by simp⟩,?_⟩
  intro i m
  simpa [lottery] using b i m

theorem random_iff : random R S ε ↔ feasible R S ε := by
  constructor
  · intro p
    obtain ⟨d,v⟩ := p 0 le_rfl
    exact ⟨bary d,fun h m => (derandomize R d h).trans (v h m)⟩
  intro u; exact purified R ((pure_iff R).mpr u)

end Rare
end

-- Intervals
noncomputable section
namespace Rare

variable {H O : Type} [Fintype O]
variable (R : Read H O) {S : Finset H} {ε : ℝ}


variable [DecidableEq H]
variable (f : Finset H → O → ℝ)

def gap (i j : H) (o : O) := if i=j then 0 else |f {i,j} o-R.μ i o|

def rad (p : S.Nonempty) (i : H) (o : O) :=
  S.sup' p (fun j => gap R f i j o)

def common (p : S.Nonempty) (o : O) :=
  S.sup' p (fun i => R.μ i o-rad R f p i o)

theorem covered (p : S.Nonempty) {i j : H} (a : i ∈ S) (b : j ∈ S) (o : O) :
    R.μ j o-rad R f p j o ≤ R.μ i o+rad R f p i o := by
  have e : gap R f i j o ≤ rad R f p i o := Finset.le_sup' (fun x => gap R f i x o) b
  have h : gap R f j i o ≤ rad R f p j o := Finset.le_sup' (fun x => gap R f j x o) a
  by_cases y : i=j
  · subst j; rw [gap,ite_eq_left rfl] at e; linarith
  have z : ({i,j} : Finset H)={j,i} := by ext k; simp [or_comm]
  rw [gap,ite_eq_right y,z] at e
  rw [gap,ite_eq_right (Ne.symm y)] at h
  obtain ⟨_,u⟩ := abs_le.mp e
  obtain ⟨v,_⟩ := abs_le.mp h
  linarith

theorem in_interval (p : S.Nonempty) {i : H} (a : i ∈ S) (o : O) :
    |common R f p o - R.μ i o| ≤ rad R f p i o := by
  have g : R.μ i o-rad R f p i o ≤ common R f p o := Finset.le_sup' (fun k => R.μ k o-rad R f p k o) a
  have h : common R f p o ≤ R.μ i o+rad R f p i o :=
    Finset.sup'_le p _ (fun _ b => covered R f p a b o)
  rw [abs_le]; constructor <;> linarith

theorem pointwise (p : S.Nonempty) {i : H} (a : i ∈ S) (o : O) :
    (common R f p o-R.μ i o)^2 ≤ ∑ j ∈ S.erase i, (f {i,j} o-R.μ i o)^2 := by
  obtain ⟨j,m,e⟩ := Finset.exists_mem_eq_sup' p (fun j => gap R f i j o)
  have y := in_interval R f p a o
  rw [rad,e,gap] at y
  by_cases u : i=j
  · rw [ite_eq_left u] at y
    rw [abs_nonpos_iff.mp y]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [ite_eq_right u] at y
  have z := sq_le_sq.mpr y
  exact z.trans (Finset.single_le_sum (f:=fun k => (f {i,k} o-R.μ i o)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨Ne.symm u,m⟩))

theorem row_sum (p : S.Nonempty) {i : H} (a : i ∈ S) :
    radius R i (common R f p) ≤ ∑ j ∈ S.erase i, radius R i (f {i,j}) := by
  unfold radius
  rw [Finset.sum_comm (s:=S.erase i)]
  apply Finset.sum_le_sum
  intro o _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (pointwise R f p a o) (R.prob _ _)

theorem glued (p : S.Nonempty)
    (b : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → feasible R {i,j} ε) :
    feasible R S ((S.card-1 : ℕ)*ε) := by
  classical
  let f : Finset H → O → ℝ := fun V =>
    if z : feasible R V ε then Classical.choose z else fun _ => 0
  refine ⟨common R f p,?_⟩
  intro i a
  have z (j : H) (m : j ∈ S.erase i) : radius R i (f {i,j}) ≤ ε := by
    obtain ⟨u,v⟩ := Finset.mem_erase.mp m
    have g := b i a j v u.symm
    dsimp only [f]
    rw [dite_eq_left g]
    exact Classical.choose_spec g i (by simp)
  apply (row_sum R f p a).trans
  exact (Finset.sum_le_sum z).trans_eq (by rw [Finset.sum_const,Finset.card_erase_of_mem a,nsmul_eq_mul])

end Rare
end

-- Certificate
noncomputable section
namespace Rare

variable {H O : Type} [Fintype O]
variable (R : Read H O) {S : Finset H} {ε : ℝ}


def stationary (S : Finset H) (f : O → ℝ) :=
  ∀ o, ∑ h ∈ S, R.q h o*(f o-R.μ h o)=0

theorem column {f : O → ℝ} (z : stationary R S f) (g : O → ℝ) (o : O) :
    (∑ i ∈ S, R.q i o * (f o-R.μ i o)^2) ≤ ∑ i ∈ S, R.q i o * (g o-R.μ i o)^2 := by
  have e : ∑ i ∈ S, R.q i o * (g o-R.μ i o)^2 =
      (∑ i ∈ S, R.q i o * (f o-R.μ i o)^2) +
      (∑ i ∈ S, R.q i o*(f o-R.μ i o))*(2*(g o-f o)) +
      (∑ i ∈ S, R.q i o)*(g o-f o)^2 := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  rw [e,z o,zero_mul,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg
    (Finset.sum_nonneg (fun _ _ => R.prob _ _)) (sq_nonneg _))

theorem certificate {f : O → ℝ} {V : ℝ} (p : S.Nonempty) (z : stationary R S f)
    (q : ∀ h ∈ S, radius R h f=V) :
    feasible R S ε ↔ V ≤ ε := by
  constructor
  · rintro ⟨g,c⟩
    have e : (∑ h ∈ S, radius R h f) ≤ ∑ h ∈ S, radius R h g := by
      unfold radius
      rw [Finset.sum_comm,Finset.sum_comm (s:=S)]
      exact Finset.sum_le_sum (fun o _ => column R z g o)
    have u := e.trans (Finset.sum_le_sum c)
    rw [Finset.sum_congr rfl q,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at u
    exact le_of_mul_le_mul_left u (by exact_mod_cast Finset.card_pos.mpr p)
  intro h
  exact ⟨f,fun i m => (q i m).trans_le h⟩

theorem exact_price {f : O → ℝ} {V : ℝ} (p : S.Nonempty) (z : stationary R S f)
    (q : ∀ h ∈ S, radius R h f=V) :
    (pure R S ε ↔ V ≤ ε) ∧ (random R S ε ↔ V ≤ ε) := by
  rw [pure_iff,random_iff,certificate R p z q]
  simp

end Rare
end

#print axioms Rare.proper
#print axioms Rare.radius_nonneg
#print axioms Rare.value_nonneg
#print axioms Rare.pay
#print axioms Rare.halt
#print axioms Rare.informed
#print axioms Rare.attainment
#print axioms Rare.zero_price
#print axioms Rare.pure_iff
#print axioms Rare.sq_avg
#print axioms Rare.derandomize
#print axioms Rare.purified
#print axioms Rare.random_iff
#print axioms Rare.covered
#print axioms Rare.in_interval
#print axioms Rare.pointwise
#print axioms Rare.row_sum
#print axioms Rare.glued
#print axioms Rare.column
#print axioms Rare.certificate
#print axioms Rare.exact_price
