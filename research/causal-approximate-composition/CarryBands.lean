import CarryRadii
import CarryAnnouncement

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]

def budgetTests (l r u d : ℝ) : Tests :=
  [(1,u),(l,1-l+d)] ++ if 0 < r then [(1/r,d/r)] else []

theorem clean_budget {l r u d : ℝ} (a : 0 ≤ l) (b : l ≤ 1) (g : r ≤ 1)
    (x : 0 ≤ u) (y : 0 ≤ d) : Clean (budgetTests l r u d) := by
  intro v w
  unfold budgetTests at w
  split at w
  · rename_i p
    have h := (le_div_iff₀ p).mpr (by simpa using g : 1*r ≤ 1)
    have k := div_nonneg y p.le
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at w
    rcases w with rfl|rfl|rfl <;> simp only <;> constructor <;> first | linarith | constructor <;> linarith
  · simp at w
    rcases w with rfl|rfl <;> simp only <;> constructor <;> first | linarith | constructor <;> linarith

theorem met_budget (q p : Law I) (l r u d : ℝ) (h : 0 ≤ r) (k : 0 ≤ d) :
    TestsMet (budgetTests l r u d) q p ↔
      let A := (⟨p,q⟩ : Pair I)
      tv A ≤ u ∧ deficit A l ≤ d ∧ deficit (flipPair A) r ≤ d := by
  let A := (⟨p,q⟩ : Pair I)
  have e : profile A l ≤ 1-l+d ↔ deficit A l ≤ d := by rw [deficit_price]; constructor <;> intro e <;> linarith
  change TestsMet _ q p ↔ profile A 1 ≤ u ∧ _
  rcases eq_or_lt_of_le h with eq|s
  · subst r
    simp only [TestsMet,budgetTests,List.cons_append,List.nil_append,List.forall_mem_cons,
      List.not_mem_nil,not_lt.mpr le_rfl,ite_false,deficit_zero,k,A,← e]
    simp
  · have w : profile A (1/r) ≤ d/r ↔ deficit (flipPair A) r ≤ d := by
      rw [reverse_price _ s,le_div_iff₀ s,mul_comm]
    simp only [TestsMet,budgetTests,s,ite_true,List.cons_append,List.nil_append,List.forall_mem_cons]
    simp [← w,← e,A]


def pricedTests (B : Pair J) (u d : ℝ) :=
  budgetTests (nearest B) (nearest (flipPair B)) u d

theorem priced_clean (B : Pair J) {u d : ℝ} (x : 0 ≤ u) (y : 0 ≤ d) :
    Clean (pricedTests B u d) :=
  clean_budget (near_zero _) (near_below_one _).le (near_below_one _).le x y

theorem priced_sufficient (q p : Law I) (B : Pair J) {u d e : ℝ} (y : 0 ≤ d)
    (cost : tieMass B*u+2*d ≤ e)
    (met : TestsMet (pricedTests B u d) q p) :
    premium (⟨p,q⟩ : Pair I) B ≤ e := by
  let A := (⟨p,q⟩ : Pair I)
  obtain ⟨l,r,s⟩ := (met_budget q p _ _ _ _ (near_zero _) y).mp met
  have z := mul_le_mul_of_nonneg_left l (root_pos B)
  exact (premium_upper A B).trans (by dsimp [A];linarith)

theorem priced_necessary (B : Pair J) :
    ∃ w : ℝ, 0 < w ∧ ∀ (I : Type) [Fintype I] (q p : Law I) (e : ℝ),
      premium (⟨p,q⟩ : Pair I) B ≤ e →
      TestsMet (pricedTests B 1 (e/w)) q p ∧
      tieMass B * tv (⟨p,q⟩ : Pair I) ≤ e := by
  obtain ⟨w,x,y⟩ := premium_sides B
  refine ⟨w,x,fun I _ q p e h => ?_⟩
  let A := (⟨p,q⟩ : Pair I)
  have g := (premium_floor A B).trans h
  have f := mul_nonneg (root_pos B) (tv_nonneg A)
  have l := deficit_nonneg A (nearest B)
  have r := deficit_nonneg (flipPair A) (nearest (flipPair B))
  have j := y _ A
  refine ⟨(met_budget _ _ _ _ _ _ (near_zero _) (div_nonneg (f.trans g) x.le)).mpr
    ⟨tv_le A,?_,?_⟩,g⟩
  all_goals
    apply (le_div_iff₀ x).mpr
    rw [mul_comm]
    dsimp [A] at *
    linarith [mul_nonneg x.le l,mul_nonneg x.le r]

theorem price_open (q p : Law I) (B : Pair J) (z : tieMass B = 0) :
    premium (⟨p,q⟩ : Pair I) B ≤ 0 ↔ TestsMet (pricedTests B 1 0) q p := by
  constructor
  · obtain ⟨w,_,k⟩ := priced_necessary B
    intro e
    simpa using (k _ q p 0 e).1
  · exact priced_sufficient q p B le_rfl (by simp [z])

theorem price_closed [LinearOrder I] {q : Law I} {c : I → ℝ}
    (o : StrictMono c) (full : ∀ i, 0 < q.p i) (B : Pair J) (z : 0 < tieMass B) :
    Feasible q c 0 (fun p => premium (⟨p,q⟩ : Pair I) B ≤ 0) M ↔
      Fintype.card I ≤ Fintype.card M := by
  simp only [Feasible,price_ties _ _ z]
  simpa only [Feasible,after_zero] using no_switch_loss (M := M) o full

theorem price_attained (B : Pair J) (c : Bool → ℝ) (o : c false ≤ c true) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → ∃ G : Channel Bool Bool,
      Safe c 0 pureLaw G ∧
      let q := toss (1/2) (by norm_num) (by norm_num)
      let A := (⟨outputLaw q pureLaw G,q⟩ : Pair Bool)
      tv A = s ∧ premium A B = tieMass B*s := by
  let l := nearest B
  let r := nearest (flipPair B)
  have l0 : 0 ≤ l := near_zero _
  have r0 : 0 ≤ r := near_zero _
  have l1 : l < 1 := near_below_one _
  have r1 : r < 1 := near_below_one _
  refine ⟨min ((1-l)/2) ((1-r)/2),lt_min (by linarith) (by linarith),?_⟩
  intro s d e
  obtain ⟨el,er⟩ := le_min_iff.mp e
  let G : Channel Bool Bool := fun i =>
    if i then pureLaw true else toss (2*s) (by linarith) (by linarith)
  refine ⟨G,?_,?_⟩
  · intro x m y a b
    obtain rfl := (pure_pos _ _).mp a
    cases x <;> cases y <;> simp [G,pureLaw] at b ⊢
    exact o
  intro q A
  have f : A.left.p false = 1/2-s := by
    simp [A,outputLaw,follow,mix,G,q,toss,pureLaw]
    ring
  have t : A.left.p true = 1/2+s := by
    simp [A,outputLaw,follow,mix,G,q,toss,pureLaw]
    ring
  have f' : A.right.p false = 1/2 := by norm_num [A,q,toss]
  have t' : A.right.p true = 1/2 := rfl
  have v : tv A = s := by
    rw [tv,tail,Fintype.sum_bool,f,t,f',t']
    rw [pp_id _ (by linarith),pp_zero _ (by linarith)];ring
  have y : deficit A l = 0 := by
    rw [deficit_iff]
    intro i
    cases i <;> simp only [f,t,f',t'] <;> linarith
  have z : deficit (flipPair A) r = 0 := by
    rw [deficit_iff]
    intro i
    cases i <;> simp only [flipPair,f,t,f',t'] <;> nlinarith
  refine ⟨v,?_⟩
  rw [← v]
  exact le_antisymm ((premium_upper A B).trans (by dsimp [l,r] at y z;rw [y,z];simp)) (premium_floor A B)

end Carry

#print axioms Carry.clean_budget
#print axioms Carry.met_budget
#print axioms Carry.priced_clean
#print axioms Carry.priced_sufficient
#print axioms Carry.priced_necessary
#print axioms Carry.price_open
#print axioms Carry.price_closed
#print axioms Carry.price_attained
