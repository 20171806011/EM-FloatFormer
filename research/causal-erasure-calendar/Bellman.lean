import Branches
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {X A J : Type} {E : Arena X A J} {p q : Choice X A}
variable {s i n T R : ℕ} {U : Supply} {S : Finset X} {a : Option A} {b : Bool}

theorem agreement_transfer (agree : ∀ x∈S,∀ t,s≤t → p x t=q x t)
    (E : Arena X A J) {x y : X} (mx : x∈S) (my : y∈S) (i : ℕ) :
    chain E p s i x y ↔ chain E q s i x y := by
  unfold chain
  apply forall_congr'
  intro t
  by_cases h : s≤t
  · simp [result,h,agree _ mx _ h,agree _ my _ h]
  simp [h]

variable [Fintype J] [DecidableEq J]

theorem run_transfer (ok : Run E U T S s n R p)
    (agree : ∀ x∈S,∀ t,s≤t → p x t=q x t) : Run E U T S s n R q := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x m i l h
    rw [←agree _ m i l]
    exact ok.legal.allowed _ m i l h
  · intro x m y g i l h
    rw [←agree _ m _ (by omega),←agree _ g _ (by omega)]
    exact ok.legal.causal x m y g i l ((agreement_transfer agree E m g i).mpr h)
  · intro x m
    apply le_trans _ (ok.legal.reads x m)
    exact (sum_congr rfl (fun j _ => congrArg charge (agree x m (s+j) (by omega)))).ge
  intro x m i le
  have eq : fiber E p S s i x=fiber E q S s i x := by
    ext y
    by_cases g : y∈S
    · rw [fiber,fiber,mem_filter,mem_filter,agreement_transfer agree E m g]
    simp [fiber,g]
  rw [←eq]
  exact ok.cuts _ m _ le

/-- Tests are selected before this tick's answer, but the write batch
    comes after it. An empty child has no constraints. -/
def Can (E : Arena X A J) (U : Supply) (T : ℕ) :
    ℕ → Finset X → ℕ → ℕ → Prop
  | 0, S, s, _ => S.Nonempty → width (portion E S)+U s≤U T
  | n+1, S, s, R => S.Nonempty →
    width (portion E S)+U s≤U T ∧
    ∃ a, permit E s a ∧ charge a≤R ∧
      ∀ b,Can E U T n (group E S s a b) (s+1) (R-charge a)

theorem decision_iff (E : Arena X A J) (U : Supply) (T n : ℕ)
    (S : Finset X) (s R : ℕ) :
    Can E U T n S s R ↔ ∃ p, Run E U T S s n R p := by
  induction n generalizing S s R with
  | zero =>
    rw [Can]
    constructor
    · intro cap
      refine ⟨fun _ _ => none,⟨?_,?_,?_⟩,?_⟩
      · intro x m j e g;omega
      · intro x m y h j e;omega
      · intro x m;simp [bill]
      intro x m i le
      rw [show i=0 by omega,Nat.add_zero,blank_fiber]
      exact cap ⟨x,m⟩
    rintro ⟨p,g⟩ ⟨x,h⟩
    simpa only [blank_fiber,Nat.add_zero] using g.cuts x h 0 le_rfl
  | succ n ih =>
    rw [Can]
    constructor
    · intro test
      by_cases live : S.Nonempty
      · obtain ⟨cap,a,allow,pay,next⟩ := test live
        have branch (b : Bool) := (ih _ _ _).mp (next b)
        let p : Choice X A := fun x i =>
          if i=s then a else (branch (value E s x a)).choose x i
        refine ⟨p,join_run (by intro x m;simp [p]) allow pay cap ?_⟩
        intro b
        apply run_transfer (branch b).choose_spec
        intro x m t g
        have e := ((from_group _ _ _ _ _ _).mp m).2
        subst b
        simp [p,show t≠s by omega]
      refine ⟨fun _ _ => none,⟨?_,?_,?_⟩,?_⟩ <;>
        intro x m <;> exact (live ⟨x,m⟩).elim
    rintro ⟨p,g⟩ live
    obtain ⟨a,allow,pay,first⟩ := head_action g.legal live
    refine ⟨?_,a,allow,pay,fun b => (ih _ _ _).mpr ⟨p,child_run g first b⟩⟩
    obtain ⟨x,m⟩ := live
    simpa only [blank_fiber,Nat.add_zero] using g.cuts x m 0 (Nat.zero_le _)

theorem active_exact [Fintype X] [Nonempty X] (E : Arena X A J)
    (U : Supply) (T R : ℕ) :
    Adaptive E U T R 0 ↔ Fintype.card J≤U T ∧ Can E U T T univ 0 R := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have live : (portion E univ).Nonempty := ⟨_,(in_portion _ _ _).mpr ⟨x,mem_univ _,rfl⟩⟩
  rw [decision_iff]
  constructor
  · rintro ⟨p,l,h⟩
    obtain ⟨total,atNode⟩ := schedule_floor live h
    refine ⟨total,p,l,?_⟩
    intro y _ i e
    rw [root_cell,Nat.zero_add]
    exact atNode y _ e
  rintro ⟨total,p,g⟩
  refine ⟨p,g.legal,schedule_achieved ⟨total,?_⟩⟩
  intro y i e
  simpa only [root_cell,Nat.zero_add] using g.cuts y (mem_univ _) i e

#print axioms agreement_transfer
#print axioms run_transfer
#print axioms decision_iff
#print axioms active_exact
end Reveal.Acquire
