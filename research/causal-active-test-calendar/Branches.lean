import Sensor
namespace Reveal.Acquire
open Finset
open scoped Classical

variable {X A J : Type} {E : Arena X A J} {p q : Choice X A}
variable {s i n T R : ℕ} {U : Supply} {S : Finset X} {a : Option A} {b : Bool}

noncomputable def group (E : Arena X A J) (S : Finset X) (s : ℕ) (a : Option A) (b : Bool) :=
  S.filter fun x => value E s x a=b

theorem from_group (E : Arena X A J) (S : Finset X) (s : ℕ) (a : Option A) (b : Bool) (x : X) :
    x∈group E S s a b ↔ x∈S ∧ value E s x a=b := mem_filter

theorem here {x : X} (m : x∈S) (E : Arena X A J) (s : ℕ) (a : Option A) :
    x∈group E S s a (value E s x a) := (from_group _ _ _ _ _ _).mpr ⟨m,rfl⟩

theorem head_action (ok : Legal E p S s (n+1) R) (live : S.Nonempty) :
    ∃ a, permit E s a ∧ charge a≤R ∧ ∀ x∈S,p x s=a := by
  obtain ⟨y,h⟩ := live
  have cost := ok.reads y h
  rw [bill_step] at cost
  refine ⟨p y s,ok.allowed _ h s le_rfl (by omega),by omega,?_⟩
  intro x m
  exact ok.causal x m y h 0 (by omega) (fun i l g => by omega)

theorem in_group_chain (first : ∀ x∈S,p x s=a) {x y : X}
    (mx : x∈group E S s a b) (my : y∈S) :
    chain E p s (i+1) x y ↔ y∈group E S s a b ∧ chain E p (s+1) i x y := by
  obtain ⟨m,e⟩ := (from_group _ _ _ _ _ _).mp mx
  rw [chain_step,from_group,result,result,first _ m,first _ my,e]
  simp [my,eq_comm]

theorem child_fiber (first : ∀ x∈S,p x s=a) {x : X}
    (mx : x∈group E S s a b) (i : ℕ) :
    fiber E p S s (i+1) x=fiber E p (group E S s a b) (s+1) i x := by
  ext y
  rw [fiber,fiber,mem_filter,mem_filter]
  constructor
  · rintro ⟨m,h⟩
    exact (in_group_chain first mx m).mp h
  rintro ⟨m,h⟩
  have g := ((from_group _ _ _ _ _ _).mp m).1
  exact ⟨g,(in_group_chain first mx g).mpr ⟨m,h⟩⟩

theorem blank_fiber (E : Arena X A J) (p : Choice X A) (S : Finset X) (s : ℕ) (x : X) :
    fiber E p S s 0 x=S := by
  ext y
  rw [fiber,mem_filter]
  exact ⟨And.left,fun h => ⟨h,fun i l g => by omega⟩⟩

structure Run [Fintype J] [DecidableEq J] (E : Arena X A J) (U : Supply)
    (T : ℕ) (S : Finset X) (s n R : ℕ) (p : Choice X A) : Prop where
  legal : Legal E p S s n R
  cuts : ∀ x∈S, ∀ i, i≤n → width (portion E (fiber E p S s i x))+U (s+i)≤U T

variable [Fintype J] [DecidableEq J]

theorem child_run (ok : Run E U T S s (n+1) R p) (first : ∀ x∈S,p x s=a)
    (b : Bool) : Run E U T (group E S s a b) (s+1) n (R-charge a) p := by
  have sub : group E S s a b ⊆ S := fun _ m => ((from_group _ _ _ _ _ _).mp m).1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x m i u v
    exact ok.legal.allowed _ (sub m) _ (by omega) (by omega)
  · intro x m y h i lt e
    have d := (in_group_chain first m (sub h)).mpr ⟨h,e⟩
    rw [show s+1+i=s+(i+1) by omega]
    exact ok.legal.causal _ (sub m) _ (sub h) _ (by omega) d
  · intro x m
    have f := ok.legal.reads _ (sub m)
    rw [bill_step,first _ (sub m)] at f
    omega
  intro x m i le
  rw [←child_fiber first m,show s+1+i=s+(i+1) by omega]
  exact ok.cuts _ (sub m) _ (by omega)

theorem join_run (first : ∀ x∈S,p x s=a) (allowed : permit E s a)
    (pay : charge a≤R) (cap : width (portion E S)+U s≤U T)
    (next : ∀ b,Run E U T (group E S s a b) (s+1) n (R-charge a) p) :
    Run E U T S s (n+1) R p := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x m i u v
    by_cases e : i=s
    · rwa [e,first _ m]
    exact (next _).legal.allowed _ (here m E s a) _ (by omega) (by omega)
  · intro x m y h i lt g
    cases i with
    | zero => rw [Nat.add_zero,first _ m,first _ h]
    | succ i =>
      obtain ⟨hy,e⟩ := (in_group_chain first (here m E s a) h).mp g
      rw [show s+(i+1)=s+1+i by omega]
      exact (next _).legal.causal _ (here m E s a) _ hy i (by omega) e
  · intro x m
    rw [bill_step,first _ m]
    have f := (next _).legal.reads _ (here m E s a)
    omega
  intro x m i le
  cases i with
  | zero => rwa [Nat.add_zero,blank_fiber]
  | succ i =>
    rw [child_fiber first (here m E s a),show s+(i+1)=s+1+i by omega]
    exact (next _).cuts _ (here m E s a) i (by omega)

#print axioms from_group
#print axioms here
#print axioms head_action
#print axioms in_group_chain
#print axioms child_fiber
#print axioms blank_fiber
#print axioms child_run
#print axioms join_run
end Reveal.Acquire
