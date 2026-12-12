import Singletons
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {X A J : Type} {E : Arena X A J} {p : Choice X A}
variable {s n T R L : ℕ} {U : Supply} {S : Finset X} {a : Option A}

theorem legal_tail (ok : Legal E p S s (n+1) R)
    (first : ∀ x∈S,p x s=a) (b : Bool) :
    Legal E p (group E S s a b) (s+1) n (R-charge a) := by
  have sub : group E S s a b ⊆ S := fun _ m => ((from_group _ _ _ _ _ _).mp m).1
  constructor
  · intro x m i u v
    exact ok.allowed _ (sub m) _ (by omega) (by omega)
  · intro x m y h i lt e
    have d := (in_group_chain first m (sub h)).mpr ⟨h,e⟩
    rw [show s+1+i=s+(i+1) by omega]
    exact ok.causal _ (sub m) _ (sub h) _ (by omega) d
  intro x m
  have f := ok.reads _ (sub m)
  rw [bill_step,first _ (sub m)] at f
  omega

theorem leaves (legal : Legal E p S s n R)
    (separate : ∀ x∈S, ∀ y∈S, chain E p s n x y → E.goal x=E.goal y) :
    (portion E S).card≤2^R := by
  induction n generalizing S s R with
  | zero =>
    apply le_trans _ (Nat.one_le_pow R 2 (by decide))
    apply card_le_one.mpr
    intro w m z h
    obtain ⟨x,g,rfl⟩ := (in_portion _ _ _).mp m
    obtain ⟨y,f,rfl⟩ := (in_portion _ _ _).mp h
    exact separate _ g _ f (fun i l a => by omega)
  | succ n ih =>
    by_cases active : S.Nonempty
    · obtain ⟨a,_,pay,first⟩ := head_action legal active
      have next (b : Bool) : (portion E (group E S s a b)).card≤2^(R-charge a) := by
        apply ih (legal_tail legal first b)
        intro x m y h e
        have mx := ((from_group _ _ _ _ _ _).mp m).1
        have my := ((from_group _ _ _ _ _ _).mp h).1
        exact separate _ mx _ my ((in_group_chain first m my).mpr ⟨h,e⟩)
      cases a with
      | none =>
        have full : group E S s none false=S := by ext z; simp [from_group,value]
        simpa [full,charge] using next false
      | some a =>
        let f := fun b => portion E (group E S s (some a) b)
        have sub : portion E S ⊆ f false ∪ f true := by
          intro w m
          obtain ⟨x,g,rfl⟩ := (in_portion _ _ _).mp m
          have found : E.goal x∈f (value E s x (some a)) :=
            (in_portion _ _ _).mpr ⟨x,here g _ _ _,rfl⟩
          cases e : value E s x (some a) <;> rw [e] at found
          · exact mem_union.mpr (Or.inl found)
          exact mem_union.mpr (Or.inr found)
        apply (card_le_card sub).trans
        apply (card_union_le _ _).trans
        apply (Nat.add_le_add (next false) (next true)).trans
        change 1≤R at pay
        change 2^(R-1)+2^(R-1)≤2^R
        have eq := Nat.pow_succ 2 (R-1)
        rw [show (R-1).succ=R by omega] at eq
        omega
    rw [not_nonempty_iff_eq_empty.mp active]
    simp [portion]

theorem information_floor [Fintype X] [Fintype J] [DecidableEq J]
    (ok : Adaptive E U T R L) : (portion E univ).card≤2^R := by
  obtain ⟨p,leg,q,f,_⟩ := ok
  apply leaves leg
  intro x _ y _ h
  have e := f.causal _ _ _ ((chain_same _ _ _ _ _).mp h)
  rw [f.done,f.done] at e
  funext j
  have hit := (belongs (E.goal x) j (E.goal x j)).mpr rfl
  change ideal (E.goal x)=ideal (E.goal y) at e
  rw [e] at hit
  exact ((belongs _ _ _).mp hit).symm

theorem book_count [Fintype X] (inject : Function.Injective E.goal) :
    (portion E univ).card=Fintype.card X := by
  rw [portion,card_image_of_injective _ inject,card_univ]

theorem apparatus_floor {k : ℕ} {M : Calendar k}
    (ok : Adaptive (apparatus M) U T R L) : k+2≤R := by
  have b := information_floor ok
  rw [book_count (E:=apparatus M) (unique_word k),Fintype.card_prod,
    address_count,show Fintype.card Payload=2^2 by decide,←pow_add] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b

#print axioms legal_tail
#print axioms leaves
#print axioms information_floor
#print axioms book_count
#print axioms apparatus_floor
end Reveal.Acquire
