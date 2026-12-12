import TapeRows
namespace Reveal
open Finset
open scoped Classical
variable {O : Type} [Fintype O] {p k n s t T : ℕ}
variable {f : Fin p ↪ Tape O k} {a b : O} {x y : Tape O k}

def primed (p n : ℕ) : Board (TapeRows p n) :=
  univ.image (fun i => (Sum.inl i,true))

noncomputable def filled (p n : ℕ) (a : O) (x : Tape O k) : Truth (TapeRows p n)
  | .inl _ => true
  | .inr _ => decide (x 0≠a)

theorem primed_size (p n : ℕ) : (primed p n).card=p := by
  have inj : Function.Injective (fun i : Fin p => (Sum.inl i,true) : Fin p → TapeRows p n × Bool) :=
    fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)
  rw [primed,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

omit [Fintype O] in
theorem primed_cost (p n : ℕ) (a : O) (x : Tape O k) :
    dist (primed p n) (ideal (filled p n a x))=n := by
  have sub : primed p n ⊆ ideal (filled p n a x) := by
    intro j m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact (belongs _ _ _).mpr rfl
  have eq := accounting (primed p n) (ideal (filled p n a x))
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,size,primed_size,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin] at eq
  omega

omit [Fintype O] in
theorem last_pair (f : Fin p ↪ Tape O k) (n : ℕ) (a : O) (x : Tape O k) :
    dist (ideal (filled p n a x)) (ideal (tapeGoal n f a x))≤2 := by
  rw [doubled]
  have atMost : (diff (filled p n a x) (tapeGoal n f a x)).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rw [in_diff] at hi hj
    cases i <;> cases j <;> simp [filled,tapeGoal] at hi hj ⊢
    exact f.injective (hi.symm.trans hj)
  omega

theorem filled_known (n s : ℕ) (f : Fin p ↪ Tape O k) (a : O) :
    KnownAfter (address n s f a) s (fun x => ideal (filled p n a x)) := by
  intro t lt x y e
  have g := e (s+(0 : Fin (k+1)).val) (by simpa using lt)
  change codeAt a s x (s+(0 : Fin (k+1)).val)=codeAt a s y (s+(0 : Fin (k+1)).val) at g
  rw [code_reads,code_reads] at g
  have eq : filled p n a x=filled p n a y := by
    funext j
    cases j <;> simp [filled,g]
  exact congrArg ideal eq

variable {U V : Supply}

theorem address_hard (f : Fin p ↪ Tape O k) (a : O)
    (pre : p≤U s) (room : U s+n+2≤U T) (late : U (s+k)+2≤U T) :
    Hard (address n s f a) U T := by
  let P := address n s f a
  let L := p+n
  have known : KnownAfter P 0 (fun _ => primed p n) := by intro _ _ _ _ _;rfl
  have bound (x : Tape O k) : (primed p n \ ideal (P.goal x)).card≤L :=
    (card_le_card sdiff_subset).trans (by unfold L; rw [primed_size]; omega)
  obtain ⟨one⟩ := stage (h:=p) (empty_stage P U L) known
    (by intro x; simp [dist,primed_size]) bound
  have bound' (x : Tape O k) :
      (ideal (filled p n a x) \ ideal (P.goal x)).card≤L :=
    (card_le_card sdiff_subset).trans
      (by rw [size,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])
  obtain ⟨two⟩ := stage (h:=n) one (filled_known n s f a)
    (fun x => (primed_cost p n a x).le) bound'
  obtain ⟨q,h,_⟩ := target_stage (T:=T) (h:=2) two (known_tape f a n s)
    (last_pair f n a) (by rw [U.zero]; omega)
  exact ⟨q,h⟩

theorem address_obligation (wide : 2≤Fintype.card O)
    (convert : HardSafe U V T O)
    (pre : p≤U s) (tags : p≤Fintype.card O^(k+1))
    (room : U s+n+2≤U T) (late : U (s+k)+2≤U T) :
    V s+(p+n)≤V T := by
  obtain ⟨a,b,diff⟩ := Fintype.exists_pair_of_one_lt_card wide
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin p)≤Fintype.card (Tape O k) by
      rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]; exact tags)
  let P := address n s f a
  let x : Tape O k := fun _ => a
  have live : (tapeBook n f a).Nonempty := ⟨_,P.inside x⟩
  have ok := convert _ _ _ P live (address_hard f a pre room late)
  have le : s≤T := by
    by_contra! bad
    have h := U.mono bad.le
    omega
  have h := (schedule_floor live ok).2 x s le
  rw [tape_open n s f diff] at h
  omega

#print axioms primed_size
#print axioms primed_cost
#print axioms last_pair
#print axioms filled_known
#print axioms address_hard
#print axioms address_obligation
end Reveal
