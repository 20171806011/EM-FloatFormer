import FinalCut
import Reserve
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

abbrev Three := Fin 3

abbrev sector (M : Machine Three U) (θ : Bool) := {u : U // (M.read u).1=θ}

theorem first_ok {k : ℕ} {M : Machine Three U} (ok : bounded M k)
    (θ : Bool) (S : Finset Three) (live : S.Nonempty) :
    honest (θ,S) (M.read (M.start (θ,S))) := by
  simpa [empty_word,run] using ok (θ,S) [] (by simp) (by simpa [empty_word,active] using live)

open scoped Classical in
theorem sector_four [Fintype U] {M : Machine Three U} (ok : bounded M 2) (θ : Bool) :
    4≤Fintype.card (sector M θ) := by
  by_contra! few
  let Y := sector M θ
  let label (q : Y) := (M.read q.val).2
  have sur : Function.Surjective label := by
    intro i
    have a := first_ok ok θ {i} (singleton_nonempty i)
    exact ⟨⟨_,a.1⟩,mem_singleton.mp a.2⟩
  have count : Fintype.card Y=3 := by
    have q := Fintype.card_le_of_surjective label sur
    change 3≤Fintype.card Y at q
    change Fintype.card Y<4 at few
    omega
  have inject : Function.Injective label := ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨sur,count⟩).1
  let P := {S : Finset Three // S.card=2}
  let source (S : P) : Y :=
    ⟨_,(first_ok ok θ S.val (card_pos.mp (by rw [S.property];decide))).1⟩
  have apart : Function.Injective source := by
    intro S T e
    have g := same_layer (x:=(θ,S.val)) (y:=(θ,T.val)) ok (by decide : 0<2) (by decide)
      S.property T.property (congrArg Subtype.val e)
    simp only [Prod.mk.injEq] at g
    exact Subtype.ext g.2
  have size : Fintype.card P=Fintype.card Y := by
    rw [count];simp [P,Fintype.card_finset_len,Three]
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨apart,size⟩).2
  let X : World Three := (θ,univ)
  let q : Y := ⟨M.start X,(first_ok ok θ univ univ_nonempty).1⟩
  obtain ⟨S,matchEq⟩ := onto q
  let Z : World Three := (θ,S.val)
  have same : M.start Z=M.start X := congrArg Subtype.val matchEq
  let i := label q
  have hit : i∈S.val := by
    have g := (first_ok ok θ S.val (card_pos.mp (by rw [S.property];decide))).2
    change (M.read (M.start Z)).2∈S.val at g
    rw [same] at g
    exact g
  let w := (S.val.erase i).toList
  have len : w.length=1 := by simp [w,hit,S.property]
  have a := ok Z w (by omega) (suffix_live _ _ (by change w.length<S.val.card;rw [len,S.property];decide))
  have forced : (M.read (run M Z w)).2=i := force_address Z i _ a
  have reset : run M X w=M.start X := by
    have u : (⟨_,a.1⟩ : Y)=q := inject forced
    have v : run M Z w=M.start X := congrArg Subtype.val u
    rwa [run,same] at v
  have left := ok Z [i] (by simp)
    (suffix_live _ _ (by change [i].length<S.val.card;rw [S.property];simp))
  have right := ok X (w++[i]) (by simp [len])
    (suffix_live _ _ (by change (w++[i]).length<3;simp [len]))
  have old : run M Z [i]=run M X (w++[i]) := by rw [next_state,reset,run,same];rfl
  obtain ⟨p,n⟩ := mem_sdiff.mp left.2
  have killed : (M.read (run M Z [i])).2∈(w++[i]).toFinset := by
    rw [List.toFinset_append]
    apply mem_union_left
    change (M.read (run M Z [i])).2∈(S.val.erase i).toList.toFinset
    rw [toList_toFinset]
    exact mem_erase.mpr ⟨by simpa using n,p⟩
  rw [old] at killed
  exact (mem_sdiff.mp right.2).2 killed


theorem eight [Fintype U] {M : Machine Three U} (ok : bounded M 2) :
    8≤Fintype.card U := by
  have h := Nat.add_le_add (sector_four ok true) (sector_four ok false)
  simp only [sector,Fintype.card_subtype] at h
  rw [card_filter,card_filter,←sum_add_distrib] at h
  have eq (u : U) : (if (M.read u).1=true then 1 else 0) +
      (if (M.read u).1=false then 1 else 0) = 1 := by cases e : (M.read u).1 <;> simp
  simp only [eq,sum_const,card_univ] at h
  simpa using h

def advance (i : Three) : Three := Fin.ofNat 3 (i.val+1)

def prepared (S : Finset Three) (i : Three) :=
  i∈S ∧ (S.erase i=∅ ∨ advance i∈S.erase i)

instance (S : Finset Three) (i : Three) : Decidable (prepared S i) := by
  unfold prepared;infer_instance

def base (S : Finset Three) :=
  ((List.finRange 3).find? fun i => decide (prepared S i)).getD 0

def triangle : Machine Three (Bool × Three) where
  start x := (x.1,base x.2)
  step q j := (q.1,if j=q.2 then advance q.2 else q.2)
  read := id

theorem ready : ∀ S : Finset Three, S.Nonempty → prepared S (base S) := by decide +kernel

theorem triangle_once : bounded triangle 1 := by
  rw [local_test]
  refine ⟨fun x g => ⟨rfl,(ready _ g).1⟩,?_⟩
  intro x i ok
  have g := ready _ (earlier_one ok)
  refine ⟨rfl,?_⟩
  by_cases e : i=base x.2
  · subst i
    exact (show (if base x.2=base x.2 then advance (base x.2) else base x.2)∈
      x.2.erase (base x.2) from by rw [ite_eq_left rfl];exact g.2.resolve_left (nonempty_iff_ne_empty.mp ok))
  · change (if i=base x.2 then advance (base x.2) else base x.2)∈x.2.erase i
    rw [ite_eq_right e]
    exact mem_erase.mpr ⟨Ne.symm e,g.1⟩

theorem triangle_exact :
    Fintype.card (Bool × Three)=6 ∧ bounded triangle 1 ∧
    Fintype.card (Store (2 : Three))=8 ∧ reusable (always (2 : Three)) := by
  refine ⟨by decide,triangle_once,?_,forever _⟩
  rw [store_size];decide

#print axioms first_ok
#print axioms sector_four
#print axioms eight
#print axioms ready
#print axioms triangle_once
#print axioms triangle_exact
end Select
