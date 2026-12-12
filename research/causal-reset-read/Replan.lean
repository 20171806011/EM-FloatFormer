import Universal
namespace Reset
open Finset
open scoped Classical

variable {L X : Type}

/-- Select the maximum feasible number of actual repairs. -/
noncomputable def scoop (G : Finset L) (c : ℕ) :=
  Classical.choose (exists_subset_card_eq (min_le_right c G.card))

theorem scoop_spec (G : Finset L) (c : ℕ) :
    scoop G c⊆G ∧ (scoop G c).card=min c G.card :=
  Classical.choose_spec (exists_subset_card_eq (min_le_right c G.card))

variable [DecidableEq L]

theorem carry (G : Finset L) (c n f : ℕ) (room : G.card+f≤c+n) :
    (G \ scoop G c).card+min f n≤n := by
  obtain ⟨sub,h⟩ := scoop_spec G c
  rw [card_sdiff_of_subset sub,h]
  omega

/-- Only the controller's virtual debt D and actual debt V are needed.
A site in either set was already revealed, so do not test it again. -/
def port (D V : Finset L) : Option L → Option L
  | none => none
  | some j => if j∈D ∨ j∈V then none else some j

def feed (D V : Finset L) (a : Option L) (b : Bool) : Bool :=
  match a with
  | none => false
  | some j => if j∈D then false else if j∈V then true else b

theorem mimic {B V : Finset L} (sub : V⊆B) (D : Finset L) (a : Option L) :
    feed D V a (answer B V (port D V a))=answer B D a ∧
    bit (answer B V (port D V a))≤bit (answer B D a) := by
  cases a with
  | none => exact ⟨rfl,le_rfl⟩
  | some j =>
    by_cases d : j∈D
    · simp [port,feed,answer,d]
    by_cases v : j∈V
    · simp [port,feed,answer,d,v,sub v,bit]
    simp [port,feed,answer,d,v]

def quiet : Plan L X → X
  | .done x => x
  | .tick _ _ next => quiet (next false)

theorem no_hits {p : Plan L X} {cs : List ℕ} {B D : Finset L} {x : X}
    (ok : Runs p cs B D x) (h : hits p B D=0) : quiet p=x := by
  induction p generalizing cs D with
  | done _ =>
    cases cs with
    | nil => exact ok.1
    | cons _ _ => exact False.elim ok
  | tick a R next ih =>
    cases cs with
    | nil => exact False.elim ok
    | cons c cs =>
      rw [hits_step] at h
      rw [Runs] at ok
      cases e : answer B D a with
      | false =>
        rw [e] at ok h
        exact ih false ok.2.2 (by omega)
      | true => simp [e,bit] at h

noncomputable def finish (x : X) : Finset L → List ℕ → Plan L X
  | _,[] => .done x
  | V,d::ds => .tick none (fun _ => scoop V d)
      (fun _ => finish x (V \ scoop V d) ds)

theorem finish_ok (x : X) (B V : Finset L) (ds : List ℕ) (r : ℕ) (room : V.card≤ds.sum) :
    Good (finish x V ds) ds B V x r := by
  induction ds generalizing V with
  | nil =>
    have e : V=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero room)
    exact ⟨⟨rfl,e⟩,Nat.zero_le _⟩
  | cons d ds ih =>
    obtain ⟨sub,h⟩ := scoop_spec V d
    rw [List.sum_cons] at room
    have u := carry V d ds.sum 0 (by omega)
    have g := ih (V \ scoop V d) (by omega)
    rw [finish]
    exact ⟨⟨sub,h.le.trans (min_le_left _ _),g.1⟩,by rw [hits_step];simpa [answer,mark,bit] using g.2⟩

/-- This transformation is independent of the board, encoder, task,
old calendar and money cap. D,V are computable from previous replies. -/
noncomputable def replan : Plan L X → List ℕ → Finset L → Finset L → Plan L X
  | .done x,ds,_,V => finish x V ds
  | .tick _ _ next,[],_,_ => .done (quiet (next false))
  | .tick a R next,d::ds,D,V =>
      let e := port D V a
      let G := fun b => mark V e b
      .tick e (fun b => scoop (G b) d) (fun b =>
        let old := feed D V a b
        replan (next old) ds (mark D a old \ R old) (G b \ scoop (G b) d))

#print axioms scoop_spec
#print axioms carry
#print axioms mimic
#print axioms no_hits
#print axioms finish_ok
end Reset
