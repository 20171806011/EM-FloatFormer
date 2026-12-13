import Ceiling
namespace Reset
open Finset
open scoped Classical

variable {L X : Type} [DecidableEq L]
variable {D B : Finset L} {c r : ℕ} {cs : List ℕ} {x : X}

/-- Reserve as many slots as possible for existing debt. The remainder
fits in the tail alongside every promised future hit. -/
theorem service (D : Finset L) (c n f : ℕ) (room : D.card+f≤c+n) :
    ∃ R : Finset L,R⊆D ∧ R.card≤c ∧ (D \ R).card+min f n≤n := by
  obtain ⟨R,h,e⟩ := exists_subset_card_eq (min_le_right c D.card)
  refine ⟨R,h,by omega,?_⟩
  rw [card_sdiff_of_subset h]
  omega

theorem wait_out (x : X) (D : Finset L) (cs : List ℕ) (room : D.card≤cs.sum) :
    ∃ p : Plan L X,∀ B r,Good p cs B D x r := by
  induction cs generalizing D with
  | nil =>
    have e := card_eq_zero.mp (show D.card=0 from Nat.eq_zero_of_le_zero room)
    exact ⟨.done x,fun _ _ => ⟨⟨rfl,e⟩,Nat.zero_le _⟩⟩
  | cons c cs ih =>
    rw [List.sum_cons] at room
    obtain ⟨R,h,e,t⟩ := service D c cs.sum 0 (by omega)
    obtain ⟨p,g⟩ := ih (D \ R) (by omega)
    refine ⟨.tick none (fun _ => R) (fun _ => p),?_⟩
    intro B r
    exact ⟨⟨h,e,(g B r).1⟩,by rw [hits_step];simpa [answer,mark,bit] using (g B r).2⟩

theorem assemble {b : Bool} {a : Option L} {rep : Bool → Finset L}
    {child : Bool → Plan L X}
    (resp : answer B D a=b)
    (sub : rep b⊆mark D a b)
    (legal : (rep b).card≤c)
    (worth : bit b≤min r (c+cs.sum))
    (next : Good (child b) cs B (mark D a b \ rep b) x (min r (c+cs.sum)-bit b)) :
    Good (.tick a rep child) (c::cs) B D x r := by
  constructor
  · rw [Runs,resp]
    exact ⟨sub,legal,next.1⟩
  rw [hits_step,resp]
  have h := next.2
  omega

/-- A code for the remaining s ones on U. A contains the already
resolved positive sites; D lists its as yet unrestored entries. -/
def Make (S : Finset X) (U A D : Finset L) (s r : ℕ) (cs : List ℕ) :=
  ∃ (E : X → Finset L) (p : Plan L X),∀ x∈S,
    E x⊆U ∧ (E x).card=s ∧ Good p cs (A ∪ E x) D x r

theorem singleton [Nonempty X] (S : Finset X) (U A D : Finset L)
    (s r : ℕ) (cs : List ℕ) (one : S.card≤1)
    (space : s≤U.card) (room : D.card≤cs.sum) : Make S U A D s r cs := by
  have name : ∃ y,∀ x∈S,y=x := by
    by_cases h : S.Nonempty
    · obtain ⟨x,m⟩ := h
      exact ⟨x,fun _ b => card_le_one.mp one x m _ b⟩
    obtain ⟨y⟩ := ‹Nonempty X›
    exact ⟨y,fun x m => False.elim (h ⟨x,m⟩)⟩
  obtain ⟨y,n⟩ := name
  obtain ⟨F,sub,e⟩ := exists_subset_card_eq space
  obtain ⟨p,g⟩ := wait_out y D cs room
  refine ⟨fun _ => F,p,fun x m => ⟨sub,e,?_⟩⟩
  rw [←n x m]
  exact g _ _

#print axioms service
#print axioms wait_out
#print axioms assemble
#print axioms singleton
end Reset
