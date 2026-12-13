import Bellman
namespace Reveal.Acquire
open Finset
open scoped Classical

abbrev Addr (k : ℕ) := Fin k → Bool
abbrev Payload := Bool × Bool
abbrev World (k : ℕ) := Addr k × Payload
abbrev Wire (k : ℕ) := Fin k ⊕ Payload
abbrev Gate (k : ℕ) := Finset (Addr k)
abbrev Route (k : ℕ) := ℕ → Option (Gate k)

structure Calendar (k : ℕ) where
  length : ℕ
  offers : ℕ → Gate k → Prop

variable {k R L : ℕ}
def close (M : Calendar k) := k+M.length
def deadline (M : Calendar k) := close M+3

def word (x : World k) : Truth (Wire k)
  | .inl j => x.1 j
  | .inr i => decide (i≠x.2)

def allowed (M : Calendar k) (t : ℕ) (G : Gate k) : Prop :=
  if t<k then G=∅ else if t<close M then M.offers (t-k) G
  else t≤close M+1 ∧ G=∅

def sample (M : Calendar k) (t : ℕ) (G : Gate k) (x : World k) : Bool :=
  if h : t<k then x.1 ⟨t,h⟩
  else if t<close M then (decide (x.1∈G) && x.2.1)
  else if t=close M then x.2.1
  else if t=close M+1 then x.2.2 else false

def apparatus (M : Calendar k) : Arena (World k) (Gate k) (Wire k) :=
  ⟨word,allowed M,sample M⟩

def selectable (M : Calendar k) (u : Route k) :=
  ∀ j, j<M.length → ∀ G, u j=some G → M.offers j G
def sees (M : Calendar k) (u : Route k) (i : Addr k) :=
  ∃ j, j<M.length ∧ ∃ G, u j=some G ∧ i∈G
def gates (M : Calendar k) (u : Route k) :=
  ∑ j∈range M.length, charge (u j)
def extract (p : Choice (World k) (Gate k)) (x : World k) : Route k :=
  fun j => p x (k+j)
def available (M : Calendar k) :=
  ∀ i : Addr k, ∃ j, j<M.length ∧ ∃ G, M.offers j G ∧ i∈G
def Cover (M : Calendar k) (R : ℕ) :=
  ∃ u, selectable M u ∧ (∀ i, sees M u i) ∧ k+gates M u+1≤R

abbrev Deploy (M : Calendar k) (R L : ℕ) (p : Choice (World k) (Gate k)) :=
  Dispatch (apparatus M) (flatSupply 1) (deadline M) R L p
abbrev Active (M : Calendar k) (R L : ℕ) :=
  Adaptive (apparatus M) (flatSupply 1) (deadline M) R L
abbrev FixedRead (M : Calendar k) (R L : ℕ) :=
  Prechosen (apparatus M) (flatSupply 1) (deadline M) R L

theorem close_time (M : Calendar k) : k≤close M := Nat.le_add_right _ _

theorem unique_word (k : ℕ) : Function.Injective (word (k:=k)) := by
  intro x y h
  have g := congrFun h (Sum.inr x.2)
  have e : x.2=y.2 := by simpa [word] using g
  exact Prod.ext (funext fun j => congrFun h (Sum.inl j)) e

theorem split_bill (M : Calendar k) (p : Choice (World k) (Gate k)) (x : World k) :
    bill p x 0 (deadline M)=(∑ i∈range k,charge (p x i))+gates M (extract p x)+
      charge (p x (close M))+charge (p x (close M+1))+charge (p x (close M+2)) := by
  simp only [bill,deadline,Nat.zero_add]
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  unfold close
  rw [sum_range_add]
  rfl

variable {M : Calendar k} {p : Choice (World k) (Gate k)} {x y : World k}

theorem transcript_identifies (ok : Deploy M R L p)
    (h : same (induced (apparatus M) p) (deadline M) x y) : x=y := by
  obtain ⟨z,f,_⟩ := ok.2
  have g := f.causal _ _ _ h
  rw [f.done,f.done] at g
  apply unique_word
  funext j
  have hit := (belongs (word x) j (word x j)).mpr rfl
  change ideal (word x)=ideal (word y) at g
  rw [g] at hit
  exact ((belongs _ _ _).mp hit).symm

theorem own_tests_identify (ok : Deploy M R L p)
    (h : ∀ t,t<deadline M → value (apparatus M) t x (p x t)=value (apparatus M) t y (p x t)) :
    x=y := transcript_identifies ok (compare_answers ok.1 le_rfl h)

theorem route_legal (ok : Deploy M R L p) (x : World k) :
    selectable M (extract p x) := by
  intro j m G e
  have h := ok.1.allowed x (mem_univ _) (k+j) (by omega) (by unfold deadline close;omega)
  unfold extract at e
  rw [e] at h
  change allowed M (k+j) G at h
  simpa [allowed,close,m] using h

theorem any_gate {u : Route k} {i : Addr k} (hit : sees M u i) : 1≤gates M u := by
  obtain ⟨j,h,G,e,_⟩ := hit
  have b := single_le_sum (s:=range M.length) (f:=fun j => charge (u j))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
  rw [e] at b
  exact b

theorem route_menu {u : Route k} {i : Addr k}
    (ok : selectable M u) (hit : sees M u i) :
    ∃ j, j<M.length ∧ ∃ G, M.offers j G ∧ i∈G := by
  obtain ⟨j,h,G,e,g⟩ := hit
  exact ⟨j,h,G,ok _ h _ e,g⟩

#print axioms close_time
#print axioms unique_word
#print axioms split_bill
#print axioms transcript_identifies
#print axioms own_tests_identify
#print axioms route_legal
#print axioms any_gate
#print axioms route_menu
end Reveal.Acquire
