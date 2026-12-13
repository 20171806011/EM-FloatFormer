import ExtraTick
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

/-- d names a persistent failure domain. Both its mask and erasure
status are shared by every calendar occurrence of d. -/
structure Sensorium (D : Type) (k : ℕ) where
  length : ℕ
  offers : ℕ → D → Prop
  mask : D → Gate k

abbrev Loss (D : Type) (f : ℕ) := {F : Finset D // F.card≤f}
abbrev Scene (D : Type) (k f : ℕ) := World k × Loss D f
abbrev Control (D : Type) (k f : ℕ) := Choice (Scene D k f) (Option D)
abbrev Tape (D : Type) := ℕ → Option D

variable {D : Type} {k f R L T n : ℕ} {M : Sensorium D k}
variable {p : Control D k f}

def clear (D : Type) (f : ℕ) : Loss D f := ⟨∅,by simp⟩
def clock (M : Sensorium D k) : Calendar k := ⟨M.length,fun _ _ => True⟩
def C (M : Sensorium D k) := close (clock M)
def H (M : Sensorium D k) := deadline (clock M)

/-- none is idle. some none is a real header/tail test. some (some d)
is a real, possibly erased, early read of domain d. -/
def canRead (M : Sensorium D k) (t : ℕ) : Option (Option D) → Prop
  | none => True
  | some none => t<k ∨ t=C M ∨ t=C M+1
  | some (some d) => k≤t ∧ t<C M ∧ M.offers (t-k) d

/-- none is the visible erasure. The idle placeholder is not an erasure. -/
noncomputable def receipt (M : Sensorium D k) (t : ℕ) (x : Scene D k f) :
    Option (Option D) → Option Bool
  | none => some false
  | some none => some (sample (clock M) t ∅ x.1)
  | some (some d) =>
    if d∈x.2.val then none else some (decide (x.1.1∈M.mask d) && x.1.2.1)

def path (p : Control D k f) (x : Scene D k f) : Tape D :=
  fun j => (p x (k+j)).join

def admissible (M : Sensorium D k) (v : Tape D) :=
  ∀ j, j<M.length → ∀ d, v j=some d → M.offers j d

def count (M : Sensorium D k) (v : Tape D) :=
  ∑ j∈range M.length,charge (v j)

noncomputable def domains (M : Sensorium D k) (i : Addr k) (v : Tape D)
    (s : ℕ) : Finset D :=
  ((range s).biUnion fun j => (v j).toFinset).filter fun d => i∈M.mask d

def protects (M : Sensorium D k) (f : ℕ) (i : Addr k) (v : Tape D) :=
  f+1≤(domains M i v M.length).card

def pointwise (M : Sensorium D k) (f : ℕ) :=
  ∀ i, ∃ v, admissible M v ∧ protects M f i v

def installed (M : Sensorium D k) (f : ℕ) :=
  ∃ v, admissible M v ∧ ∀ i, protects M f i v

def common (M : Sensorium D k) (f R : ℕ) :=
  ∃ v, admissible M v ∧ (∀ i, protects M f i v) ∧ k+count M v+1≤R


noncomputable def receive (M : Sensorium D k) (p : Control D k f) :
    Process (portion (apparatus (clock M)) univ) (Scene D k f) (Option Bool) where
  goal x := word x.1
  signal x t := receipt M t x (p x t)
  inside x := (in_portion _ _ _).mpr ⟨x.1,mem_univ _,rfl⟩
  full w m := by
    obtain ⟨x,_,h⟩ := (in_portion _ _ _).mp m
    exact ⟨(x,clear D f),h⟩

structure Legit (M : Sensorium D k) (T R : ℕ) (p : Control D k f) : Prop where
  allowed : ∀ x t, t<T → canRead M t (p x t)
  causal : ∀ x y t, t<T → same (receive M p) t x y → p x t=p y t
  budget : ∀ x, bill p x 0 T≤R

def AtTime (M : Sensorium D k) (T R L : ℕ) (p : Control D k f) :=
  Legit M T R p ∧ Limited (receive M p) (flatSupply 1) T L

abbrev Works (M : Sensorium D k) (R L : ℕ) (p : Control D k f) :=
  AtTime M (H M) R L p

def Active (M : Sensorium D k) (f R L : ℕ) :=
  ∃ p : Control D k f, Works M R L p

def Fixed (M : Sensorium D k) (f R L : ℕ) :=
  ∃ p : Control D k f, FixedChoice p ∧ Works M R L p

def Switch (M : Sensorium D k) (f R L : ℕ) :=
  ∃ v, admissible M v ∧ ∃ p : Control D k f,
    (∀ x j, j<M.length → ∀ d, path p x j=some d → v j=some d) ∧ Works M R L p

theorem compare (ok : Legit M T R p) {x y : Scene D k f} (le : n≤T)
    (agree : ∀ t,t<n → receipt M t x (p x t)=receipt M t y (p x t)) :
    same (receive M p) n x y := by
  induction n with
  | zero => intro t h;omega
  | succ i ih =>
    have old := ih (by omega) (fun t h => agree t (by omega))
    have eq := ok.causal _ _ i le old
    intro t h
    by_cases e : t=i
    · subst t
      change receipt M i x (p x i)=receipt M i y (p y i)
      rw [←eq,agree _ (by omega)]
    exact old _ (by omega)

theorem separates (ok : AtTime M T R L p) {x y : Scene D k f}
    (agree : ∀ t,t<T → receipt M t x (p x t)=receipt M t y (p x t)) : x.1=y.1 := by
  obtain ⟨leg,q,endOn,_⟩ := ok
  have e := endOn.causal _ _ _ (compare leg le_rfl agree)
  rw [endOn.done,endOn.done] at e
  apply unique_word
  funext j
  have m := (belongs (word x.1) j (word x.1 j)).mpr rfl
  change ideal (word x.1)=ideal (word y.1) at e
  rw [e] at m
  exact ((belongs _ _ _).mp m).symm

#print axioms compare
#print axioms separates
end Reveal.Acquire.Outage
