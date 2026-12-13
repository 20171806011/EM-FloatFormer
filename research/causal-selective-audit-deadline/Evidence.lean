import Mix
namespace Patch
open Finset
variable {I J : Type} [DecidableEq I] {e T : ℕ}

/-- A recorded prefix for each address. Unread entries of u are irrelevant. -/
def wrong (u : Tape I) (n : I → ℕ) (i : I) (b : Bool) :=
  (range (n i)).filter (fun r => u i r≠b)

def possible (e : ℕ) (u : Tape I) (n : I → ℕ) (z : Truth I) :=
  ∀ i, (wrong u n i (z i)).card ≤ e

def known (e : ℕ) (u : Tape I) (n : I → ℕ) (i : I) :=
  e < (wrong u n i false).card ∨ e < (wrong u n i true).card

def certified (e : ℕ) (u : Tape I) (n : I → ℕ) (f : Target I J) (j : J) :=
  ∀ z v, possible e u n z → possible e u n v → f z j=f v j

omit [DecidableEq I] in
theorem extend (u : Tape I) (n : I → ℕ) (z : Truth I) :
    possible e u n z ↔ ∃ v : Tape I, channel e z v ∧ ∀ i r, r<n i → u i r=v i r := by
  constructor
  · intro h
    refine ⟨fun i r => if r<n i then u i r else z i,?_,?_⟩
    · intro i
      refine ⟨wrong u n i (z i),h i,?_⟩
      intro r good
      by_cases l : r<n i
      · have eq : u i r=z i := by
          by_contra no
          exact good (mem_filter.mpr ⟨mem_range.mpr l,no⟩)
        simp [eq]
      · simp [l]
    · intro i r l
      simp [l]
  · rintro ⟨v,legal,same⟩ i
    obtain ⟨bad,bnd,agree⟩ := legal i
    apply le_trans _ bnd
    apply card_le_card
    intro r m
    by_contra no
    obtain ⟨a,b⟩ := mem_filter.mp m
    exact b ((same i r (mem_range.mp a)).trans (agree r no))

omit [DecidableEq I] in
theorem locked {z v : Truth I} {u : Tape I} {n : I → ℕ}
    (a : possible e u n z) (b : possible e u n v) (i : I)
    (yes : known e u n i) : z i=v i := by
  have c := a i
  have d := b i
  unfold known at yes
  by_contra diff
  cases g : z i <;> cases h : v i <;> simp_all only [ne_eq,not_true_eq_false] <;> omega

theorem free_flip {u : Tape I} {n : I → ℕ} {z : Truth I}
    (a : possible e u n z) (i : I) (no : ¬known e u n i) :
    possible e u n (add z (single i)) := by
  intro k
  by_cases same : k=i
  · subst k
    unfold known at no
    cases v : add z (single i) i <;> omega
  · simpa [add,single,same] using a k

theorem exact_permission {f : Target I J} {A : I → Finset J}
    (deps : Support A f) (lin : ∀ z v, f (add z v)=add (f z) (f v))
    (zero : f (blank I)=blank J) (u : Tape I) (n : I → ℕ) (j : J)
    (live : ∃ z, possible e u n z) :
    certified e u n f j ↔ ∀ i, j∈A i → known e u n i := by
  constructor
  · intro h i m
    obtain ⟨z,valid⟩ := live
    by_contra free
    have eq := h z _ valid (free_flip valid i free)
    have diff := deps.sensitive i j m
    rw [zero] at diff
    rw [lin] at eq
    change f z j = (f z j ^^ f (single i) j) at eq
    change false ≠ f (single i) j at diff
    cases h1 : f (single i) j <;> cases h2 : f z j <;> simp_all
  · intro h z v a b
    exact deps.determined _ _ j (fun i m => locked a b i (h i m))

variable [Fintype I]

structure Identify (e T : ℕ) (f : Target I J) where
  count : Tape I → I → ℕ
  tell : Tape I → J → Bool
  cap : ∀ u, (∑ i, count u i)≤T
  blind : ∀ u v, (∀ i r, r<count u i → u i r=v i r) → tell u=tell v
  right : ∀ z u, channel e z u → tell u=f z

theorem identify_price {f : Target I J} {A : I → Finset J}
    (deps : Support A f) :
    Nonempty (Identify e T f) ↔ Fintype.card I * need e≤T := by
  constructor
  · rintro ⟨R⟩
    have due (i : I) : need e ≤ R.count (hard I e) i := by
      by_contra! few
      have same : R.tell (hard I e) = R.tell (shadow i e) := by
        apply R.blind
        intro k r hit
        have no : ¬(k=i ∧ 2*e≤r) := by
          rintro ⟨rfl,lt⟩
          unfold need at few
          omega
        simp [shadow,no]
      rw [R.right _ _ (hard_legal I e),R.right _ _ (shadow_legal i e)] at same
      obtain ⟨j,m⟩ := deps.touched i
      exact deps.sensitive i j m (congrFun same j)
    have r := (sum_le_sum (s:=univ) (f:=fun _ : I => need e) (fun i _ => due i)).trans
      (R.cap (hard I e))
    simpa using r
  · intro bound
    refine ⟨⟨fun _ _ => need e,fun u => f (vote e u),?_,?_,?_⟩⟩
    · intro u
      simpa using bound
    · intro u v agree
      apply congrArg f
      funext i
      have same : (range (need e)).filter (fun r => u i r=true)=
          (range (need e)).filter (fun r => v i r=true) := by
        apply filter_congr
        intro r h
        rw [agree i r (mem_range.mp h)]
      simp only [vote,same]
    · intro z u legal
      rw [majority legal]

#print axioms extend
#print axioms locked
#print axioms free_flip
#print axioms exact_permission
#print axioms identify_price
end Patch
