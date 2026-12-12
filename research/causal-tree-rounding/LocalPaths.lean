import Collision
namespace Reveal
open Finset
variable {k t T : ℕ}

def optimistic (e : Case k) : Truth (Rows k)
  | .inl _ => e.major
  | .inr _ => e.spare

def leftLit (k : ℕ) (s : Bool) : Board (Rows k) :=
  (univ : Finset (Main k)).image (fun j => (Sum.inl j,s))
def rightLit (k : ℕ) (s : Bool) : Board (Rows k) :=
  (univ : Finset (Aux k)).image (fun j => (Sum.inr j,s))

theorem left_size (s : Bool) : (leftLit k s).card=4*k := by
  have inj : Function.Injective (fun j : Main k => ((Sum.inl j : Rows k),s)) :=
    fun _ _ e => Sum.inl.inj (congrArg Prod.fst e)
  rw [leftLit,card_image_of_injective _ inj,card_univ,main_size]

theorem right_size (s : Bool) : (rightLit k s).card=4*k+1 := by
  have inj : Function.Injective (fun j : Aux k => ((Sum.inr j : Rows k),s)) :=
    fun _ _ e => Sum.inr.inj (congrArg Prod.fst e)
  rw [rightLit,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem errors_only (e : Case k) :
    (ideal (optimistic e) \ ideal (direction e)).card≤k := by
  rw [missed]
  have sub : diff (optimistic e) (direction e)⊆e.err.image Sum.inl := by
    intro j h
    have bad := (in_diff _ _ _).mp h
    cases j with
    | inr j => exact (bad rfl).elim
    | inl j =>
      refine mem_image.mpr ⟨j,?_,rfl⟩
      by_contra n
      exact bad (by simp [optimistic,direction,n])
  exact (card_le_card sub).trans (card_image_le.trans e.few)

theorem soon (pos : 0<k) (e : Case k) (gt : k<t) (le : t≤7*k+1) :
    ∃ Q : Board (Rows k), Q.card=t ∧
      ∀ f, same (stream k) t e f → Q⊆ideal (optimistic f) := by
  by_cases before : t≤3*k
  · obtain ⟨Q,sub,n⟩ := exists_subset_card_eq
      (show t≤(leftLit k e.major).card by rw [left_size];omega)
    refine ⟨Q,n,?_⟩
    intro f s p m
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub m)
    exact (belongs _ _ _).mpr (got_major s gt).symm
  obtain ⟨Q,sub,n⟩ := exists_subset_card_eq
    (show t≤(ideal (optimistic e)).card by rw [size,row_size];omega)
  refine ⟨Q,n,?_⟩
  intro f s
  have sameGoal : optimistic e=optimistic f := by
    funext j
    cases j
    · exact got_major s gt
    exact got_spare pos s (by omega)
  rwa [←sameGoal]

/-- Independent centers subject to both side budgets, on every actual prefix. -/
def LocalCheck (k t T : ℕ) (e : Case k) :=
  ∃ Q : Board (Rows k), dist ∅ Q≤t ∧ ∀ f, same (stream k) t e f →
    dist Q (ideal (direction f))≤T-t

theorem every_prefix (pos : 0<k) (e : Case k) (le : t≤10*k+1) :
    LocalCheck k t (10*k+1) e := by
  by_cases small : t≤k
  · refine ⟨∅,by simp [self_dist],?_⟩
    intro f _
    simp only [dist,empty_sdiff,card_empty,sdiff_empty,zero_add,size,row_size]
    omega
  by_cases mid : t≤7*k+1
  · obtain ⟨Q,n,g⟩ := soon pos e (by omega) mid
    refine ⟨Q,by simp [dist,n],?_⟩
    intro f s
    have m := (rise Q _ _ (g _ s)).trans (errors_only f)
    have cost := accounting Q (ideal (direction f))
    rw [size,row_size,n] at cost
    omega
  obtain ⟨Q,sub,n⟩ := exists_subset_card_eq
    (min_le_right t (ideal (direction e)).card)
  refine ⟨Q,by simp [dist,n],?_⟩
  intro f s
  rw [←got_all pos s (by omega)]
  have cost := accounting Q (ideal (direction e))
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,n,size,row_size] at cost
  omega

open scoped Classical
theorem protected_stream (pos : 0<k) (enough : 11*k+1≤T) :
    Secure (stream k) 1 T := by
  apply achieves (by decide)
  refine ⟨by rw [row_size,Nat.one_mul];omega,?_⟩
  intro e i _
  rw [Nat.one_mul]
  by_cases early : i≤3*k
  · exact (Nat.sub_le _ _).trans (by rw [row_size];omega)
  by_cases later : 7*k+1≤i
  · have single : Fits (cell (stream k) e i) (ideal (direction e)) 0 := by
      intro w m
      obtain ⟨f,g,rfl⟩ := (mem_filter.mp m).2
      have eq := got_all pos g later
      subst f
      exact (self_dist _).le
    rw [zero_center ⟨_,member _ _ _⟩ single]
    omega
  have sub : rightLit k e.spare⊆flats (cell (stream k) e i) := by
    intro p m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    apply (in_flats _ _).mpr
    intro w h
    obtain ⟨f,g,rfl⟩ := (mem_filter.mp h).2
    exact (belongs _ _ _).mpr (got_spare pos g (by omega)).symm
  have low := card_le_card sub
  rw [right_size] at low
  rw [width,row_size]
  omega

theorem actual_iff (pos : 0<k) :
    ((∃ z, EndB (stream k) 1 T z) ↔ 11*k+1≤T) ∧
    (Secure (stream k) 1 T ↔ 11*k+1≤T) := by
  constructor
  · refine ⟨fun ⟨_,h⟩ => collision h,fun enough => ?_⟩
    obtain ⟨z,h,_⟩ := protected_stream pos enough
    exact ⟨z,h⟩
  exact ⟨fun ⟨_,h,_⟩ => collision h,protected_stream pos⟩

#print axioms left_size
#print axioms right_size
#print axioms errors_only
#print axioms soon
#print axioms every_prefix
#print axioms protected_stream
#print axioms actual_iff
end Reveal
