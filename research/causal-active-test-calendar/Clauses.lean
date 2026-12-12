import ExtraTick
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k g : ℕ}

/-- T j b i means the j-th variable, set to b, satisfies a literal of
clause i. Clauses are labelled by k-bit addresses. -/
abbrev Table (k g : ℕ) := Fin g → Bool → Addr k → Prop

def Satisfiable (T : Table k g) := ∃ σ : Fin g → Bool, ∀ i, ∃ j, T j (σ j) i
def LiveClauses (T : Table k g) := ∀ i, ∃ j b, T j b i

noncomputable def tile (T : Table k g) (j : Fin g) (b : Bool) :=
  univ.filter (T j b)

def formula (T : Table k g) : Calendar k :=
  ⟨g,fun r G => ∃ j : Fin g, j.val=r ∧ ∃ b, G=tile T j b⟩

theorem hit_tile (T : Table k g) (j : Fin g) (b : Bool) (i : Addr k) :
    i∈tile T j b ↔ T j b i := by simp [tile]

theorem local_clauses (T : Table k g) : available (formula T) ↔ LiveClauses T := by
  constructor
  · intro ok i
    obtain ⟨r,_,G,⟨j,_,b,e⟩,m⟩ := ok i
    subst G
    exact ⟨j,b,(hit_tile _ _ _ _).mp m⟩
  intro ok i
  obtain ⟨j,b,m⟩ := ok i
  exact ⟨j.val,j.isLt,tile T j b,⟨j,rfl,b,rfl⟩,(hit_tile _ _ _ _).mpr m⟩

theorem global_clauses (T : Table k g) : Installable (formula T) ↔ Satisfiable T := by
  constructor
  · rintro ⟨u,sel,cover⟩
    have assign (j : Fin g) : ∃ b : Bool, ∀ G, u j.val=some G → G=tile T j b := by
      cases e : u j.val with
      | none => exact ⟨false,fun _ q => by cases q⟩
      | some G =>
        obtain ⟨l,s,b,q⟩ := sel j.val j.isLt G e
        have eq : l=j := Fin.ext s
        subst l
        exact ⟨b,fun _ a => (Option.some.inj a).symm.trans q⟩
    choose σ chosen using assign
    refine ⟨σ,?_⟩
    intro i
    obtain ⟨r,m,G,e,a⟩ := cover i
    let j : Fin g := ⟨r,m⟩
    rw [chosen j G e] at a
    exact ⟨j,(hit_tile _ _ _ _).mp a⟩
  rintro ⟨σ,sat⟩
  let u : Route k := fun r =>
    if h : r<g then some (tile T ⟨r,h⟩ (σ ⟨r,h⟩)) else none
  refine ⟨u,?_,?_⟩
  · intro r m G e
    change r<g at m
    refine ⟨⟨r,m⟩,rfl,σ ⟨r,m⟩,?_⟩
    simpa [u,m] using e.symm
  intro i
  obtain ⟨j,a⟩ := sat i
  exact ⟨j.val,j.isLt,tile T j (σ j),by simp [u,j.isLt],(hit_tile _ _ _ _).mpr a⟩

theorem install_full (M : Calendar k) :
    Cover M (k+M.length+1) ↔ Installable M := by
  constructor
  · rintro ⟨v,ok,hit,_⟩
    exact ⟨v,ok,hit⟩
  rintro ⟨v,ok,hit⟩
  refine ⟨v,ok,hit,?_⟩
  have upper : gates M v≤M.length := by
    calc
      _ ≤ ∑ _j∈range M.length,(1:ℕ) := by
        apply sum_le_sum
        intro j _
        cases v j <;> simp [charge]
      _ = _ := by simp
  omega

theorem formula_cost (T : Table k g) :
    (Active (formula T) (k+2) 0 ↔ LiveClauses T) ∧
    (Switched (formula T) (k+2) 0 ↔ Satisfiable T) ∧
    (FixedRead (formula T) (k+g+1) 0 ↔ Satisfiable T) := by
  refine ⟨?_,?_,?_⟩
  · simp [adaptive_protected,local_clauses]
  · simp [switched_protected,global_clauses]
  rw [fixed_protected]
  exact (install_full (formula T)).trans (global_clauses T)

#print axioms hit_tile
#print axioms local_clauses
#print axioms global_clauses
#print axioms install_full
#print axioms formula_cost
end Reveal.Acquire
