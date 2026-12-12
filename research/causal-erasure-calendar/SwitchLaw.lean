import CalendarLaw
namespace Reveal.Acquire
open Finset
open scoped Classical
variable {k R L : ℕ} {M : Calendar k} {v : Route k}

/-- An installed early test can be skipped after hearing previous answers.
Its identity at that slot, when used, cannot be changed. Header and tail
slots have at most one available real test by construction. -/
def Masked (M : Calendar k) (v : Route k) (p : Choice (World k) (Gate k)) :=
  ∀ x j, j<M.length → ∀ G, extract p x j=some G → v j=some G

def Switched (M : Calendar k) (R L : ℕ) :=
  ∃ v, selectable M v ∧ ∃ p, Masked M v p ∧ Deploy M R L p

def Installable (M : Calendar k) :=
  ∃ v, selectable M v ∧ ∀ i, sees M v i

theorem mask_cover (ok : Switched M R 0) : Installable M := by
  obtain ⟨v,m,p,s,d⟩ := ok
  refine ⟨v,m,?_⟩
  intro i
  obtain ⟨j,h,G,e,a⟩ := early_read d i
  exact ⟨j,h,G,s _ _ h _ e,a⟩

theorem retain_one (hit : ∀ i, sees M v i) (i : Addr k) :
    ∃ w, (∀ j, j<M.length → ∀ G, w j=some G → v j=some G) ∧
      sees M w i ∧ gates M w=1 := by
  obtain ⟨j,m,G,e,g⟩ := hit i
  let w : Route k := fun r => if r=j then some G else none
  refine ⟨w,?_,⟨j,m,G,by simp [w],g⟩,?_⟩
  · intro r _ H p
    by_cases a : r=j
    · subst r
      have eq : G=H := by simpa [w] using p
      rwa [←eq]
    simp [w,a] at p
  calc
    _ = ∑ r∈range M.length, (if r=j then 1 else 0) :=
      sum_congr rfl fun r _ => by by_cases e : r=j <;> simp [w,e,charge]
    _ = 1 := by simp [m]

theorem masked_clean (room : k+2≤R) (built : Installable M) (L : ℕ) :
    Switched M R L := by
  obtain ⟨v,ok,hit⟩ := built
  choose u sub seen price using retain_one hit
  have allow : ∀ i, selectable M (u i) :=
    fun i j h G e => ok _ h _ (sub i j h G e)
  refine ⟨v,ok,plan M u false,?_,loosen (clean_deploy allow seen ?_) L⟩
  · intro x j m G e
    apply sub x.1 j m G
    simpa [extract,plan,close,m] using e
  intro i
  rw [price]
  exact room

theorem fixed_to_switch (fixed : FixedRead M R L) : Switched M R L := by
  obtain ⟨p,constant,g⟩ := fixed
  let y := quiet (k:=k) (fun _ => false)
  refine ⟨extract p y,route_legal g y,p,?_,g⟩
  intro x j _ G e
  exact (constant y x (k+j)).trans e

theorem switched_calendar (M : Calendar k) (R L : ℕ) :
    Switched M R L ↔ k+2≤R ∧ (Installable M ∨ (3≤M.length ∧ 1≤L)) := by
  constructor
  · rintro ⟨v,m,p,s,d⟩
    refine ⟨total_floor d,?_⟩
    rcases repair_or_clean d with long|clean
    · exact Or.inr long
    exact Or.inl (mask_cover ⟨v,m,p,s,clean⟩)
  rintro ⟨room,full|⟨long,pos⟩⟩
  · exact masked_clean room full L
  exact fixed_to_switch (repair_achieved long pos room)

theorem switched_protected (M : Calendar k) (R : ℕ) :
    Switched M R 0 ↔ k+2≤R ∧ Installable M := by
  simp [switched_calendar]

#print axioms mask_cover
#print axioms retain_one
#print axioms masked_clean
#print axioms fixed_to_switch
#print axioms switched_calendar
#print axioms switched_protected
end Reveal.Acquire
