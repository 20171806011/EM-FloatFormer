import Std

/- A first reading `z` can determine a sheet but has the same set of possible
   values `pre i t` at the two signs of a fixed amplitude `t`.  The encoder
   sees all of `z` and cannot see `q`.  At a label and a query, the selector
   must commit to ONE action before seeing the second reading `y`. -/
namespace M5Fold

variable {I T Z Q A Y : Type}

/-- Each label stores one action tuple. Every sheet must be served by a
    single label simultaneously at all late queries. -/
def Cover (k : Nat) (good : I → Q → A → Prop) : Prop :=
  ∃ menu : Fin k → Q → A, ∀ i, ∃ m, ∀ q, good i q (menu m q)

/-- The selector attached to the actual first-reading label always chooses a
    good action. `enc` may use every bit of the noisy first reading. -/
def Routes {k : Nat} (pre : I → T → Z → Prop) (good : I → Q → A → Prop)
    (enc : Z → Fin k) (menu : Fin k → Q → A) : Prop :=
  ∀ i t z, pre i t z → ∀ q, good i q (menu (enc z) q)

/-- Recover the sign against every admissible noise realization at this
    amplitude. The decoder only sees the retained label, query and new read. -/
def ExactAt {k : Nat} (pre : I → T → Z → Prop)
    (ret : I → T → Q → A → Bool → Y → Prop) (t : T)
    (enc : Z → Fin k) (menu : Fin k → Q → A) (dec : Fin k → Q → Y → Bool) : Prop :=
  ∀ i z, pre i t z → ∀ q sign y, ret i t q (menu (enc z) q) sign y →
    dec (enc z) q y = sign

/-- Construct a protocol from a tuple cover. Pick once per sheet, then apply
    this assignment to the observed sheet. It is independent of the query. -/
theorem routing_of_cover {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} (sheet : Z → I)
    (sheet_ok : ∀ i t z, pre i t z → sheet z = i) (hc : Cover k good) :
    ∃ (enc : Z → Fin k) (menu : Fin k → Q → A), Routes pre good enc menu := by
  obtain ⟨menu, hmenu⟩ := hc
  let enc := fun z => Classical.choose (hmenu (sheet z))
  refine ⟨enc, menu, ?_⟩
  intro i t z hz q
  have h := Classical.choose_spec (hmenu (sheet z)) q
  rw [← sheet_ok i t z hz]
  exact h

/-- Even if the encoder chooses labels as a function of the measured
    magnitude, one common first observation per sheet yields a tuple cover. -/
theorem cover_of_routing {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {t : T} (exists_pre : ∀ i, ∃ z, pre i t z)
    {enc : Z → Fin k} {menu : Fin k → Q → A} (h : Routes pre good enc menu) :
    Cover k good := by
  refine ⟨menu, ?_⟩
  intro i
  obtain ⟨z, hz⟩ := exists_pre i
  exact ⟨enc z, h i t z hz⟩

/-- Shared decoder for the UPWARD direction. It must work across all good
    sheets which can reach this action; sheet-specific inverses alone do not
    imply existence of this `read`. -/
theorem exactAt_of_routing {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {ret : I → T → Q → A → Bool → Y → Prop} {t : T}
    {enc : Z → Fin k} {menu : Fin k → Q → A} (h : Routes pre good enc menu)
    (read : Q → A → Y → Bool)
    (read_ok : ∀ i q a, good i q a → ∀ s y, ret i t q a s y → read q a y = s) :
    ExactAt pre ret t enc menu (fun m q => read q (menu m q)) := by
  intro i z hz q sign y hy
  exact read_ok i q _ (h i t z hz q) sign y hy

/-- A single sign-colliding amplitude forces every successful protocol to
    provide a whole-cell stable tuple. Lower bound needs no sheet identifier
    and permits arbitrary magnitude-dependent encoders. -/
theorem cover_of_exactAt {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {ret : I → T → Q → A → Bool → Y → Prop} {t : T}
    (exists_pre : ∀ i, ∃ z, pre i t z)
    (bad_meet : ∀ i q a, ¬ good i q a → ∃ y, ret i t q a false y ∧ ret i t q a true y)
    {enc : Z → Fin k} {menu : Fin k → Q → A} {dec : Fin k → Q → Y → Bool}
    (h : ExactAt pre ret t enc menu dec) : Cover k good := by
  refine ⟨menu, ?_⟩
  intro i
  obtain ⟨z, hz⟩ := exists_pre i
  refine ⟨enc z, ?_⟩
  intro q
  apply Classical.byContradiction
  intro hbad
  obtain ⟨y, hf, ht⟩ := bad_meet i q _ hbad
  have hf' := h i z hz q false y hf
  have ht' := h i z hz q true y ht
  exact Bool.noConfusion (hf'.symm.trans ht')

/-- Matching upper and lower message budgets for sign recovery on a slice. -/
theorem exactAt_iff_cover {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {ret : I → T → Q → A → Bool → Y → Prop} {t : T}
    (sheet : Z → I) (sheet_ok : ∀ i u z, pre i u z → sheet z = i)
    (exists_pre : ∀ i, ∃ z, pre i t z) (read : Q → A → Y → Bool)
    (read_ok : ∀ i q a, good i q a → ∀ s y, ret i t q a s y → read q a y = s)
    (bad_meet : ∀ i q a, ¬ good i q a → ∃ y, ret i t q a false y ∧ ret i t q a true y) :
    (∃ (enc : Z → Fin k) (menu : Fin k → Q → A) (dec : Fin k → Q → Y → Bool),
       ExactAt pre ret t enc menu dec) ↔ Cover k good := by
  constructor
  · rintro ⟨enc, menu, dec, h⟩
    exact cover_of_exactAt exists_pre bad_meet h
  · intro hc
    obtain ⟨enc, menu, h⟩ := routing_of_cover sheet sheet_ok hc
    exact ⟨enc, menu, _, exactAt_of_routing h read read_ok⟩

/-- One protocol works over the entire chosen amplitude range if the common
    good decoder works there. Only a single colliding slice is needed for the
    converse. In bounded noise, the range must itself permit sign recovery. -/
theorem uniform_iff_cover {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {ret : I → T → Q → A → Bool → Y → Prop} {t₀ : T}
    (sheet : Z → I) (sheet_ok : ∀ i t z, pre i t z → sheet z = i)
    (exists_pre : ∀ i, ∃ z, pre i t₀ z) (read : Q → A → Y → Bool)
    (read_ok : ∀ i t q a, good i q a → ∀ s y, ret i t q a s y → read q a y = s)
    (bad_meet : ∀ i q a, ¬ good i q a → ∃ y, ret i t₀ q a false y ∧ ret i t₀ q a true y) :
    (∃ (enc : Z → Fin k) (menu : Fin k → Q → A) (dec : Fin k → Q → Y → Bool),
       ∀ t, ExactAt pre ret t enc menu dec) ↔ Cover k good := by
  constructor
  · rintro ⟨enc, menu, dec, h⟩
    exact cover_of_exactAt exists_pre bad_meet (h t₀)
  · intro hc
    obtain ⟨enc, menu, h⟩ := routing_of_cover sheet sheet_ok hc
    exact ⟨enc, menu, _, fun t => exactAt_of_routing h read (fun i => read_ok i t)⟩

/-- Failure of the cover gives an actual identical two-sign transcript for
    every encoder and menu, independent of any loss function or decoder. -/
theorem collision_of_no_cover {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {ret : I → T → Q → A → Bool → Y → Prop} {t : T}
    (exists_pre : ∀ i, ∃ z, pre i t z)
    (bad_meet : ∀ i q a, ¬ good i q a → ∃ y, ret i t q a false y ∧ ret i t q a true y)
    (hc : ¬ Cover k good) (enc : Z → Fin k) (menu : Fin k → Q → A) :
    ∃ i z q y, pre i t z ∧ ret i t q (menu (enc z) q) false y ∧
      ret i t q (menu (enc z) q) true y := by
  apply Classical.byContradiction
  intro hn
  apply hc
  refine ⟨menu, ?_⟩
  intro i
  obtain ⟨z, hz⟩ := exists_pre i
  refine ⟨enc z, ?_⟩
  intro q
  apply Classical.byContradiction
  intro hbad
  obtain ⟨y, hf, ht⟩ := bad_meet i q _ hbad
  exact hn ⟨i, z, q, y, hz, hf, ht⟩

/-- Deterministic worst-case accuracy for a possibly real-valued answer.
    `accept` can, for instance, describe a ball about the true target. -/
def Accurate {D : Type} {k : Nat} (pre : I → T → Z → Prop)
    (ret : I → T → Q → A → Bool → Y → Prop) (accept : I → T → Q → Bool → D → Prop)
    (enc : Z → Fin k) (menu : Fin k → Q → A) (dec : Fin k → Q → Y → D) : Prop :=
  ∀ i t z, pre i t z → ∀ q sign y, ret i t q (menu (enc z) q) sign y →
    accept i t q sign (dec (enc z) q y)

/-- The covering threshold also exactly characterizes a uniform error budget
    whenever good reads achieve it and the accuracy requirements at the two
    signs of one colliding slice are disjoint. Close to zero the upper bound
    only needs accuracy; sign recovery there is unnecessary. -/
theorem accurate_iff_cover {D : Type} {k : Nat} {good : I → Q → A → Prop}
    {pre : I → T → Z → Prop} {ret : I → T → Q → A → Bool → Y → Prop}
    {accept : I → T → Q → Bool → D → Prop} {t₀ : T}
    (sheet : Z → I) (sheet_ok : ∀ i t z, pre i t z → sheet z = i)
    (exists_pre : ∀ i, ∃ z, pre i t₀ z) (read : Q → A → Y → D)
    (read_ok : ∀ i t q a, good i q a → ∀ s y, ret i t q a s y → accept i t q s (read q a y))
    (bad_meet : ∀ i q a, ¬ good i q a → ∃ y, ret i t₀ q a false y ∧ ret i t₀ q a true y)
    (disjoint : ∀ i q d, ¬ (accept i t₀ q false d ∧ accept i t₀ q true d)) :
    (∃ (enc : Z → Fin k) (menu : Fin k → Q → A) (dec : Fin k → Q → Y → D),
       Accurate pre ret accept enc menu dec) ↔ Cover k good := by
  constructor
  · rintro ⟨enc, menu, dec, h⟩
    apply Classical.byContradiction
    intro hc
    obtain ⟨i, z, q, y, hz, hf, ht⟩ := collision_of_no_cover exists_pre bad_meet hc enc menu
    exact disjoint i q _ ⟨h i t₀ z hz q false y hf, h i t₀ z hz q true y ht⟩
  · intro hc
    obtain ⟨enc, menu, h⟩ := routing_of_cover sheet sheet_ok hc
    refine ⟨enc, menu, fun m q => read q (menu m q), ?_⟩
    intro i t z hz q s y hy
    exact read_ok i t q _ (h i t z hz q) s y hy

#print axioms routing_of_cover
#print axioms cover_of_routing
#print axioms exactAt_of_routing
#print axioms cover_of_exactAt
#print axioms exactAt_iff_cover
#print axioms uniform_iff_cover
#print axioms collision_of_no_cover
#print axioms accurate_iff_cover

end M5Fold
