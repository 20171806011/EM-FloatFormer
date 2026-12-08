import Decision

/-! Five frequencies, fixed physical endpoints 0 and 1. All admissible
nonnegative integer profiles are represented; the three interior values
are bounded solely by the noiseless endpoints and the adjacent-step limit. -/
namespace Dec08.Five

abbrev Site := Fin 5
abbrev Profile := Site → Nat

def near1 (a b : Nat) := a ≤ b + 1 ∧ b ≤ a + 1

def Valid (f : Profile) : Prop :=
  f 0 = 0 ∧ f 4 = 1 ∧ ∀ i : Fin 4, near1 (f i.castSucc) (f i.succ)

def energy (f : Profile) : Nat :=
  f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 + f 4 ^ 2

structure World where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq

def read (w : World) (q : Site) : Nat :=
  match q.val with
  | 0 => 0
  | 1 => w.a
  | 2 => w.b
  | 3 => w.c
  | _ => 1

def admissible (w : World) : Bool :=
  decide (w.a ≤ 1 ∧ w.b ≤ w.a+1 ∧ w.a ≤ w.b+1 ∧
          w.c ≤ w.b+1 ∧ w.b ≤ w.c+1 ∧ w.c ≤ 2)

def worlds : List World :=
  ((List.range 2).flatMap fun a =>
    (List.range 3).flatMap fun b =>
      (List.range 3).map fun c => World.mk a b c).filter admissible

theorem worlds_iff (w : World) : w ∈ worlds ↔ admissible w = true := by
  constructor
  · exact fun h => (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨?_,h⟩
    have ha := h
    simp only [admissible, decide_eq_true_eq] at ha
    exact List.mem_flatMap.mpr ⟨w.a, List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨w.b, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨w.c, List.mem_range.mpr (by omega), rfl⟩⟩⟩

theorem valid_read_iff (w : World) : Valid (read w) ↔ admissible w = true := by
  constructor
  · rintro ⟨_,_,hl⟩
    have h₀ := hl 0
    have h₁ := hl 1
    have h₂ := hl 2
    have h₃ := hl 3
    change near1 0 w.a at h₀
    change near1 w.a w.b at h₁
    change near1 w.b w.c at h₂
    change near1 w.c 1 at h₃
    simp only [admissible, decide_eq_true_eq]
    unfold near1 at *
    omega
  · simp only [admissible, decide_eq_true_eq]
    intro h
    refine ⟨rfl,rfl,?_⟩
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · change 0 ≤ w.a+1 ∧ w.a ≤ 0+1
      omega
    · change w.a ≤ w.b+1 ∧ w.b ≤ w.a+1
      omega
    · change w.b ≤ w.c+1 ∧ w.c ≤ w.b+1
      omega
    · change w.c ≤ 1+1 ∧ 1 ≤ w.c+1
      omega

theorem site_cases (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega

theorem exact_profile_class (f : Profile) : Valid f ↔ ∃ w ∈ worlds, read w = f := by
  constructor
  · intro hf
    let w := World.mk (f 1) (f 2) (f 3)
    have he : read w = f := by
      funext q
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := site_cases q
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hf.1.symm
      · rfl
      · rfl
      · rfl
      · exact hf.2.1.symm
    exact ⟨w, (worlds_iff _).mpr ((valid_read_iff _).mp (he ▸ hf)), he⟩
  · rintro ⟨w, hw, rfl⟩
    exact (valid_read_iff _).mpr ((worlds_iff _).mp hw)

def queries : List Site := List.finRange 5
def answers : List Nat := List.range 3

theorem alphabet_complete {w : World} (hw : w ∈ worlds) (q : Site) :
    q ∈ queries ∧ read w q ∈ answers := by
  refine ⟨List.mem_finRange _, List.mem_range.mpr ?_⟩
  have h := (worlds_iff w).mp hw
  simp only [admissible, decide_eq_true_eq] at h
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := site_cases q
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact Nat.zero_lt_succ _
  · change w.a < 3
    omega
  · change w.b < 3
    omega
  · change w.c < 3
    omega
  · exact (by decide : 1 < 3)

/-- Query position 3. Only the nonconstant branches use a second reading. -/
def adaptiveRule (f : Profile) : Bool :=
  match f 3 with
  | 0 => true
  | 1 => decide (f 2 ≤ 1)
  | _ => decide (f 1 = 0)

theorem rule_on_worlds : worlds.all (fun w =>
    adaptiveRule (read w) == decide (energy (read w) < 7)) = true := by decide

theorem rule_correct (f : Profile) (hf : Valid f) :
    adaptiveRule f = decide (energy f < 7) := by
  obtain ⟨w,hw,rfl⟩ := (exact_profile_class f).mp hf
  exact beq_iff_eq.mp (List.all_eq_true.mp rule_on_worlds w hw)


open Dec08.Decision

def model : Model World Site Nat where
  queries := queries
  answers := answers
  allowed := fun w q z => decide (read w q = z)
  label := fun w => decide (energy (read w) < 7)

theorem decisions :
    adapt model 1 worlds = false ∧ adapt model 2 worlds = true ∧
    fixed model 2 worlds = false ∧ fixed model 3 worlds = true := by decide

def HasTree (k : Nat) := ∃ t : Tree Site Nat k, Solves model worlds t

def HasPlan (k : Nat) := ∃ qs : List Site, qs.length ≤ k ∧ Decodes model worlds qs

theorem fixed_semantics (k : Nat) : fixed model k worlds = true ↔ HasPlan k := by
  rw [fixed_iff_plan]
  constructor
  · rintro ⟨qs,hl,_,hd⟩
    exact ⟨qs,hl,hd⟩
  · rintro ⟨qs,hl,hd⟩
    exact ⟨qs,hl,fun q _ => List.mem_finRange q,hd⟩

theorem minimax_costs : (HasTree 2 ∧ ¬ HasTree 1) ∧ (HasPlan 3 ∧ ¬ HasPlan 2) := by
  obtain ⟨h1,h2,f2,f3⟩ := decisions
  exact ⟨⟨(adapt_iff_tree model 2 worlds).mp h2, fun h => Bool.noConfusion
            (h1.symm.trans ((adapt_iff_tree model 1 worlds).mpr h))⟩,
         ⟨(fixed_semantics 3).mp f3, fun h => Bool.noConfusion
            (f2.symm.trans ((fixed_semantics 2).mpr h))⟩⟩

#print axioms worlds_iff
#print axioms valid_read_iff
#print axioms site_cases
#print axioms exact_profile_class
#print axioms alphabet_complete
#print axioms rule_on_worlds
#print axioms rule_correct
#print axioms decisions
#print axioms fixed_semantics
#print axioms minimax_costs
end Dec08.Five
