import Dictionary

/-!
A support-vector criterion with a finite dictionary for all histories.
R is the collection of rows available using ONE pair of fixed post-read
libraries. A different library for each row would be a different theorem.
The proof does not require disjoint images or disjoint certificates.
-/
noncomputable section
namespace Twin

variable {A J R M : Type}

structure Pull (A J : Type) where
  score : J → List A → ℝ
  via : A → J → J
  shrink : Shrink (A × J)
  pull : ∀ a j w, score j (a::w) = shrink.go (a,j) (score (via a j) w)

structure Online (A M R : Type) where
  init : M
  next : M → A → M
  out : M → R

def Online.run (C : Online A M R) : List A → M
  | [] => C.init
  | a::w => C.next (C.run w) a

namespace Pull
variable (P : Pull A J) (C : Online A M R) (b : R → J → ℝ)

def works : Prop := ∀ w j, P.score j w ≤ b (C.out (C.run w)) j

def reached (C : Online A M R) (m : M) : Prop := ∃ w, C.run w = m

def fiber (m : M) (j : J) : Set ℝ :=
  {x | ∃ w, C.run w = m ∧ P.score j w = x}

def top (m : M) (j : J) : ℝ := sSup (P.fiber C m j)

variable {P C b}

theorem present (P : Pull A J) {m : M} (hm : reached C m) (j : J) :
    (P.fiber C m j).Nonempty := by
  obtain ⟨w,hw⟩ := hm
  exact ⟨_,w,hw,rfl⟩

theorem at_most (h : P.works C b) (m : M) (j : J) : b (C.out m) j ∈ upperBounds (P.fiber C m j) := by
  rintro _ ⟨w,rfl,rfl⟩
  exact h w j

theorem top_le (h : P.works C b) {m : M} (hm : reached C m) (j : J) :
    P.top C m j ≤ b (C.out m) j :=
  csSup_le (P.present hm j) (at_most h m j)

theorem le_top (h : P.works C b) (w : List A) (j : J) :
    P.score j w ≤ P.top C (C.run w) j :=
  le_csSup (s := P.fiber C (C.run w) j) ⟨_, at_most h _ _⟩ ⟨w,rfl,rfl⟩

theorem push (h : P.works C b) {m : M} (hm : reached C m) (a : A) (j : J) :
    P.shrink.go (a,j) (P.top C m (P.via a j)) ≤ P.top C (C.next m a) j := by
  let s := P.top C m (P.via a j)
  let t := P.top C (C.next m a) j
  let f := P.shrink.go (a,j)
  have hx : s ≤ s + t - f s := by
    refine csSup_le (P.present hm _) ?_
    rintro x ⟨w,hw,hx⟩
    have hl : f x ≤ t := by
      have hy := le_top h (a::w) j
      rw [P.pull,Online.run,hw,hx] at hy
      exact hy
    have hs : x ≤ s := by
      have hy := le_top h w (P.via a j)
      rw [hw,hx] at hy
      exact hy
    have hm' : f s - f x ≤ s - x := P.shrink.nonexp (a,j) hs
    linarith only [hl,hm']
  change f s ≤ t
  linarith only [hx]

variable (P C)

def sources (m : M) : Set (Option (A × M)) :=
  {e | match e with
  | none => C.init = m
  | some (a,n) => reached C n ∧ C.next n a = m}

def contribution (j : J) : Option (A × M) → ℝ
  | none => P.score j []
  | some (a,n) => P.shrink.go (a,j) (P.top C n (P.via a j))

variable {P C}

theorem source_nonempty {m : M} (hm : reached C m) : (sources C m).Nonempty := by
  obtain ⟨w,rfl⟩ := hm
  cases w with
  | nil => exact ⟨none,rfl⟩
  | cons a w => exact ⟨some (a,C.run w),⟨w,rfl⟩,rfl⟩

theorem contribution_le (h : P.works C b) {m : M} {e : Option (A × M)}
    (he : e ∈ sources C m) (j : J) :
    P.contribution C j e ≤ P.top C m j := by
  cases e with
  | none =>
    change C.init = m at he
    subst m
    exact le_top h [] j
  | some pair =>
    rcases pair with ⟨a,n⟩
    change reached C n ∧ C.next n a = m at he
    rw [←he.2]
    exact push h he.1 a j

theorem top_tight [Fintype A] [Fintype M] (h : P.works C b) {m : M}
    (hm : reached C m) (j : J) :
    ∃ e ∈ sources C m, P.top C m j = P.contribution C j e := by
  classical
  let s := Finset.univ.filter (fun e => e ∈ sources C m)
  have hs (e) : e ∈ s ↔ e ∈ sources C m := by simp [s]
  obtain ⟨f,hf⟩ := source_nonempty hm
  obtain ⟨e,hes,hbest⟩ := s.exists_max_image (P.contribution C j) ⟨f,(hs f).mpr hf⟩
  have he := (hs e).mp hes
  have hmax (t) (ht : t ∈ sources C m) := hbest t ((hs t).mpr ht)
  refine ⟨e,he,le_antisymm ?_ (contribution_le h he j)⟩
  refine csSup_le (P.present hm j) ?_
  rintro x ⟨w,hw,rfl⟩
  cases w with
  | nil => exact hmax none hw
  | cons a w =>
    rw [P.pull]
    exact (P.shrink.mono (a,j) (le_top h w (P.via a j))).trans
      (hmax (some (a,C.run w)) ⟨⟨w,rfl⟩,hw⟩)

theorem top_dictionary [Fintype A] [Fintype M] [Fintype J]
    (h : P.works C b) {m : M} (hm : reached C m) (j : J) :
    P.top C m j ∈ P.shrink.dict (fun i => P.score i []) (Fintype.card M * Fintype.card J) := by
  rw [← Fintype.card_prod]
  refine P.shrink.dictionary _ (fun p : M × J => P.top C p.1 p.2) (fun p => reached C p.1)
     ?_ (x:=(m,j)) hm
  rintro ⟨n,i⟩ hn
  obtain ⟨e,he,ht⟩ := top_tight h hn i
  cases e with
  | none => exact Or.inl ⟨i,ht⟩
  | some pair =>
    rcases pair with ⟨a,q⟩
    change reached C q ∧ C.next q a = n at he
    exact Or.inr ⟨(a,i),(q,P.via a i),he.1,ht⟩

variable (P b)

def certificate (M : Type) [Fintype M] [Fintype J] : Prop :=
  ∃ (S : Set M) (u : M → J → ℝ),
    (∀ m ∈ S, ∀ j, u m j ∈ P.shrink.dict (fun i => P.score i []) (Fintype.card M * Fintype.card J)) ∧
    (∃ t ∈ S, ∀ j, P.score j [] ≤ u t j) ∧
    (∀ m ∈ S, ∀ a : A, ∃ n ∈ S, ∀ j, P.shrink.go (a,j) (u m (P.via a j)) ≤ u n j) ∧
    (∀ m ∈ S, ∃ r : R, ∀ j, u m j ≤ b r j)

theorem finite_support [Fintype A] [Fintype M] [Fintype J] :
    (∃ C : Online A M R, P.works C b) ↔ P.certificate b M := by
  classical
  constructor
  · rintro ⟨C,h⟩
    refine ⟨{m | reached C m}, P.top C, fun _ hm j => top_dictionary h hm j,
      ⟨C.init,⟨[],rfl⟩,fun j => le_top h [] j⟩,?_,fun m hm => ⟨C.out m,top_le h hm⟩⟩
    intro m hm a
    refine ⟨C.next m a,?_,push h hm a⟩
    obtain ⟨w,hw⟩ := hm
    exact ⟨a::w,by rw [Online.run, hw]⟩
  rintro ⟨S,u,_,⟨t,ht,hs⟩,ha,hr⟩
  have a₀ : ∀ m a, ∃ n, m ∈ S → n ∈ S ∧ ∀ j, P.shrink.go (a,j) (u m (P.via a j)) ≤ u n j := by
    intro m a
    by_cases hm : m ∈ S
    · obtain ⟨n,hn⟩ := ha m hm a
      exact ⟨n,fun _ => hn⟩
    exact ⟨t,fun h => False.elim (hm h)⟩
  have r₀ : ∀ m, ∃ r, m ∈ S → ∀ j, u m j ≤ b r j := by
    intro m
    by_cases hm : m ∈ S
    · obtain ⟨r,h⟩ := hr m hm
      exact ⟨r,fun _ => h⟩
    obtain ⟨r,_⟩ := hr t ht
    exact ⟨r,fun h => False.elim (hm h)⟩
  choose a' a₁ using a₀
  choose r' r₁ using r₀
  let C : Online A M R := ⟨t,a',r'⟩
  have invariant (w : List A) : C.run w ∈ S ∧ ∀ j, P.score j w ≤ u (C.run w) j := by
    induction w with
    | nil => exact ⟨ht,hs⟩
    | cons a w ih =>
      obtain ⟨hn,hj⟩ := a₁ _ a ih.1
      refine ⟨hn,fun j => ?_⟩
      rw [P.pull]
      exact (P.shrink.mono (a,j) (ih.2 _)).trans (hj _)
  exact ⟨C,fun w j => ((invariant w).2 j).trans (r₁ _ (invariant w).1 _)⟩

end Pull
end Twin

