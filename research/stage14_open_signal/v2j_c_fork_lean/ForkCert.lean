import Init

/-! Finite, same-word comparisons only. The observable projection is checked after
each symbol; a scalar exceeds tolerance only when the absolute gap is strictly larger.
All definitions use Lean's bundled Init. -/
namespace ForkCert

def gap (x y : Nat) : Nat := (x - y) + (y - x)

def close (ε x y : Nat) : Prop := gap x y ≤ ε

theorem gap_symm (x y : Nat) : gap x y = gap y x := Nat.add_comm _ _

theorem tolerance_nontransitive :
    close 1 0 1 ∧ close 1 1 2 ∧ ¬close 1 0 2 := by
  unfold close gap
  decide

theorem away_from_boundary :
    gap 0 3 < 4 ∧ gap 3 6 < 4 ∧ 4 < gap 0 6 := by
  unfold gap
  decide

structure Machine (S A V : Type) where
  step : S → A → S
  emit : S → A → Nat
  view : S → V

namespace Machine

variable {S A V : Type} (M : Machine S A V) (ε : Nat)

def reject (s t : S) (a : A) : Prop :=
  ε < gap (M.emit s a) (M.emit t a) ∨
  M.view (M.step s a) ≠ M.view (M.step t a)

def fails : S → S → List A → Prop
  | _, _, [] => False
  | s, t, a :: w => M.reject ε s t a ∨ fails (M.step s a) (M.step t a) w

theorem same_state (s : S) (w : List A) : ¬M.fails ε s s w := by
  induction w generalizing s with
  | nil => simp [fails]
  | cons a w ih => simp [fails, reject, gap, ih]

theorem swapped (s t : S) (w : List A) :
    M.fails ε s t w ↔ M.fails ε t s w := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih =>
    simp only [fails, reject]
    rw [gap_symm, ne_comm, ih]

end Machine

inductive Act where
  | a | b
inductive State where
  | z | o | t
  deriving DecidableEq

open Act State

def move : State → Act → State
  | z, a => o
  | o, a => t
  | t, a => z
  | t, b => z
  | s, b => s

def score : State → Act → Nat
  | _, a => 1
  | z, b => 0
  | o, b => 1
  | t, b => 2

def tri : Machine State Act Unit := ⟨move, score, fun _ => ()⟩

theorem aab_fails : tri.fails 1 z o [a,a,b] := by
  simp [Machine.fails, Machine.reject, tri, gap, score, move]

theorem shorter_safe (w : List Act) (h : w.length < 3) :
    ¬tri.fails 1 z o w := by
  cases w with
  | nil => simp [Machine.fails]
  | cons i w =>
    cases w with
    | nil => cases i <;> simp [Machine.fails, Machine.reject, tri, gap, score, move]
    | cons j w =>
      cases w with
      | nil => cases i <;> cases j <;>
          simp [Machine.fails, Machine.reject, tri, gap, score, move]
      | cons k w => simp only [List.length_cons] at h; omega

theorem aab_shortest :
    tri.fails 1 z o [a,a,b] ∧ ∀ v, tri.fails 1 z o v → [a,a,b].length ≤ v.length := by
  refine ⟨aab_fails, ?_⟩
  intro v hv
  exact Nat.le_of_not_lt (fun h => shorter_safe v h hv)

theorem exact_b_fails : tri.fails 0 z o [b] := by
  simp [Machine.fails, Machine.reject, tri, gap, score, move]

/-! Count a pair once, even if the two runs exchange places. -/
variable {S A V : Type}

def represents (p : S × S) (x y : S) : Prop := p = (x,y) ∨ p = (y,x)

namespace Machine

variable (M : Machine S A V) (ε : Nat)

theorem transfer {x y s t : S} {p : S × S} {w : List A}
    (old : represents p s t) (new : represents p x y)
    (bad : M.fails ε x y w) : M.fails ε s t w := by
  rcases old with rfl | rfl <;> rcases new with h | h <;> cases h <;>
    first | exact bad | exact (M.swapped ε _ _ _).mp bad

theorem least_failure (s t : S) (w : List A) (bad : M.fails ε s t w) :
    ∃ u, M.fails ε s t u ∧ ∀ v, M.fails ε s t v → u.length ≤ v.length := by
  suffices aux : ∀ n : Nat, ∀ q : List A, q.length = n → M.fails ε s t q →
      ∃ u, M.fails ε s t u ∧ ∀ v, M.fails ε s t v → u.length ≤ v.length from
    aux w.length w rfl bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q len hq
    by_cases h : ∃ v : List A, M.fails ε s t v ∧ v.length < q.length
    · obtain ⟨v, hv, shorter⟩ := h
      exact ih v.length (by omega) v rfl hv
    · exact ⟨q, hq, fun v hv => Nat.le_of_not_lt (fun lt => h ⟨v,hv,lt⟩)⟩

/-- After spending the current pair, the shortened word cannot need it again:
otherwise the direction-symmetric suffix would contradict minimality. -/
theorem consume_pairs [DecidableEq S] (w : List A) (s t : S) (pool : List (S × S))
    (vis : M.view s = M.view t)
    (bad : M.fails ε s t w)
    (least : ∀ v, M.fails ε s t v → w.length ≤ v.length)
    (cover : ∀ x y (v : List A), M.view x = M.view y → x ≠ y →
      M.fails ε x y v → v.length ≤ w.length → ∃ p ∈ pool, represents p x y) :
    w.length ≤ pool.length := by
  induction w generalizing s t pool with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    have st : s ≠ t := by
      intro h
      subst t
      exact M.same_state ε s _ bad
    obtain ⟨p,hp,rep⟩ := cover s t (a::w) vis st bad (Nat.le_refl _)
    have pos := List.length_pos_of_mem hp
    by_cases detected : M.reject ε s t a
    · have small := least [a] (by rw [fails]; exact Or.inl detected)
      simp only [List.length_cons, List.length_nil] at small ⊢
      omega
    · have nextVis : M.view (M.step s a) = M.view (M.step t a) :=
        Classical.byContradiction (fun h => detected (Or.inr h))
      rw [fails] at bad
      have tailBad := bad.resolve_left detected
      have tailLeast : ∀ v, M.fails ε (M.step s a) (M.step t a) v → w.length ≤ v.length := by
        intro v hv
        have l := least (a::v) (by rw [fails]; exact Or.inr hv)
        simpa only [List.length_cons, Nat.succ_le_succ_iff] using l
      have tailBound := ih (M.step s a) (M.step t a) (pool.erase p) nextVis tailBad tailLeast
        (by
          intro x y v vVis ne bv len
          obtain ⟨r,hr,rr⟩ := cover x y v vVis ne bv (by simp only [List.length_cons]; omega)
          have diff : r ≠ p := by
            intro eq
            subst r
            have absurdLen := least v (M.transfer ε rep rr bv)
            simp only [List.length_cons] at absurdLen
            omega
          exact ⟨r, (List.mem_erase_of_ne diff).mpr hr, rr⟩)
      rw [List.length_erase_of_mem hp] at tailBound
      simp only [List.length_cons]
      omega

/-- An explicit finite list covering all distinct same-view unordered pairs
bounds the length of a shortest counterexample. No transitivity is assumed. -/
theorem finite_pair_bound [DecidableEq S] (pool : List (S × S))
    (cover : ∀ x y, M.view x = M.view y → x ≠ y → ∃ p ∈ pool, represents p x y)
    (s t : S) (vis : M.view s = M.view t)
    (w : List A) (bad : M.fails ε s t w) :
    ∃ v, M.fails ε s t v ∧ v.length ≤ pool.length := by
  obtain ⟨v,hv,least⟩ := M.least_failure ε s t w bad
  exact ⟨v, hv, M.consume_pairs ε v s t pool vis hv least
    (fun x y _ same ne _ _ => cover x y same ne)⟩

end Machine

/-! Turn the list bound into an explicit sum over visible fibres. Duplicates in
a fibre only enlarge the bound; the count is sharp as a capacity for true
duplicate-free fibre lists. No Fintype or external library is required. -/

def choose2 : Nat → Nat
  | 0 => 0
  | n+1 => n + choose2 n

theorem choose2_twice (n : Nat) : 2 * choose2 n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose2, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega

def pairs : List S → List (S × S)
  | [] => []
  | s::ss => (ss.map (fun t => (s,t))) ++ pairs ss

theorem pair_count (xs : List S) : (pairs xs).length = choose2 xs.length := by
  induction xs with
  | nil => rfl
  | cons s ss ih => simp [pairs, choose2, ih]

theorem pair_covered {x y : S} (xs : List S) (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    ∃ p ∈ pairs xs, represents p x y := by
  induction xs with
  | nil => simp at hx
  | cons s ss ih =>
    rw [pairs]
    rcases List.mem_cons.mp hx with rfl|xt
    · have yt := (List.mem_cons.mp hy).resolve_left (Ne.symm ne)
      exact ⟨(x,y), List.mem_append_left _ (List.mem_map.mpr ⟨y,yt,rfl⟩), Or.inl rfl⟩
    · rcases List.mem_cons.mp hy with rfl|yt
      · exact ⟨(y,x), List.mem_append_left _ (List.mem_map.mpr ⟨x,xt,rfl⟩), Or.inr rfl⟩
      · obtain ⟨p,hp,rep⟩ := ih xt yt
        exact ⟨p,List.mem_append_right _ hp,rep⟩

theorem pool_count (groups : List (List S)) :
    (groups.flatMap pairs).length = (groups.map (fun g => choose2 g.length)).sum := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [pair_count, ih]

theorem join_choose2 (i j : Nat) :
    choose2 (i+1) + choose2 (j+1) + i*j = choose2 (i+j+1) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [Nat.mul_add, Nat.mul_add, choose2_twice, choose2_twice, choose2_twice]
  simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul]
  rw [Nat.mul_comm j i]
  omega

theorem fibre_cost (groups : List (List S))
    (pos : ∀ g ∈ groups, 0 < g.length) :
    groups.length ≤ (groups.map List.length).sum ∧
    (groups.map (fun g => choose2 g.length)).sum ≤
       choose2 ((groups.map List.length).sum - groups.length + 1) := by
  induction groups with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons g gs ih =>
    obtain ⟨many,bound⟩ := ih (fun h hh => pos h (List.mem_cons_of_mem _ hh))
    have gp := pos g (by simp)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have eq := join_choose2 (g.length-1) ((gs.map List.length).sum-gs.length)
    rw [show g.length-1+1=g.length by omega,
        show g.length-1+((gs.map List.length).sum-gs.length)+1 =
            g.length+(gs.map List.length).sum-(gs.length+1)+1 by omega] at eq
    omega

theorem Machine.fibre_bound [DecidableEq S] (M : Machine S A V) (ε : Nat)
    (groups : List (List S))
    (pos : ∀ g ∈ groups, 0 < g.length)
    (cover : ∀ x y, M.view x = M.view y → x ≠ y → ∃ g ∈ groups, x ∈ g ∧ y ∈ g)
    (s t : S) (vis : M.view s = M.view t) (w : List A) (bad : M.fails ε s t w) :
    ∃ v, M.fails ε s t v ∧
       v.length ≤ (groups.map (fun g => choose2 g.length)).sum ∧
       v.length ≤ choose2 ((groups.map List.length).sum - groups.length + 1) := by
  have pool : ∀ x y, M.view x = M.view y → x ≠ y →
      ∃ p ∈ groups.flatMap pairs, represents p x y := by
    intro x y same ne
    obtain ⟨g,hg,hx,hy⟩ := cover x y same ne
    obtain ⟨p,hp,rep⟩ := pair_covered g hx hy ne
    exact ⟨p,List.mem_flatMap.mpr ⟨g,hg,hp⟩,rep⟩
  obtain ⟨v,hv,small⟩ := M.finite_pair_bound ε (groups.flatMap pairs) pool s t vis w bad
  rw [pool_count] at small
  exact ⟨v,hv,small,Nat.le_trans small (fibre_cost groups pos).2⟩

/-- Every distinguishable pair in the explicit three-state system is detected
within three symbols. Together with aab_shortest this realizes the upper bound. -/
theorem three_cover_bound (x y : State) (w : List Act) (bad : tri.fails 1 x y w) :
    ∃ v, tri.fails 1 x y v ∧ v.length ≤ 3 := by
  let allStates := [z,o,t]
  have mem : ∀ u : State, u ∈ allStates := by
    intro u
    cases u <;> simp [allStates]
  obtain ⟨v,hv,small,_⟩ := tri.fibre_bound 1 [allStates]
    (by simp [allStates])
    (fun s r _ _ => ⟨allStates,by simp,mem s,mem r⟩)
    x y rfl w bad
  exact ⟨v,hv,small⟩

def scaled : Machine State Act Unit :=
  {tri with emit := fun s i => 3 * score s i}

theorem scaled_reject (x y : State) (i : Act) :
    gap (scaled.emit x i) (scaled.emit y i) ≠ 4 ∧
    (scaled.reject 4 x y i ↔ tri.reject 1 x y i) := by
  cases x <;> cases y <;> cases i <;>
    simp [Machine.reject, scaled, tri, gap, score, move]

theorem scaled_all_words (x y : State) (w : List Act) :
    scaled.fails 4 x y w ↔ tri.fails 1 x y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    rw [Machine.fails, Machine.fails, (scaled_reject x y i).2, ih]
    rfl

theorem scaled_shortest :
    scaled.fails 4 z o [a,a,b] ∧
    ∀ v, scaled.fails 4 z o v → [a,a,b].length ≤ v.length := by
  exact ⟨(scaled_all_words z o _).mpr aab_fails,
    fun v hv => aab_shortest.2 v ((scaled_all_words z o v).mp hv)⟩

#print axioms gap_symm
#print axioms tolerance_nontransitive
#print axioms away_from_boundary
#print axioms Machine.same_state
#print axioms Machine.swapped
#print axioms aab_fails
#print axioms shorter_safe
#print axioms aab_shortest
#print axioms exact_b_fails
#print axioms Machine.transfer
#print axioms Machine.least_failure
#print axioms Machine.consume_pairs
#print axioms Machine.finite_pair_bound
#print axioms choose2_twice
#print axioms pair_count
#print axioms pair_covered
#print axioms pool_count
#print axioms join_choose2
#print axioms fibre_cost
#print axioms Machine.fibre_bound
#print axioms three_cover_bound
#print axioms scaled_reject
#print axioms scaled_all_words
#print axioms scaled_shortest

end ForkCert
