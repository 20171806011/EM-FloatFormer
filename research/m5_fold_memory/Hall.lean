import Std

/-!
A list-based proof of finite Hall, with explicit supplies of admissible
observation slots. Distinctness hypotheses make list lengths cardinalities.
The proof splits off a tight subfamily, or matches the first history to an
arbitrary neighbor when every nonempty proper subfamily has reserve.
-/
namespace M5.Hall

variable {H S : Type}

/-- One legal slot is assigned to each history, with no repeated slots. -/
def Matching (allowed : H → S → Bool) (hist : List H) (slots : List S) : Prop :=
  ∃ f : {x // x ∈ hist} → S,
    (∀ x, f x ∈ slots ∧ allowed x.val (f x)) ∧
    ∀ x z, f x = f z → x = z

def neighbors (allowed : H → S → Bool) (t : List H) (slots : List S) : List S :=
  slots.filter (fun y => t.any (fun x => allowed x y))

def Capacities (allowed : H → S → Bool) (hist : List H) (slots : List S) : Prop :=
  ∀ t : List H, t.Nodup → t ⊆ hist → t.length ≤ (neighbors allowed t slots).length

private theorem injection_bound [DecidableEq S]
    (xs : List H) (ys : List S) (hx : xs.Nodup)
    (f : {x // x ∈ xs} → S) (hf : ∀ x, f x ∈ ys)
    (hi : ∀ x z, f x = f z → x = z) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    let av : {x // x ∈ a :: xs} := ⟨a, by simp⟩
    let lift (x : {x // x ∈ xs}) : {x // x ∈ a :: xs} := ⟨x.val, by simp [x.property]⟩
    have subset : ∀ x, f (lift x) ∈ ys.erase (f av) := by
      intro x
      have ne : f (lift x) ≠ f av := by
        intro eq
        have same : x.val = a := congrArg Subtype.val (hi _ _ eq)
        exact (List.nodup_cons.mp hx).1 (same ▸ x.property)
      exact (List.mem_erase_of_ne ne).mpr (hf _)
    have bound := ih (ys.erase (f av)) (List.nodup_cons.mp hx).2
      (fun x => f (lift x)) subset (fun x z eq => Subtype.ext (Subtype.mk.inj (hi _ _ eq)))
    rw [List.length_erase_of_mem (hf av)] at bound
    have pos := List.length_pos_iff_exists_mem.mpr ⟨_, hf av⟩
    simp only [List.length_cons]
    omega

private theorem matching_necessary [DecidableEq S] {a : H → S → Bool}
    {xs : List H} {ys : List S} (m : Matching a xs ys) : Capacities a xs ys := by
  obtain ⟨f, good, inj⟩ := m
  intro t ht sub
  let lift (x : {x // x ∈ t}) : {x // x ∈ xs} := ⟨x.val, sub x.property⟩
  apply injection_bound t _ ht (fun x => f (lift x))
  · intro x
    exact List.mem_filter.mpr ⟨(good _).1, List.any_eq_true.mpr ⟨x.val, x.property, (good (lift x)).2⟩⟩
  · intro x z eq
    exact Subtype.ext (Subtype.mk.inj (inj _ _ eq))

private theorem combine [DecidableEq H]
    {a : H → S → Bool} {xs left right : List H} {ys ls rs : List S}
    (cover : ∀ x ∈ xs, x ∉ left → x ∈ right)
    (sl : ls ⊆ ys) (sr : rs ⊆ ys) (apart : ∀ y ∈ ls, y ∉ rs)
    (ml : Matching a left ls) (mr : Matching a right rs) : Matching a xs ys := by
  obtain ⟨f, gf, inf⟩ := ml
  obtain ⟨g, gg, ing⟩ := mr
  let merged (x : {x // x ∈ xs}) := if h : x.val ∈ left then f ⟨_, h⟩
    else g ⟨_, cover _ x.property h⟩
  refine ⟨merged, ?_, ?_⟩
  · intro x
    dsimp [merged]
    split
    · exact ⟨sl (gf _).1, (gf ⟨x.val, by assumption⟩).2⟩
    · exact ⟨sr (gg _).1, (gg ⟨x.val, cover _ x.property (by assumption)⟩).2⟩
  · intro x z eq
    dsimp [merged] at eq
    split at eq <;> split at eq
    · exact Subtype.ext (Subtype.mk.inj (inf _ _ eq))
    · exact False.elim (apart _ (gf _).1 (eq ▸ (gg _).1))
    · exact False.elim (apart _ (gf _).1 (eq.symm ▸ (gg _).1))
    · exact Subtype.ext (Subtype.mk.inj (ing _ _ eq))

private theorem neighbor_split (a : H → S → Bool) (s t : List H) (ys : List S) :
    (neighbors a (s ++ t) ys).length =
      (neighbors a s ys).length +
      (neighbors a t (ys.filter fun y => !(s.any fun x => a x y))).length := by
  induction ys with
  | nil => simp [neighbors]
  | cons y ys ih =>
    cases h : s.any (fun x => a x y) <;> cases j : t.any (fun x => a x y) <;>
      simp [neighbors, List.filter_cons, List.any_append, h, j] at * <;> omega

private theorem neighbor_restrict (a : H → S → Bool) (s t : List H) (ys : List S)
    (st : t ⊆ s) : neighbors a t (neighbors a s ys) = neighbors a t ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases h : t.any (fun x => a x y)
    · cases j : s.any (fun x => a x y) <;> simp [neighbors, List.filter_cons, h, j] at *
      <;> assumption
    · have j : s.any (fun x => a x y) = true := by
        obtain ⟨x, hx, ha⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨x, st hx, ha⟩
      simp [neighbors, List.filter_cons, h, j] at *
      exact ih

private theorem neighbor_erase [DecidableEq S] (a : H → S → Bool) (t : List H) (ys : List S)
    (y : S) : (neighbors a t ys).length ≤ (neighbors a t (ys.erase y)).length + 1 := by
  induction ys with
  | nil => simp [neighbors]
  | cons z ys ih =>
    by_cases e : z = y
    · subst z
      cases h : t.any (fun x => a x y) <;> simp [neighbors, List.filter_cons, h]
    · cases h : t.any (fun x => a x z) <;>
        simp [neighbors, List.filter_cons, h, List.erase_cons, Ne.symm e, e] at * <;> omega

private theorem matching_sufficient [DecidableEq H] [DecidableEq S] (a : H → S → Bool)
    (xs : List H) (ys : List S) (hx : xs.Nodup) (hy : ys.Nodup)
    (cap : Capacities a xs ys) : Matching a xs ys := by
  classical
  by_cases tight : ∃ s : List H, s.Nodup ∧ s ⊆ xs ∧ 0 < s.length ∧ s.length < xs.length
      ∧ s.length = (neighbors a s ys).length
  · obtain ⟨s, hs, sub, pos, shorter, full⟩ := tight
    let rest := xs.filter (fun x => decide (x ∉ s))
    let spare := ys.filter (fun y => !(s.any fun x => a x y))
    have restSub (x) (h : x ∈ rest) : x ∈ xs ∧ x ∉ s := by simpa [rest] using h
    have restShort : rest.length < xs.length := by
      obtain ⟨x, h⟩ := List.length_pos_iff_exists_mem.mp pos
      exact List.length_filter_lt_length_iff_exists.mpr ⟨x, sub h, by simpa using h⟩
    have capL : Capacities a s (neighbors a s ys) := by
      intro t ht ts
      rw [neighbor_restrict a s t ys ts]
      exact cap t ht (fun _ x => sub (ts x))
    have capR : Capacities a rest spare := by
      intro t ht ts
      have nd : (s ++ t).Nodup := by
        apply List.pairwise_append.mpr
        refine ⟨hs, ht, ?_⟩
        intro x hxs z hzt eq
        exact (restSub _ (ts hzt)).2 (eq ▸ hxs)
      have merged := cap (s ++ t) nd (by
        intro x hx'
        rcases List.mem_append.mp hx' with hl | hr
        · exact sub hl
        · exact (restSub _ (ts hr)).1)
      rw [List.length_append, neighbor_split] at merged
      dsimp [spare]
      omega
    have ml := matching_sufficient a s _ hs (List.Sublist.nodup List.filter_sublist hy) capL
    have mr := matching_sufficient a rest spare (List.Sublist.nodup List.filter_sublist hx)
      (List.Sublist.nodup List.filter_sublist hy) capR
    apply combine (left := s) (right := rest) _ _ _ _ ml mr
    · intro x h hn
      simp [rest, h, hn]
    · exact fun _ h => (List.mem_filter.mp h).1
    · exact fun _ h => (List.mem_filter.mp h).1
    · intro y hl hr
      have htrue := (List.mem_filter.mp hl).2
      have hfalse := (List.mem_filter.mp hr).2
      simp [htrue] at hfalse
  · cases xs with
    | nil => exact ⟨fun x => False.elim (by simpa using x.property), by simp, by simp⟩
    | cons x tail =>
      have one := cap [x] (by simp) (by simp)
      have someSlot : 0 < (neighbors a [x] ys).length := by simpa using one
      obtain ⟨y, yslot⟩ := List.length_pos_iff_exists_mem.mp someSlot
      have good : y ∈ ys ∧ a x y := by simpa [neighbors] using yslot
      have capTail : Capacities a tail (ys.erase y) := by
        intro t ht sub
        by_cases empty : t = []
        · simp [empty]
        have incl : t ⊆ x :: tail := fun _ h => List.mem_cons_of_mem _ (sub h)
        have shorter : t.length < (x :: tail).length := by
          have b := injection_bound t tail ht (fun z => z.val) (fun z => sub z.property)
            (fun _ _ h => Subtype.ext h)
          simp only [List.length_cons]
          omega
        have strict : t.length < (neighbors a t ys).length := by
          have lower := cap t ht incl
          have ne : t.length ≠ (neighbors a t ys).length := fun eq =>
            tight ⟨t, ht, incl, List.length_pos_iff.mpr empty, shorter, eq⟩
          omega
        have drop := neighbor_erase a t ys y
        omega
      have mr := matching_sufficient a tail _ (List.nodup_cons.mp hx).2
        (List.Nodup.erase y hy) capTail
      have ml : Matching a [x] [y] := by
        refine ⟨fun _ => y, ?_, ?_⟩
        · intro z
          have eq : z.val = x := by simpa using z.property
          simp [eq, good.2]
        · intro z w _
          apply Subtype.ext
          have h₁ : z.val = x := by simpa using z.property
          have h₂ : w.val = x := by simpa using w.property
          exact h₁.trans h₂.symm
      apply combine (left := [x]) (right := tail) _ _ _ _ ml mr
      · intro z hz h
        rcases List.mem_cons.mp hz with eq | ht
        · exact False.elim (h (by simp [eq]))
        · exact ht
      · intro z hz
        simpa [List.mem_singleton.mp hz] using good.1
      · exact List.erase_subset
      · intro z hz
        simpa [List.mem_singleton.mp hz] using hy.not_mem_erase (a := y)
termination_by xs.length
decreasing_by all_goals first | assumption | exact restShort | simp_all [List.length_cons]

/-- Finite Hall's criterion. The inequalities are over actual history subsets;
the slot supply is counted once per distinct reachable slot. -/
theorem finiteHall [DecidableEq H] [DecidableEq S] (a : H → S → Bool) (xs : List H)
    (ys : List S) (hx : xs.Nodup) (hy : ys.Nodup) :
    Matching a xs ys ↔ Capacities a xs ys :=
  ⟨matching_necessary, matching_sufficient a xs ys hx hy⟩

section Protocol

variable {M Y : Type} [DecidableEq H] [DecidableEq M] [DecidableEq Y]

/-- Each message m has one fixed action with return function read m. The
encoder sees only the history; the decoder sees the message and its return. -/
def ExactCode (read : M → H → Y) (hist : List H) (messages : List M) : Prop :=
  ∃ enc : {x // x ∈ hist} → M, ∃ dec : M → Y → Option H,
    ∀ x, enc x ∈ messages ∧ dec (enc x) (read (enc x) x.val) = some x.val

def slotsFor (messages : List M) (alphabet : M → List Y) : List (M × Y) :=
  messages.flatMap (fun m => (alphabet m).map (Prod.mk m))

def allowedSlot (read : M → H → Y) (x : H) (p : M × Y) : Bool :=
  decide (p.2 = read p.1 x)

omit [DecidableEq M] [DecidableEq Y] in
private theorem mem_slots {ms : List M} {alph : M → List Y} (p : M × Y) :
    p ∈ slotsFor ms alph ↔ p.1 ∈ ms ∧ p.2 ∈ alph p.1 := by
  rcases p with ⟨m,y⟩
  simp [slotsFor]

omit [DecidableEq M] [DecidableEq Y] in
private theorem slots_nodup (ms : List M) (alph : M → List Y)
    (hm : ms.Nodup) (ha : ∀ m ∈ ms, (alph m).Nodup) : (slotsFor ms alph).Nodup := by
  induction ms with
  | nil => simp [slotsFor]
  | cons m ms ih =>
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_, ih (List.nodup_cons.mp hm).2 (fun z hz => ha z (List.mem_cons_of_mem _ hz)), ?_⟩
    · exact (ha m (by simp)).imp (fun ne eq => ne (congrArg Prod.snd eq))
    · intro u hu v hv eq
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
      have mem := (mem_slots v).mp hv
      have fstEq : m = v.1 := congrArg Prod.fst eq
      exact (List.nodup_cons.mp hm).1 (fstEq ▸ mem.1)

omit [DecidableEq H] [DecidableEq M] in
private theorem code_matching (read : M → H → Y) (hist : List H) (ms : List M)
    (alph : M → List Y) (covered : ∀ m ∈ ms, ∀ x ∈ hist, read m x ∈ alph m) :
    ExactCode read hist ms ↔ Matching (allowedSlot read) hist (slotsFor ms alph) := by
  classical
  constructor
  · rintro ⟨enc, dec, ok⟩
    let f (x : {h // h ∈ hist}) := (enc x, read (enc x) x.val)
    refine ⟨f, ?_, ?_⟩
    · intro x
      exact ⟨(mem_slots _).mpr ⟨(ok x).1, covered _ (ok x).1 _ x.property⟩, by simp [f, allowedSlot]⟩
    · intro x z eq
      have d := congrArg (fun p : M × Y => dec p.1 p.2) eq
      change dec (enc x) (read (enc x) x.val) = dec (enc z) (read (enc z) z.val) at d
      rw [(ok x).2, (ok z).2] at d
      exact Subtype.ext (Option.some.inj d)
  · rintro ⟨f, ok, inj⟩
    let enc (x : {h // h ∈ hist}) := (f x).1
    let dec (m : M) (y : Y) := if h : ∃ x, f x = (m,y) then some h.choose.val else none
    refine ⟨enc, dec, ?_⟩
    intro x
    have eq : (f x).2 = read (enc x) x.val := by simpa [allowedSlot, enc] using (ok x).2
    have pair : f x = (enc x, read (enc x) x.val) := Prod.ext rfl eq
    have found : ∃ z, f z = (enc x, read (enc x) x.val) := ⟨x, pair⟩
    refine ⟨((mem_slots _).mp (ok x).1).1, ?_⟩
    dsimp [dec]
    rw [dif_pos found, inj _ _ (found.choose_spec.trans pair.symm)]

/-- Number of different returns reachable from t when the action of m is used. -/
def returnCount (read : M → H → Y) (alph : M → List Y) (t : List H) (m : M) : Nat :=
  ((alph m).filter (fun y => t.any (fun x => decide (y = read m x)))).length

omit [DecidableEq H] [DecidableEq M] in
private theorem neighbor_count (read : M → H → Y) (t : List H) (ms : List M)
    (alph : M → List Y) :
    (neighbors (allowedSlot read) t (slotsFor ms alph)).length =
      (ms.map (returnCount read alph t)).sum := by
  induction ms with
  | nil => simp [neighbors, slotsFor]
  | cons m ms ih =>
    simp only [neighbors, slotsFor, List.flatMap_cons, List.filter_append,
      List.length_append, List.filter_map, List.length_map, List.map_cons, List.sum_cons] at *
    rw [ih]
    rfl

/-- For any prescribed list of message actions, an actual encoder and decoder
exist iff all subset cardinalities fit the sum of per-message distinct returns. -/
theorem exactCode_iff_capacity (read : M → H → Y) (hist : List H) (ms : List M)
    (alph : M → List Y) (hh : hist.Nodup) (hm : ms.Nodup)
    (ha : ∀ m ∈ ms, (alph m).Nodup) (covered : ∀ m ∈ ms, ∀ x ∈ hist, read m x ∈ alph m) :
    ExactCode read hist ms ↔ ∀ t : List H, t.Nodup → t ⊆ hist →
      t.length ≤ (ms.map (returnCount read alph t)).sum := by
  rw [code_matching read hist ms alph covered,
    finiteHall (allowedSlot read) hist (slotsFor ms alph) hh (slots_nodup ms alph hm ha)]
  simp only [Capacities, neighbor_count]

/-- On each first-reading fiber x the hidden coordinate b is completely
unobserved. A follow-up supplies its fingerprint of x and a common exact
readout of b; the requested answer is the entire pair. -/
def FoldedExact (B : Type) (read : M → H → Y) (hist : List H) (ms : List M) : Prop :=
  ∃ enc : {x // x ∈ hist} → M, ∃ dec : M → Y → B → Option (H × B),
    ∀ x, enc x ∈ ms ∧ ∀ b, dec (enc x) (read (enc x) x.val) b = some (x.val, b)

omit [DecidableEq H] [DecidableEq M] [DecidableEq Y] in
theorem folded_iff_exact {B : Type} (reference : B) (read : M → H → Y)
    (hist : List H) (ms : List M) : FoldedExact B read hist ms ↔ ExactCode read hist ms := by
  constructor
  · rintro ⟨enc, dec, ok⟩
    refine ⟨enc, fun m y => (dec m y reference).map Prod.fst, ?_⟩
    intro x
    exact ⟨(ok x).1, by simp [(ok x).2 reference]⟩
  · rintro ⟨enc, dec, ok⟩
    refine ⟨enc, fun m y b => (dec m y).map (fun h => (h,b)), ?_⟩
    intro x
    exact ⟨(ok x).1, fun b => by simp [(ok x).2]⟩

end Protocol

section Copies

variable {A Y : Type} [DecidableEq A] [DecidableEq H] [DecidableEq Y]

/-- Action a has k a usable message labels, numbered from 0. -/
def copies (actions : List A) (k : A → Nat) : List (A × Nat) :=
  slotsFor actions (fun a => List.range (k a))

omit [DecidableEq A] in
theorem copies_length (actions : List A) (k : A → Nat) :
    (copies actions k).length = (actions.map k).sum := by
  induction actions with
  | nil => rfl
  | cons a actions ih =>
    simp [copies, slotsFor, List.flatMap_cons] at *

private theorem sum_append (l r : List Nat) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_assoc]

omit [DecidableEq H] [DecidableEq A] in
private theorem copied_count (read : A → H → Y) (alph : A → List Y)
    (actions : List A) (k : A → Nat) (t : List H) :
    ((copies actions k).map (returnCount (fun m => read m.1) (fun m => alph m.1) t)).sum =
      (actions.map (fun a => k a * returnCount read alph t a)).sum := by
  induction actions with
  | nil => rfl
  | cons a actions ih =>
    simp only [copies, slotsFor, List.flatMap_cons, List.map_append, sum_append,
      List.map_map, List.map_cons, List.sum_cons] at *
    rw [ih]
    congr 1
    let v := returnCount read alph t a
    change ((List.range (k a)).map (fun _ => v)).sum = k a * v
    simp [List.map_const']

/-- Exact per-action multiplicity test. Expanding an action into k a named labels
charges exactly k a times the number of distinct returns on each history subset. -/
theorem multiplicity_criterion (read : A → H → Y) (hist : List H) (acts : List A)
    (alph : A → List Y) (k : A → Nat) (hh : hist.Nodup) (ha : acts.Nodup)
    (hy : ∀ u ∈ acts, (alph u).Nodup) (cov : ∀ u ∈ acts, ∀ x ∈ hist, read u x ∈ alph u) :
    ExactCode (fun (m : A × Nat) => read m.1) hist (copies acts k) ↔
      ∀ t : List H, t.Nodup → t ⊆ hist →
        t.length ≤ (acts.map (fun a => k a * returnCount read alph t a)).sum := by
  rw [exactCode_iff_capacity (fun (m : A × Nat) => read m.1) hist (copies acts k) (fun m => alph m.1) hh
    (slots_nodup _ _ ha (fun _ _ => List.nodup_range))
    (fun m hm => hy _ ((mem_slots m).mp hm).1)
    (fun m hm => cov _ ((mem_slots m).mp hm).1)]
  simp only [copied_count]

end Copies

#print axioms injection_bound
#print axioms matching_necessary
#print axioms combine
#print axioms neighbor_split
#print axioms neighbor_restrict
#print axioms neighbor_erase
#print axioms matching_sufficient
#print axioms finiteHall
#print axioms mem_slots
#print axioms slots_nodup
#print axioms code_matching
#print axioms neighbor_count
#print axioms exactCode_iff_capacity
#print axioms folded_iff_exact
#print axioms copies_length
#print axioms sum_append
#print axioms copied_count
#print axioms multiplicity_criterion

end M5.Hall
