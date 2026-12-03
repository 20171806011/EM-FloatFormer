import Shared
import Batteries.Data.List.Perm

/-! Whole-record transportation with ordered pilot bins. A destination is picked
once per record for its entire vector of question scores. Costs count left-to-right
cut crossings. For the full panel the fixed bin capacities make this equal to
the right-to-left count at each cut. -/
namespace M7.MultiShared

variable {R Q : Type} {m : Nat}

/-- The contribution of a whole record at a single shared destination. -/
def utility (qs : List Q) (u : R → Fin m → Q → Int) (r : R) (d : Fin m) : Int :=
  (qs.map (u r d)).sum

/-- Cut j lies between bins j and j+1. -/
def up (o d : Fin m) (j : Nat) : Nat := if o.val ≤ j ∧ j < d.val then 1 else 0
def down (o d : Fin m) (j : Nat) : Nat := if d.val ≤ j ∧ j < o.val then 1 else 0

def toll (o d : Fin m) : Nat := ((List.range (m-1)).map (up o d)).sum

def aggregate {A : Type} [Add A] [OfNat A 0]
    (f : R → Fin m → A) : List R → List (Fin m) → A
  | r :: rs, d :: ds => f r d + aggregate f rs ds
  | _, _ => 0

private theorem sum_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun j => f j + g j)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem sum_zero (l : List Nat) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_crossings (origin : R → Fin m) (rs : List R) (ds : List (Fin m)) :
    aggregate (fun r d => toll (origin r) d) rs ds =
      ((List.range (m-1)).map (fun j => aggregate (fun r d => up (origin r) d j) rs ds)).sum := by
  induction rs generalizing ds with
  | nil => simp [aggregate, sum_zero]
  | cons r rs ih =>
    cases ds with
    | nil => simp [aggregate, sum_zero]
    | cons d ds =>
      simp only [aggregate, sum_add]
      exact congrArg (fun n => toll (origin r) d + n) (ih ds)

private theorem cut_step (o d : Fin m) (j : Nat) :
    up o d j + (if d.val ≤ j then 1 else 0) =
      down o d j + (if o.val ≤ j then 1 else 0) := by
  unfold up down
  repeat' split
  all_goals omega

private theorem cut_accounting (origin : R → Fin m) (rs : List R) (ds : List (Fin m))
    (lengths : rs.length = ds.length) (j : Nat) :
    aggregate (fun r d => up (origin r) d j) rs ds +
        (ds.countP (fun d => d.val ≤ j)) =
      aggregate (fun r d => down (origin r) d j) rs ds +
        ((rs.map origin).countP (fun o => o.val ≤ j)) := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [aggregate]
  | cons r rs ih =>
    cases ds with
    | nil => simp at lengths
    | cons d ds =>
      have h := ih ds (by simpa using lengths)
      have step := cut_step (origin r) d j
      simp only [aggregate, List.map_cons, List.countP_cons, decide_eq_true_eq]
      omega

theorem balanced_cuts (origin : R → Fin m) (rs : List R) (ds : List (Fin m))
    (h : ds.Perm (rs.map origin)) (j : Nat) :
    aggregate (fun r d => up (origin r) d j) rs ds =
      aggregate (fun r d => down (origin r) d j) rs ds := by
  have eqn := cut_accounting origin rs ds (by simpa using h.length_eq.symm) j
  rw [h.countP_eq] at eqn
  omega

/-- A plan consumes the available bin slots once, in the ordering of the
records. Initial capacities are the multiset rs.map origin. -/
def Feasible (origin : R → Fin m) (rs : List R) (slots : List (Fin m))
    (k : Nat) (ds : List (Fin m)) : Prop :=
  ds.Perm slots ∧ rs.length = ds.length ∧ aggregate (fun r d => toll (origin r) d) rs ds ≤ k

def attainable (origin : R → Fin m) (w : R → Fin m → Int) (rs : List R)
    (slots : List (Fin m)) (k : Nat) (z : Int) : Prop :=
  ∃ ds, Feasible origin rs slots k ds ∧ aggregate w rs ds = z

/-- Exact endpoints, including emptiness. -/
def Exact (a : Int → Prop) : Option (Int × Int) → Prop
  | none => ∀ z, ¬ a z
  | some (lo, hi) => a lo ∧ a hi ∧ ∀ z, a z → lo ≤ z ∧ z ≤ hi

def join : Option (Int × Int) → Option (Int × Int) → Option (Int × Int)
  | none, b => b
  | a, none => a
  | some (l,h), some (l',h') => some (min l l', max h h')

def translate (w : Int) := Option.map (fun (p : Int × Int) => (w + p.1, w + p.2))

private theorem exact_join {a b : Int → Prop} {x y} (hx : Exact a x) (hy : Exact b y) :
    Exact (fun z => a z ∨ b z) (join x y) := by
  cases x with
  | none =>
    cases y with
    | none => exact fun z hz => hz.elim (hx z) (hy z)
    | some p => exact ⟨Or.inr hy.1, Or.inr hy.2.1, fun z h =>
          h.elim (fun ha => False.elim (hx z ha)) (hy.2.2 z)⟩
  | some p =>
    cases y with
    | none => exact ⟨Or.inl hx.1, Or.inl hx.2.1, fun z h =>
          h.elim (hx.2.2 z) (fun hb => False.elim (hy z hb))⟩
    | some q =>
      rcases p with ⟨l,h⟩
      rcases q with ⟨l',h'⟩
      refine ⟨?_, ?_, ?_⟩
      · by_cases he : l ≤ l'
        · simpa [Int.min_eq_left he] using Or.inl (b := b l) hx.1
        · simpa [Int.min_eq_right (by omega : l' ≤ l)] using Or.inr (a := a l') hy.1
      · by_cases he : h ≤ h'
        · simpa [Int.max_eq_right he] using Or.inr (a := a h') hy.2.1
        · simpa [Int.max_eq_left (by omega : h' ≤ h)] using Or.inl (b := b h) hx.2.1
      · intro z hz
        rcases hz with ha | hb
        · have := hx.2.2 z ha
          omega
        · have := hy.2.2 z hb
          omega

private theorem exact_congr {a b : Int → Prop} {x} (h : ∀ z, a z ↔ b z) :
    Exact a x ↔ Exact b x := by
  have eqn : a = b := funext (fun z => propext (h z))
  rw [eqn]

private theorem exact_translate {a : Int → Prop} {x} (hx : Exact a x) (w : Int) :
    Exact (fun z => a (z - w)) (translate w x) := by
  cases x with
  | none => exact fun z => hx (z-w)
  | some p =>
    refine ⟨?_, ?_, ?_⟩
    · change a (w + p.1 - w)
      rw [show w + p.1 - w = p.1 by omega]
      exact hx.1
    · change a (w + p.2 - w)
      rw [show w + p.2 - w = p.2 by omega]
      exact hx.2.1
    · intro z hz
      have := hx.2.2 _ hz
      omega

private theorem exact_branches {D : Type} (l : List D) (a : D → Int → Prop)
    (f : D → Option (Int × Int)) (ok : ∀ d ∈ l, Exact (a d) (f d)) :
    Exact (fun z => ∃ d ∈ l, a d z) ((l.map f).foldr join none) := by
  induction l with
  | nil => simp [Exact]
  | cons d ds ih =>
    apply (exact_congr (a := fun z => a d z ∨ ∃ e ∈ ds, a e z)
      (fun z => by simp)).mp
    exact exact_join (ok d (by simp)) (ih (fun e he => ok e (by simp [he])))

/-- Bellman recursion. A state consists of the next row, remaining bin
capacities and remaining crossing budget. Every branch reduces the row count;
only the pair of extrema is carried between layers. -/
def bellman (origin : R → Fin m) (w : R → Fin m → Int) :
    List R → List (Fin m) → Nat → Option (Int × Int)
  | [], slots, _ => if slots.isEmpty then some (0,0) else none
  | r :: rs, slots, k =>
    (((List.finRange m).filter (fun d => d ∈ slots ∧ toll (origin r) d ≤ k)).map
      (fun d => translate (w r d)
        (bellman origin w rs (slots.erase d) (k - toll (origin r) d)))).foldr join none

private theorem attainable_cons (origin : R → Fin m) (w : R → Fin m → Int)
    (r : R) (rs : List R) (slots : List (Fin m)) (k : Nat) (z : Int) :
    attainable origin w (r::rs) slots k z ↔
      ∃ d ∈ (List.finRange m).filter (fun d => d ∈ slots ∧ toll (origin r) d ≤ k),
        attainable origin w rs (slots.erase d) (k - toll (origin r) d) (z-w r d) := by
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨ds, ⟨hp, hl, hk⟩, hs⟩
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      obtain ⟨hd,hp'⟩ := List.cons_perm_iff_perm_erase.mp hp
      simp only [aggregate, List.length_cons] at *
      exact ⟨d, ⟨hd, by omega⟩, ds, ⟨hp', by omega, by omega⟩, by omega⟩
  · rintro ⟨d, ⟨hd,hk⟩, ds, ⟨hp,hl,hk'⟩, hs⟩
    refine ⟨d::ds, ⟨List.cons_perm_iff_perm_erase.mpr ⟨hd,hp⟩, by simp [hl], ?_⟩, ?_⟩
    · simp only [aggregate]; omega
    · simp only [aggregate]; omega

theorem bellman_exact (origin : R → Fin m) (w : R → Fin m → Int) (rs : List R)
    (slots : List (Fin m)) (k : Nat) :
    Exact (attainable origin w rs slots k) (bellman origin w rs slots k) := by
  induction rs generalizing slots k with
  | nil =>
    cases slots with
    | nil => simp [bellman, Exact, attainable, Feasible, aggregate]
    | cons d ds =>
      intro z hz
      obtain ⟨p, ⟨hp,hl,_⟩, _⟩ := hz
      have hn := hp.length_eq
      simp only [List.length_cons, List.length_nil] at hl hn
      omega
  | cons r rs ih =>
    apply (exact_congr (fun z => (attainable_cons origin w r rs slots k z).symm)).mp
    apply exact_branches
    intro d _
    exact exact_translate (ih _ _) _

/-- Lower and upper path potentials of the layered state graph. Edges into
dead ends cannot belong to a complete assignment and are omitted. The
condition for retaining an edge only asks whether a completion exists. -/
structure Dual (origin : R → Fin m) (w : R → Fin m → Int)
    (v : List R → List (Fin m) → Nat → Int × Int) : Prop where
  terminal : ∀ k, (v [] [] k).1 ≤ 0 ∧ 0 ≤ (v [] [] k).2
  edge : ∀ r rs slots k d, d ∈ slots → toll (origin r) d ≤ k →
    let s := slots.erase d
    let n := k - toll (origin r) d
    (∃ plan, Feasible origin rs s n plan) →
      (v (r::rs) slots k).1 ≤ w r d + (v rs s n).1 ∧
        w r d + (v rs s n).2 ≤ (v (r::rs) slots k).2

private theorem dual_bounds {origin : R → Fin m} {w : R → Fin m → Int} {v}
    (hv : Dual origin w v) (rs : List R) (slots : List (Fin m)) (k : Nat) (z : Int)
    (hz : attainable origin w rs slots k z) : (v rs slots k).1 ≤ z ∧ z ≤ (v rs slots k).2 := by
  induction rs generalizing slots k z with
  | nil =>
    obtain ⟨ds, ⟨hp,hl,_⟩, hs⟩ := hz
    cases ds with
    | nil =>
      cases slots with
      | nil => exact hs ▸ hv.terminal k
      | cons d ds => simp at hp
    | cons d ds => simp at hl
  | cons r rs ih =>
    obtain ⟨d,hd,tail⟩ := (attainable_cons ..).mp hz
    have member := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at member
    have inner := ih _ _ _ tail
    obtain ⟨plan,hplan,_⟩ := tail
    have step := hv.edge r rs slots k d member.1 member.2 ⟨plan,hplan⟩
    omega

def optimalPotential (origin : R → Fin m) (w : R → Fin m → Int)
    (rs : List R) (slots : List (Fin m)) (k : Nat) : Int × Int :=
  (bellman origin w rs slots k).getD (0,0)

theorem optimal_dual (origin : R → Fin m) (w : R → Fin m → Int) :
    Dual origin w (optimalPotential origin w) := by
  constructor
  · intro k; simp [optimalPotential, bellman]
  · intro r rs slots k d hd hk
    dsimp only
    rintro ⟨p,hp⟩
    have tail := bellman_exact origin w rs (slots.erase d) (k - toll (origin r) d)
    have head := bellman_exact origin w (r::rs) slots k
    have extend (z : Int) (hz : attainable origin w rs (slots.erase d) (k - toll (origin r) d) z) :
        attainable origin w (r::rs) slots k (w r d + z) := by
      apply (attainable_cons ..).mpr
      refine ⟨d, by simp [hd,hk], ?_⟩
      rwa [show w r d + z - w r d = z by omega]
    cases ht : bellman origin w rs (slots.erase d) (k-toll (origin r) d) with
    | none =>
      rw [ht] at tail
      exact False.elim (tail _ ⟨p,hp,rfl⟩)
    | some q =>
      rw [ht] at tail
      cases hh : bellman origin w (r::rs) slots k with
      | none =>
        rw [hh] at head
        exact False.elim (head _ (extend _ tail.1))
      | some u =>
        rw [hh] at head
        have left := (head.2.2 _ (extend _ tail.1)).1
        have right := (head.2.2 _ (extend _ tail.2.1)).2
        simpa [optimalPotential, ht, hh] using And.intro left right

/-- Strong path-potential duality at every feasible state. The two Bellman
potentials attain the endpoints simultaneously, while any other feasible
dual pair brackets both primal optima. -/
theorem strong_duality (origin : R → Fin m) (w : R → Fin m → Int) (rs : List R)
    (slots : List (Fin m)) (k : Nat) (l u : Int)
    (h : bellman origin w rs slots k = some (l,u)) :
    (∀ v, Dual origin w v → (v rs slots k).1 ≤ l ∧ u ≤ (v rs slots k).2) ∧
    ∃ v, Dual origin w v ∧ v rs slots k = (l,u) := by
  have hex := bellman_exact origin w rs slots k
  rw [h] at hex
  exact ⟨fun _ hv => ⟨(dual_bounds hv _ _ _ _ hex.1).1, (dual_bounds hv _ _ _ _ hex.2.1).2⟩,
    optimalPotential origin w, optimal_dual origin w, by simp [optimalPotential,h]⟩

/-- Three bin-specific questions and a cyclic preferred reassignment.
At budget two the assignment 0→1, 1→2, 2→0 realizes all three gains.
No single pair exchange achieves that score. -/
def cycleScore (r d q : Fin 3) : Int :=
  if (r.val + 1) % 3 = d.val ∧ d = q then 1 else 0

theorem three_bin_cycle :
    let bins := List.finRange 3
    ([0,1,2] : List Nat).map (bellman id (utility bins cycleScore) bins bins) =
      [some (0,0), some (0,1), some (0,3)] := by decide

/-- The optimized two-bin checker accepts unordered weight occurrences. -/
def asc (xs : List Int) := xs.mergeSort (fun a b => decide (a ≤ b))
def desc (xs : List Int) := xs.mergeSort (fun a b => decide (a ≥ b))

def frontier (gain : Int) (high low : List Int) (k : Nat) : Int × Int :=
  (gain - Shared.radius k (desc high) (asc low), gain + Shared.radius k (desc low) (asc high))

/-- Accumulate both prefix extrema in a single pass through the four ranks. -/
def scanRanks (l h : Int) : List Int → List Int → List Int → List Int → List (Int × Int)
  | a::as, b::bs, c::cs, d::ds =>
    (l,h) :: scanRanks (l - max 0 (a-b)) (h + max 0 (c-d)) as bs cs ds
  | _, _, _, _ => [(l,h)]

def curve (gain : Int) (high low : List Int) : List (Int × Int) :=
  scanRanks gain gain (desc high) (asc low) (desc low) (asc high)

private theorem scanRanks_get (k : Nat) (l h : Int) (a b c d : List Int)
    (ha : k ≤ a.length) (hb : k ≤ b.length) (hc : k ≤ c.length) (hd : k ≤ d.length) :
    (scanRanks l h a b c d)[k]? =
      some (l - Shared.radius k a b, h + Shared.radius k c d) := by
  induction k generalizing l h a b c d with
  | zero =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [scanRanks, Shared.radius]
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        cases c with
        | nil => simp at hc
        | cons u c =>
          cases d with
          | nil => simp at hd
          | cons v d =>
            simp only [List.length_cons, Nat.succ_le_succ_iff] at ha hb hc hd
            simp only [scanRanks, List.getElem?_cons_succ, Shared.radius, ih _ _ _ _ _ _ ha hb hc hd,
              Option.some.injEq, Prod.mk.injEq]
            omega

theorem curve_get (gain : Int) (high low : List Int) (k : Nat)
    (hk : k ≤ min high.length low.length) :
    (curve gain high low)[k]? = some (frontier gain high low k) := by
  apply scanRanks_get <;> simp [desc, asc] <;> omega

private theorem sorted_desc (xs : List Int) : (desc xs).Pairwise (· ≥ ·) := by
  simpa [desc] using List.pairwise_mergeSort (le := fun a b : Int => decide (a ≥ b))
    (by simp; omega) (by simp; omega) xs

private theorem sorted_asc (xs : List Int) : (asc xs).Pairwise (· ≤ ·) := by
  simpa [asc] using List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
    (by simp; omega) (by simp; omega) xs

private theorem legal_perm {α : Type} {xs ys xs' ys' : List α} {k p}
    (hx : xs.Perm xs') (hy : ys.Perm ys') (h : Shared.Legal xs ys k p) :
    Shared.Legal xs' ys' k p := by
  obtain ⟨hk, ⟨a,ha,pa⟩, ⟨b,hb,pb⟩⟩ := h
  obtain ⟨x,px,sx⟩ := hx.subperm_left.mp ⟨a,pa.symm,ha⟩
  obtain ⟨y,py,sy⟩ := hy.subperm_left.mp ⟨b,pb.symm,hb⟩
  exact ⟨hk, ⟨x,sx,px.symm⟩, ⟨y,sy,py.symm⟩⟩

private theorem legal_swap {α : Type} {xs ys : List α} {k p} (h : Shared.Legal xs ys k p) :
    Shared.Legal ys xs k (p.map Prod.swap) := by
  refine ⟨by simpa using h.budget, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using h.right
  · simpa [List.map_map, Function.comp_def] using h.left

private theorem loss_swap (p : List (Int × Int)) : Shared.loss (p.map Prod.swap) = -Shared.loss p := by
  induction p with
  | nil => rfl
  | cons x xs ih => cases x; simp [Shared.loss, ih]; omega

/-- For prices a ≥ b, the nonnegative budget price is a-b. The two sums
are the minimum nonnegative dual multipliers for the individual row capacities.
The matching LP has one variable per potential high/low pair. -/
def dualCapacity (hi lo : List Int) (k : Nat) (a b : Int) : Int :=
  (k : Int) * (a-b) + (hi.map (fun x => max 0 (x-a))).sum +
    (lo.map (fun x => max 0 (b-x))).sum

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem selected_le {xs ys : List Int} (f : Int → Int) (hf : ∀ x, 0 ≤ f x)
    (s : ∃ zs, zs.Sublist ys ∧ xs.Perm zs) : (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨zs, hs, hp⟩ := s
  rw [sum_perm (hp.map f)]
  clear hp
  induction hs with
  | slnil => simp
  | cons x _ ih => simp; have := hf x; omega
  | cons_cons x _ ih => simp; omega

private theorem pair_charge (p : List (Int × Int)) (a b : Int) :
    Shared.loss p ≤ (p.length : Int) * (a-b) +
      ((p.map Prod.fst).map (fun x => max 0 (x-a))).sum +
      ((p.map Prod.snd).map (fun x => max 0 (b-x))).sum := by
  induction p with
  | nil => simp [Shared.loss]
  | cons pair ps ih =>
    rcases pair with ⟨x,y⟩
    simp only [Shared.loss, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul,
      List.map_cons, List.sum_cons]
    omega

theorem loss_le_dual {hi lo : List Int} {k : Nat} {p : List (Int × Int)}
    (hp : Shared.Legal hi lo k p) (a b : Int) (hba : b ≤ a) :
    Shared.loss p ≤ dualCapacity hi lo k a b := by
  have left := selected_le (fun x => max 0 (x-a)) (by intro x; omega) hp.left
  have right := selected_le (fun x => max 0 (b-x)) (by intro x; omega) hp.right
  have n := hp.budget
  have budget := Int.mul_le_mul_of_nonneg_right
    (show (p.length : Int) ≤ (k : Int) by omega) (show 0 ≤ a-b by omega)
  have pairs := pair_charge p a b
  unfold dualCapacity
  omega

private theorem radius_exact (hi lo : List Int) (k : Nat) :
    (∀ p, Shared.Legal hi lo k p → Shared.loss p ≤ Shared.radius k (desc hi) (asc lo)) ∧
    ∃ p, Shared.Legal hi lo k p ∧ Shared.loss p = Shared.radius k (desc hi) (asc lo) := by
  have h₁ := List.mergeSort_perm hi (fun a b => decide (a ≥ b))
  have h₂ := List.mergeSort_perm lo (fun a b => decide (a ≤ b))
  obtain ⟨bound, p, hp, eqn⟩ := Shared.sharp k _ _ (sorted_desc hi) (sorted_asc lo)
  exact ⟨fun p h => bound p (legal_perm h₁.symm h₂.symm h), p, legal_perm h₁ h₂ hp, eqn⟩

/-- The two rank bounds dominate every unordered disjoint matching, and both
have feasible witnesses. Numeric endpoint equalities therefore certify optima. -/
theorem frontier_exact (gain : Int) (hi lo : List Int) (k : Nat) :
    Exact (fun z => ∃ p, Shared.Legal hi lo k p ∧ gain - Shared.loss p = z)
      (some (frontier gain hi lo k)) := by
  obtain ⟨bound₁, p, hp, ep⟩ := radius_exact hi lo k
  obtain ⟨bound₂, q, hq, eq⟩ := radius_exact lo hi k
  refine ⟨⟨p, hp, by simp [ep]⟩,
          ⟨q.map Prod.swap, legal_swap hq, by simp [loss_swap, eq]⟩, ?_⟩
  rintro z ⟨w, hw, he⟩
  have h₁ := bound₁ w hw
  have h₂ := bound₂ _ (legal_swap hw)
  rw [loss_swap] at h₂
  omega

end M7.MultiShared

#print axioms M7.MultiShared.total_crossings
#print axioms M7.MultiShared.balanced_cuts
#print axioms M7.MultiShared.bellman_exact
#print axioms M7.MultiShared.optimal_dual
#print axioms M7.MultiShared.strong_duality
#print axioms M7.MultiShared.three_bin_cycle
#print axioms M7.MultiShared.curve_get
#print axioms M7.MultiShared.loss_le_dual
#print axioms M7.MultiShared.frontier_exact
