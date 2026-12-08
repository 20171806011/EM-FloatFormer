import Std

/-! Exact noiseless energy decisions on a one-dimensional integer grid.
A tree may branch on every previous amplitude, repeat a read, or output
early. Its index bounds its worst-case number of additional reads. -/
namespace Dec08.Four

inductive Tree (X : Type) : Nat → Type where
  | stop (answer : Bool) : Tree X k
  | ask (site : X) (next : Nat → Tree X k) : Tree X (k+1)

def run {X : Type} (f : X → Nat) : {k : Nat} → Tree X k → Bool
  | _, .stop b => b
  | _, .ask x next => run f (next (f x))

variable {X : Type} [DecidableEq X]

def bits (base : X → Nat) (ones : List X) (x : X) := if x ∈ ones then 1 else base x

/-- Every nonconstant Hamming-weight threshold has full deterministic depth,
with arbitrary extra addresses and arbitrary fixed background responses. -/
theorem hamming_depth {k : Nat} (P : Tree X k) (xs : List X) (base : X → Nat) (t : Nat)
    (distinct : xs.Nodup) (ht : 0 < t) (hn : t ≤ xs.length)
    (correct : ∀ bs : List X, bs.Nodup → bs ⊆ xs →
      run (bits base bs) P = decide (bs.length < t)) : xs.length ≤ k := by
  induction P generalizing xs base t with
  | stop answer =>
    have l := correct [] (by simp) (by simp)
    have u := correct xs distinct (by simp)
    have hnt : ¬xs.length < t := by omega
    simp [run, ht] at l
    simp [run, hnt] at u
    simp_all
  | @ask k q next ih =>
    by_cases mem : q ∈ xs
    · by_cases short : xs.length ≤ 1
      · omega
      let ys := xs.erase q
      have len : ys.length = xs.length - 1 := List.length_erase_of_mem mem
      have yn : ys.Nodup := distinct.erase q
      have qs : q ∉ ys := distinct.not_mem_erase
      have sub : ys ⊆ xs := List.erase_subset
      by_cases hsmall : t ≤ ys.length
      · have hle := ih (base q) ys base t yn ht hsmall (by
          intro bs hd hs
          have no : q ∉ bs := fun ha => qs (hs ha)
          have h := correct bs hd (List.Subset.trans hs sub)
          simpa [run, bits, no] using h)
        omega
      · let base' := fun x => if x = q then 1 else base x
        have hle := ih 1 ys base' (t-1) yn (by omega) (by omega) (by
          intro bs hd hs
          have no : q ∉ bs := fun ha => qs (hs ha)
          have h := correct (q :: bs) (List.nodup_cons.mpr ⟨no,hd⟩)
            (List.cons_subset.mpr ⟨mem, List.Subset.trans hs sub⟩)
          have eq : bits base (q :: bs) = bits base' bs := by
            funext x
            by_cases hx : x = q <;> by_cases hb : x ∈ bs <;> simp [bits, base', hx, hb]
          have qr : bits base (q :: bs) q = 1 := by simp [bits]
          simp only [run, qr, eq, List.length_cons] at h
          simpa only [show (bs.length + 1 < t) = (bs.length < t-1) by apply propext; omega] using h)
        omega
    · have hle := ih (base q) xs base t distinct ht hn (by
        intro bs hd hs
        have no : q ∉ bs := fun h => mem (hs h)
        simpa [run, bits, no] using correct bs hd hs)
      omega

/-- n interior sites are 1,...,n, with physical endpoints 0 and n+1. -/
def inside (n : Nat) := (List.range (n+1)).erase 0

theorem inside_mem {x n : Nat} : x ∈ inside n ↔ 0 < x ∧ x ≤ n := by
  simp only [inside, List.nodup_range.mem_erase_iff, List.mem_range]
  omega

theorem inside_nodup (n : Nat) : (inside n).Nodup := List.nodup_range.erase 0

theorem inside_length (n : Nat) : (inside n).length = n := by
  rw [inside, List.length_erase_of_mem (List.mem_range.mpr (Nat.zero_lt_succ n)), List.length_range]
  omega

def Valid (n a b : Nat) (f : Nat → Nat) := f 0 = a ∧ f (n+1) = b ∧
  ∀ x, x ≤ n → f x ≤ f (x+1) + 1 ∧ f (x+1) ≤ f x + 1

def energy (n : Nat) (f : Nat → Nat) :=
  f 0 ^ 2 + f (n+1) ^ 2 + ((inside n).map (fun x => f x ^ 2)).sum

def Correct {k : Nat} (n a b T : Nat) (P : Tree Nat k) :=
  ∀ f, Valid n a b f → run f P = decide (energy n f < T)

def baseline (n a b x : Nat) := if x = 0 then a else if x = n+1 then b else 0

theorem cube_valid {n a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    {bs : List Nat} (hbs : bs ⊆ inside n) : Valid n a b (bits (baseline n a b) bs) := by
  have l : 0 ∉ bs := fun h => (by have := inside_mem.mp (hbs h); omega)
  have r : n+1 ∉ bs := fun h => (by have := inside_mem.mp (hbs h); omega)
  refine ⟨by simp [bits, baseline, l], by simp [bits, baseline, r], ?_⟩
  have ub : ∀ x, bits (baseline n a b) bs x ≤ 1 := by
    intro x
    simp only [bits, baseline]
    split <;> (repeat' split) <;> omega
  intro x _
  have := ub x
  have := ub (x+1)
  omega

theorem indicator_sum (xs bs : List Nat) :
    (xs.map (fun x => if x ∈ bs then 1 else 0)).sum =
    (xs.filter (fun x => decide (x ∈ bs))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x ∈ bs <;> simp [h, ih, Nat.add_comm]

theorem cube_energy {n a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    {bs : List Nat} (hd : bs.Nodup) (sub : bs ⊆ inside n) :
    energy n (bits (baseline n a b) bs) = a + b + bs.length := by
  let f := bits (baseline n a b) bs
  have hf := cube_valid ha hb sub
  change Valid n a b f at hf
  have hm : ((inside n).map (fun x => f x ^ 2)) =
      (inside n).map (fun x => if x ∈ bs then 1 else 0) := by
    apply List.map_congr_left
    intro x hx
    have bound := inside_mem.mp hx
    have h0 : x ≠ 0 := by omega
    have hr : x ≠ n+1 := by omega
    by_cases h : x ∈ bs <;> simp [f, bits, baseline, h, h0,hr]
  let ys := (inside n).filter (fun x => decide (x ∈ bs))
  have yn : ys.Nodup := (inside_nodup n).sublist List.filter_sublist
  have hlen : ys.length = bs.length := Nat.le_antisymm
    (yn.length_le_of_subset (by intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2))
    (hd.length_le_of_subset (by intro x hx; exact List.mem_filter.mpr ⟨sub hx, decide_eq_true hx⟩))
  change f 0 ^ 2 + f (n+1) ^ 2 + _ = _
  rw [hm, indicator_sum, show ((inside n).filter _).length = bs.length from hlen, hf.1, hf.2.1]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp

/-- Nonconstant on the binary subcube suffices, even though every admissible
integer Lipschitz profile (also the nonbinary ones) is in the quantifier. -/
theorem cube_gate_lower {n a b T k : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (low : a+b < T) (high : T ≤ n+a+b)
    (P : Tree Nat k) (hc : Correct n a b T P) : n ≤ k := by
  rw [← inside_length n]
  apply hamming_depth P (inside n) (baseline n a b) (T-(a+b)) (inside_nodup n) (by omega)
    (by rw [inside_length]; omega)
  intro bs hd hs
  have h := hc _ (cube_valid ha hb hs)
  rw [cube_energy ha hb hd hs] at h
  simpa only [show (a+b+bs.length < T) = (bs.length < T-(a+b)) by apply propext; omega] using h

/-- A fixed scan uses one read per previously unknown coordinate, and never
inspects an endpoint. The two endpoint squares are supplied in the accumulator. -/
def scan (T : Nat) : (xs : List Nat) → Nat → Tree Nat xs.length
  | [], acc => .stop (decide (acc < T))
  | x::xs, acc => .ask x (fun v => scan T xs (acc + v^2))

theorem scan_eq (f : Nat → Nat) (T : Nat) (xs : List Nat) (acc : Nat) :
    run f (scan T xs acc) = decide (acc + (xs.map (fun x => f x ^ 2)).sum < T) := by
  induction xs generalizing acc with
  | nil => simp [scan,run]
  | cons x xs ih => simp [scan,run,ih,Nat.add_assoc]

theorem run_cast {i j : Nat} (h : i = j) (P : Tree Nat i) (f : Nat → Nat) :
    run f (h ▸ P) = run f P := by cases h; rfl

theorem census {n a b T : Nat} : ∃ P : Tree Nat n, Correct n a b T P := by
  generalize hi : inside n = xs
  have h : xs.length = n := hi ▸ inside_length n
  refine ⟨h ▸ scan T xs (a^2+b^2), ?_⟩
  intro f hf
  rw [run_cast, scan_eq, energy, hf.1, hf.2.1, hi]

def ExactDepth (n a b T d : Nat) :=
  (∃ P : Tree Nat d, Correct n a b T P) ∧ ∀ k (P : Tree Nat k), Correct n a b T P → d ≤ k

theorem cube_gate_exact {n a b T : Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (lo : a+b < T) (hi : T ≤ n+a+b) : ExactDepth n a b T n :=
  ⟨census, fun _ P => cube_gate_lower ha hb lo hi P⟩

theorem slope_bounds {n a b : Nat} {f : Nat → Nat} (hf : Valid n a b f)
    {x : Nat} (hx : x ≤ n+1) : f x ≤ a+x ∧ f x ≤ b+(n+1-x) := by
  have left : ∀ j, j ≤ n+1 → f j ≤ a+j := by
    intro j
    induction j with
    | zero => simp [hf.1]
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := (hf.2.2 j (by omega)).2
      omega
  have right : ∀ j, j ≤ n+1 → f (n+1-j) ≤ b+j := by
    intro j
    induction j with
    | zero => simp [hf.2.1]
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      have edge := (hf.2.2 (n+1-(j+1)) (by omega)).1
      rw [show n+1-(j+1)+1 = n+1-j by omega] at edge
      omega
  exact ⟨left _ hx, by simpa only [show n+1-(n+1-x) = x by omega] using right (n+1-x) (by omega)⟩

theorem square_sum_le (f : Nat → Nat) (xs : List Nat) (h : ∀ x ∈ xs, f x ≤ 1) :
    (xs.map (fun x => f x ^ 2)).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hu := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases (show f x = 0 ∨ f x = 1 by omega) with hz | hz <;> simp [hz] <;> omega

theorem bits_energy_upper {n a b : Nat} {f : Nat → Nat} (hf : Valid n a b f)
    (ha : a ≤ 1) (hb : b ≤ 1) (all : ∀ x ∈ inside n, f x ≤ 1) :
    energy n f ≤ n+a+b := by
  have h := square_sum_le f _ all
  rw [inside_length] at h
  rw [energy,hf.1,hf.2.1]
  have a2 : a^2 = a := by rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> decide
  have b2 : b^2 = b := by rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide
  omega

theorem le_nat_sum {xs : List Nat} {v : Nat} (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons z zs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem two_fails {n : Nat} {f : Nat → Nat} {x : Nat}
    (h : x ∈ inside n) (v : 2 ≤ f x) : 4 ≤ energy n f := by
  have hq := le_nat_sum (List.mem_map_of_mem (f := fun x => f x ^ 2) h)
  have h4 := Nat.mul_le_mul v v
  simp only [Nat.pow_two, energy] at *
  omega

/-- Lower energies are automatic when even the all-one binary completion has
energy at most two: there is insufficient distance from the endpoints for a 2. -/
theorem small_gate {n a b : Nat} {f : Nat → Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (tiny : n+a+b ≤ 2) (hf : Valid n a b f) : energy n f < 4 := by
  have all : ∀ x ∈ inside n, f x ≤ 1 := by
    intro x hx
    have h := inside_mem.mp hx
    have := slope_bounds hf (show x ≤ n+1 by omega)
    omega
  have := bits_energy_upper hf ha hb all
  omega

theorem middle_site {n a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (short : n+a+b = 3) :
    2-a ∈ inside n := inside_mem.mpr (by omega)

/-- At total binary maximum 3, two cones from the endpoints allow amplitude
2 at the single site 2-a. Reading that site is sufficient. -/
theorem middle_gate {n a b : Nat} {f : Nat → Nat} (ha : a ≤ 1) (hb : b ≤ 1)
    (short : n+a+b = 3) (hf : Valid n a b f) : energy n f < 4 ↔ f (2-a) < 2 := by
  constructor
  · intro hg
    apply Nat.lt_of_not_ge
    intro hn
    have := two_fails (middle_site ha hb short) (show 2 ≤ f (2-a) by omega)
    omega
  · intro hm
    have all : ∀ x ∈ inside n, f x ≤ 1 := by
      intro x hx
      have h := inside_mem.mp hx
      have := slope_bounds hf (show x ≤ n+1 by omega)
      by_cases he : x = 2-a
      · rw [he]
        omega
      · omega
    have := bits_energy_upper hf ha hb all
    omega

def tent (n a b x : Nat) := min (a+x) (b+(n+1-x))

theorem tent_valid {n a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : Valid n a b (tent n a b) := by
  refine ⟨?_,?_,?_⟩
  · simp only [tent, Nat.add_zero, Nat.sub_zero]; omega
  · simp only [tent, Nat.sub_self, Nat.add_zero]; omega
  · intro x hx
    simp only [tent]
    omega

theorem middle_exact {n a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (short : n+a+b = 3) :
    ExactDepth n a b 4 1 := by
  constructor
  · refine ⟨.ask (2-a) (fun v => .stop (decide (v < 2))), ?_⟩
    intro f hf
    simp [run, middle_gate ha hb short hf]
  · intro k P hc
    cases k with
    | succ k => omega
    | zero =>
      cases P with
      | stop ans =>
        have h0 := hc _ (cube_valid (n := n) (bs := []) ha hb (by simp))
        rw [cube_energy ha hb (by simp) (by simp)] at h0
        have h3 : a+b < 4 := by omega
        simp [run, h3] at h0
        have ht := hc _ (tent_valid (n := n) ha hb)
        have fv : 2 ≤ tent n a b (2-a) := by simp [tent]; omega
        have h4 := two_fails (middle_site ha hb short) fv
        have hn : ¬energy n (tent n a b) < 4 := by omega
        simp [run,hn] at ht
        simp_all

/-- All nonnegative grid lengths with two known binary endpoints. The threshold
is fixed at four for all n. The three matching upper rules are fixed designs. -/
theorem threshold_four_exact (n a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    ExactDepth n a b 4 (if 4 ≤ n+a+b then n else if n+a+b = 3 then 1 else 0) := by
  split
  · exact cube_gate_exact ha hb (by omega) (by omega)
  · split
    · apply middle_exact ha hb (by assumption)
    · refine ⟨⟨.stop true, ?_⟩, fun _ _ _ => Nat.zero_le _⟩
      intro f hf
      simp [run, small_gate ha hb (by omega) hf]

/-- The same trichotomy has witnesses whose addresses are chosen before any of
the new readings. An ordinary list decoder only sees these returned values. -/
theorem fixed_four (n a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    ∃ (xs : List Nat) (decode : List Nat → Bool),
      xs.length = (if 4 ≤ n+a+b then n else if n+a+b = 3 then 1 else 0) ∧
      (∀ x ∈ xs, x ∈ inside n) ∧
      ∀ f, Valid n a b f → decode (xs.map f) = decide (energy n f < 4) := by
  by_cases large : 4 ≤ n+a+b
  · refine ⟨inside n, fun vs => decide (a^2 + b^2 + (vs.map (fun z => z^2)).sum < 4),
      by simp [large, inside_length], fun _ h => h, ?_⟩
    intro f hf
    simp [energy, hf.1, hf.2.1, List.map_map, Function.comp_def]
  · by_cases mid : n+a+b = 3
    · refine ⟨[2-a], fun vs => decide (vs.headD 0 < 2),
        by simp [mid], ?_, ?_⟩
      · intro x hx
        simp at hx
        exact hx ▸ middle_site ha hb mid
      · intro f hf
        simp [middle_gate ha hb mid hf]
    · refine ⟨[], fun _ => true, by simp [large,mid], by simp, ?_⟩
      intro f hf
      simp [small_gate ha hb (by omega) hf]

/-- The original double-zero gate. H=n+1 is the spacing of the endpoints. -/
theorem zero_endpoints (n : Nat) :
    ExactDepth n 0 0 4 (if 4 ≤ n then n else if n = 3 then 1 else 0) := by
  simpa using threshold_four_exact n 0 0 (by decide) (by decide)

/-- Degenerate H=0 has a single already-known site. -/
theorem one_site_zero (f : Nat → Nat) (known : f 0 = 0) :
    run f (Tree.stop (k := 0) true) = decide (f 0 ^ 2 < 4) := by simp [run,known]

/-- A large already-read endpoint by itself settles the strict threshold, even
when no feasible profile has the supplied pair of endpoint values. -/
theorem large_endpoint_exact (n a b : Nat) (big : 2 ≤ a ∨ 2 ≤ b) :
    ExactDepth n a b 4 0 := by
  refine ⟨⟨.stop false, ?_⟩, fun _ _ _ => Nat.zero_le _⟩
  intro f hf
  have hn : ¬energy n f < 4 := by
    rw [energy, hf.1, hf.2.1, Nat.pow_two, Nat.pow_two]
    rcases big with h | h <;> have := Nat.mul_le_mul h h <;> omega
  simp [run, hn]

/-- Single already-known site at an arbitrary observed amplitude. -/
theorem one_site (v : Nat) (f : Nat → Nat) (known : f 0 = v) :
    run f (Tree.stop (k := 0) (decide (v ^ 2 < 4))) = decide (f 0 ^ 2 < 4) := by
  simp [run, known]

#print axioms hamming_depth
#print axioms inside_mem
#print axioms inside_nodup
#print axioms inside_length
#print axioms cube_valid
#print axioms indicator_sum
#print axioms cube_energy
#print axioms cube_gate_lower
#print axioms scan_eq
#print axioms run_cast
#print axioms census
#print axioms cube_gate_exact
#print axioms slope_bounds
#print axioms square_sum_le
#print axioms bits_energy_upper
#print axioms le_nat_sum
#print axioms two_fails
#print axioms small_gate
#print axioms middle_site
#print axioms middle_gate
#print axioms tent_valid
#print axioms middle_exact
#print axioms threshold_four_exact
#print axioms fixed_four
#print axioms zero_endpoints
#print axioms one_site_zero
#print axioms large_endpoint_exact
#print axioms one_site
end Dec08.Four
