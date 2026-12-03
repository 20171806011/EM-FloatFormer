import PairFrontier
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Fin

/-! Exact covering by Cartesian rectangles with bounded side cardinalities. -/
namespace M6.NonDivisiblePair
open ThresholdLower
open scoped BigOperators

/-- Ceiling of a natural quotient, used with a positive denominator. -/
def up (d c : ℕ) : ℕ := (d + c - 1) / c

theorem up_le {d c n : ℕ} (hc : 0 < c) : up d c ≤ n ↔ d ≤ n*c := by
  unfold up
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hc, Nat.succ_mul]
  omega

structure Cover (D N C : ℕ) where
  row : Fin N → Finset (Fin D)
  col : Fin N → Finset (Fin D)
  row_card : ∀ m, (row m).card ≤ C
  col_card : ∀ m, (col m).card ≤ C
  covers : ∀ x y, ∃ m, x ∈ row m ∧ y ∈ col m

/-- For each x, the rectangles containing row x must cover all D columns.
Summing the row multiplicities proves the nested-ceiling converse. -/
theorem row_bound {D N C : ℕ} (hc : 0 < C) (f : Cover D N C) :
    D * up D C ≤ N*C := by
  classical
  let rows (x : Fin D) := Finset.univ.filter (fun m => x ∈ f.row m)
  have row_min (x : Fin D) : up D C ≤ (rows x).card := by
    apply (up_le hc).2
    have eq : (rows x).biUnion f.col = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro y
      obtain ⟨m, hr, hy⟩ := f.covers x y
      exact Finset.mem_biUnion.mpr ⟨m, by simpa [rows] using hr, hy⟩
    calc
      D = ((rows x).biUnion f.col).card := by simp [eq]
      _ ≤ ∑ m ∈ rows x, (f.col m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ rows x, C := Finset.sum_le_sum (fun m _ => f.col_card m)
      _ = _ := by simp
  calc
    D * up D C = ∑ _x : Fin D, up D C := by simp
    _ ≤ ∑ x : Fin D, (rows x).card := Finset.sum_le_sum (fun x _ => row_min x)
    _ = ∑ m : Fin N, (f.row m).card := by
      simpa [rows, Finset.bipartiteAbove, Finset.bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := Finset.univ) (t := Finset.univ) (fun (x : Fin D) (m : Fin N) => x ∈ f.row m))
    _ ≤ ∑ _m : Fin N, C := Finset.sum_le_sum (fun m _ => f.row_card m)
    _ = _ := by simp

/-- A lifted cyclic column interval starts at floor(t q D / n).
After n labels the starts have advanced by exactly q full turns. -/
private def start (p n t : ℕ) : ℕ := t*p/n

private theorem bracket (f : ℕ → ℕ) (a b v : ℕ) (lo : f a ≤ v)
    (hi : v < f (a+b)) :
    ∃ t, a ≤ t ∧ t < a+b ∧ f t ≤ v ∧ v < f (t+1) := by
  induction b with
  | zero => simp at hi; omega
  | succ b ih =>
    by_cases h : v < f (a+b)
    · obtain ⟨t, h1, h2, h3, h4⟩ := ih h
      exact ⟨t, h1, by omega, h3, h4⟩
    · exact ⟨a+b, by omega, by omega, by omega, by simpa [Nat.add_assoc] using hi⟩

private theorem period {p n : ℕ} (hn : 0 < n) (t : ℕ) :
    start p n t = start p n (t%n) + (t/n)*p := by
  have e := Nat.mod_add_div t n
  conv_lhs => rw [← e]
  simp only [start, Nat.add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ hn]

/-- A cyclic cover at any n between the multiplicity requirement and q².
The row slots are dealt round-robin. The column sets are cyclic intervals. -/
def cyclic {D C q n : ℕ} (hd : 0 < D) (hn : 0 < n)
    (slots : q*D ≤ n*C) (turn : n ≤ q*q) : Cover D n C := by
  let p := q*D
  let rowAt (m j : ℕ) : Fin D := ⟨((m+j*n)/q)%D, Nat.mod_lt _ hd⟩
  let colAt (m j : ℕ) : Fin D := ⟨(start p n m+j)%D, Nat.mod_lt _ hd⟩
  refine ⟨fun m => (Finset.range C).image (rowAt m), fun m => (Finset.range C).image (colAt m),
    fun _ => Finset.card_image_le.trans (by simp), fun _ => Finset.card_image_le.trans (by simp), ?_⟩
  intro x y
  let a := x.val*q
  let f := start p n
  have step (t : ℕ) : f (t+1) ≤ f t+C := by
    change (t+1)*p/n ≤ t*p/n+C
    rw [Nat.succ_mul, ← Nat.add_mul_div_left _ _ hn]
    apply Nat.div_le_div_right
    have hh : p ≤ n*C := slots
    omega
  have reach : f a+D ≤ f (a+q) := by
    change a*p/n+D ≤ (a+q)*p/n
    rw [← Nat.add_mul_div_left _ _ hn, Nat.add_mul]
    apply Nat.div_le_div_right
    have hh := Nat.mul_le_mul_right D turn
    simpa [p, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
  let r := f a % D
  let v := if r ≤ y.val then f a / D * D + y.val else (f a / D + 1)*D + y.val
  have dec : f a / D * D + r = f a := Nat.div_add_mod' _ _
  have rlt : r < D := Nat.mod_lt _ hd
  have hxy := y.isLt
  have window : f a ≤ v ∧ v < f a+D ∧ v%D = y.val := by
    dsimp only [v]
    split <;> rename_i h
    · exact ⟨by omega, by omega, Nat.mul_add_mod_of_lt hxy⟩
    · rw [Nat.succ_mul]
      refine ⟨by omega, by omega, ?_⟩
      rw [← Nat.succ_mul]
      exact Nat.mul_add_mod_of_lt hxy
  obtain ⟨t, hlo, hhi, tv, vt⟩ := bracket f a q v window.1 (by omega)
  let m : Fin n := ⟨t%n, Nat.mod_lt _ hn⟩
  refine ⟨m, Finset.mem_image.mpr ⟨t/n, Finset.mem_range.mpr ?_, ?_⟩,
    Finset.mem_image.mpr ⟨v-f t, Finset.mem_range.mpr ?_, ?_⟩⟩
  · apply (Nat.div_lt_iff_lt_mul hn).2
    have hx := Nat.mul_le_mul_right q (Nat.succ_le_of_lt x.isLt)
    rw [Nat.succ_mul] at hx
    dsimp only [a] at hhi
    have hs : D*q ≤ C*n := by simpa [Nat.mul_comm] using slots
    omega
  · apply Fin.ext
    change ((t%n+(t/n)*n)/q)%D = x.val
    have div : t/q = x.val := Nat.div_eq_of_lt_le hlo (by simpa [a, Nat.succ_mul] using hhi)
    rw [Nat.mul_comm (t/n), Nat.mod_add_div, div, Nat.mod_eq_of_lt x.isLt]
  · have := step t
    omega
  · apply Fin.ext
    change (start p n (t%n)+(v-f t))%D = y.val
    have e : f t = start p n (t%n) + ((t/n)*q)*D := by
      simpa only [f, p, Nat.mul_assoc] using period (p := p) hn t
    have e' : start p n (t%n)+(v-f t)+((t/n)*q)*D = v := by omega
    calc
      _ = (start p n (t%n)+(v-f t)+((t/n)*q)*D)%D := (Nat.add_mul_mod_self_right ..).symm
      _ = y.val := by rw [e', window.2.2]

/-- Embed a cover into a larger message alphabet using empty spare rectangles. -/
def enlarge {D n N C : ℕ} (f : Cover D n C) (h : n ≤ N) : Cover D N C := by
  let ext (a : Fin n → Finset (Fin D)) (m : Fin N) :=
    if h' : m.val < n then a ⟨m.val,h'⟩ else ∅
  have size (a : Fin n → Finset (Fin D)) (ok : ∀ m, (a m).card ≤ C) (m : Fin N) :
      (ext a m).card ≤ C := by
    dsimp [ext]
    split
    · apply ok
    · simp
  refine ⟨ext f.row, ext f.col, size _ f.row_card, size _ f.col_card, ?_⟩
  intro x y
  obtain ⟨m, hx, hy⟩ := f.covers x y
  exact ⟨m.castLE h, by simpa [ext, m.isLt] using hx, by simpa [ext, m.isLt] using hy⟩

def minimum (D C : ℕ) : ℕ := up (D * up D C) C

theorem exact_cover {D C N : ℕ} (hd : 0 < D) (hc : 0 < C) :
    Nonempty (Cover D N C) ↔ minimum D C ≤ N := by
  constructor
  · rintro ⟨f⟩
    exact (up_le hc).2 (row_bound hc f)
  · intro bound
    let q := up D C
    let n := minimum D C
    have fits : D ≤ q*C := (up_le hc).1 le_rfl
    have pos : 0 < q := by
      by_contra! h
      simp_all
    have slots : D*q ≤ n*C := (up_le hc).1 le_rfl
    have hn : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      rw [hz, Nat.zero_mul] at slots
      exact (Nat.not_lt_of_ge slots) (Nat.mul_pos hd pos)
    have turn : n ≤ q*q := (up_le hc).2 (by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left q fits)
    exact ⟨enlarge (cyclic hd hn (by simpa [Nat.mul_comm] using slots) turn) bound⟩

/-- Any subset of the source alphabet decoded exactly by one reader has at most
C elements. Enumerating the subset in increasing order permits arbitrary gaps. -/
private theorem fixed_card {D w s T : ℕ}
    (r : Reader (2^s) (Fin (2^w)) (Fin (2^w))) (S : Finset (Fin D))
    (ok : ∀ x ∈ S, (read r PairCacheUpper.comparator x T).val = x.val) :
    S.card ≤ Capacity.capacity s T := by
  cases e : S.card with
  | zero => omega
  | succ n =>
    let f := S.orderEmbOfFin e
    let g (i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩
    let grid (i : ℕ) := f (g i)
    have mono (i : ℕ) : grid i ≤ grid (i+1) := f.monotone (by
      change min i n ≤ min (i+1) n
      omega)
    have cap := ordered_capacity r PairCacheUpper.comparator grid (fun c i h => by
      simp only [PairCacheUpper.comparator, decide_eq_true_eq] at h ⊢
      exact h.trans (mono i)) T n (by
        intro i hi he
        have v := congrArg Fin.val he
        rw [ok _ (S.orderEmbOfFin_mem e _), ok _ (S.orderEmbOfFin_mem e _)] at v
        have gi : g i = g (i+1) := f.injective (Fin.ext v)
        have gv := congrArg Fin.val gi
        simp only [g, Nat.min_eq_left (by omega : i ≤ n),
          Nat.min_eq_left (by omega : i+1 ≤ n)] at gv
        omega)
    simpa only [Capacity.closedForm] using cap

private theorem decoder_for_set {D w s T : ℕ} (word : D ≤ 2^w)
    (S : Finset (Fin D)) (fits : S.card ≤ Capacity.capacity s T) :
    ∃ r : Reader (2^s) (Fin (2^w)) (Fin (2^w)),
      ∀ x ∈ S, (read r PairCacheUpper.comparator x T).val = x.val := by
  let e := S.orderIsoOfFin rfl
  let entry (j : ℕ) : Fin (2^w) := if hj : j < S.card then
    ⟨(e ⟨j,hj⟩).val.val, (e ⟨j,hj⟩).val.isLt.trans_le word⟩ else M6Upper.state w 0
  obtain ⟨digit, ok⟩ := M6Upper.reader_attain T s S.card fits
  refine ⟨OrderedADC.certifyReader digit S.card entry entry, ?_⟩
  intro x hx
  let i := e.symm ⟨x,hx⟩
  have ei : e i = ⟨x,hx⟩ := e.apply_symm_apply _
  have ex : (e i).val.val = x.val := congrArg (fun u : S => u.val.val) ei
  have calib (c : ℕ) (_ : 0 < c) (hc : c < S.card) :
      PairCacheUpper.comparator (entry c) x = M6Upper.atLeast c i.val := by
    simp only [PairCacheUpper.comparator, entry, dite_eq_left hc, M6Upper.atLeast]
    apply decide_eq_decide.mpr
    change ((e ⟨c,hc⟩).val ≤ x) ↔ (⟨c,hc⟩ : Fin S.card) ≤ i
    calc
      _ ↔ (e ⟨c,hc⟩).val ≤ (e i).val := by rw [ei]
      _ ↔ _ := e.le_iff_le
  rw [OrderedADC.read_physical digit entry entry PairCacheUpper.comparator
    (fun _ => i.val) x i.isLt calib, ok _ i.isLt]
  simpa only [entry, dite_eq_left i.isLt] using ex

/-- Characterization for the original finite-word physical threshold interface. -/
theorem feasible_iff {D N w s T : ℕ} (hd : 0 < D) :
    PairFrontier.Feasible D N w s T ↔ D ≤ 2^w ∧ minimum D (Capacity.capacity s T) ≤ N := by
  classical
  have hc : 0 < Capacity.capacity s T := by rw [← Capacity.closedForm]; omega
  constructor
  · intro works
    obtain ⟨encode, decode, ok⟩ := works
    let x0 : Fin D := ⟨0,hd⟩
    have hn : 0 < N := Nat.zero_lt_of_lt (encode (x0,x0)).isLt
    have word := (PairFrontier.finite_lower _ _ _ _ _ hd hn ⟨encode,decode,ok⟩).1
    refine ⟨word, (exact_cover hd hc).1 ?_⟩
    let side (m : Fin N) (b : Bool) := Finset.univ.filter (fun x : Fin D =>
      (read (decode m b) PairCacheUpper.comparator x T).val = x.val)
    have size (m : Fin N) (b : Bool) : (side m b).card ≤ Capacity.capacity s T :=
      fixed_card (decode m b) _ (by simp [side])
    refine ⟨⟨fun m => side m false, fun m => side m true,
      fun m => size m false, fun m => size m true, ?_⟩⟩
    intro x y
    exact ⟨encode (x,y), by simpa [side, PairCacheUpper.coordinate] using ok (x,y) false,
      by simpa [side, PairCacheUpper.coordinate] using ok (x,y) true⟩
  · rintro ⟨word, bound⟩
    obtain ⟨f⟩ := (exact_cover hd hc).2 bound
    let side (m : Fin N) (b : Bool) := if b then f.col m else f.row m
    have size (m : Fin N) (b : Bool) : (side m b).card ≤ Capacity.capacity s T := by
      cases b
      · exact f.row_card m
      · exact f.col_card m
    have readers (m : Fin N) (b : Bool) := decoder_for_set word (side m b) (size m b)
    let encode (p : Fin D × Fin D) := (f.covers p.1 p.2).choose
    refine ⟨encode, fun m b => (readers m b).choose, ?_⟩
    intro p b
    apply (readers (encode p) b).choose_spec
    cases b
    · exact (f.covers p.1 p.2).choose_spec.1
    · exact (f.covers p.1 p.2).choose_spec.2

/-- In the first nondivisible strip the only two possible minima are 3 and 4. -/
theorem first_strip {D C : ℕ} (lo : C < D) (hi : D ≤ 2*C) :
    minimum D C = if 2*D ≤ 3*C then 3 else 4 := by
  have hc : 0 < C := by omega
  have q : up D C = 2 := by
    have h2 := (up_le (d := D) (n := 2) hc).2 hi
    have h1 : ¬ up D C ≤ 1 := by simpa [up_le hc] using Nat.not_le.mpr lo
    omega
  unfold minimum
  rw [q]
  split <;> rename_i h
  · have upper := (up_le (d := D*2) (n := 3) hc).2 (by omega)
    have lower : ¬ up (D*2) C ≤ 2 := by rw [up_le hc]; omega
    omega
  · have upper := (up_le (d := D*2) (n := 4) hc).2 (by omega)
    have lower : ¬ up (D*2) C ≤ 3 := by rw [up_le hc]; omega
    omega

#print axioms row_bound
#print axioms cyclic
#print axioms exact_cover
#print axioms feasible_iff
#print axioms first_strip
end M6.NonDivisiblePair



