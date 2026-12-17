import Std

/-!
On the uniform mesh i/N, 0 ≤ i < N, subtracting the known center j and
adding the known h/N changes the two reports j+i/N ± h/N into nonnegative
ticks i and i+2h.  The number of elementary equally likely outcomes, rather
than a floating-point risk, is used below.
-/
namespace M5Boundary

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_congr {n : Nat} {f g : Nat → Nat}
    (agree : ∀ k, k < n → f k = g k) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun k hk => agree k (by omega)), agree n (by omega)]

theorem total_segments (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun k => f (a+k)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    change total (a+b) f + f (a+b) =
      total a f + (total b (fun k => f (a+k)) + f (a+b))
    rw [ih, Nat.add_assoc]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun k => f k + g k) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_const (n c : Nat) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.succ_mul]

/-- Support of either sign. The argument origin is the lower endpoint
after the common observation shift by h, in mesh ticks. -/
def attainable (origin N h y : Nat) : Prop :=
  ∃ i, i < N ∧ (y = origin+i ∨ y = origin+i+2*h)

theorem support_iff (origin N h y : Nat) (hs : 2*h ≤ N) :
    attainable origin N h y ↔ origin ≤ y ∧ y < origin+N+2*h := by
  constructor
  · rintro ⟨i, hi, h₀ | h₁⟩ <;> omega
  · rintro ⟨hy, hEnd⟩
    by_cases hz : y < origin+N
    · exact ⟨y-origin, by omega, Or.inl (by omega)⟩
    · exact ⟨y-origin-2*h, by omega, Or.inr (by omega)⟩

theorem adjacent_overlap (origin N h y : Nat) (hs : 2*h ≤ N) :
    (attainable origin N h y ∧ attainable (origin+N) N h y) ↔
       origin+N ≤ y ∧ y < origin+N+2*h := by
  rw [support_iff _ _ _ _ hs, support_iff _ _ _ _ hs]; omega

theorem separated_support (a b N h y : Nat)
    (hs : 2*h ≤ N) (apart : a+2*N ≤ b) :
    ¬ (attainable a N h y ∧ attainable b N h y) := by
  rw [support_iff _ _ _ _ hs, support_iff _ _ _ _ hs]; omega

def miss (guess truth : Bool) : Nat := if guess = truth then 0 else 1

theorem misses_sum (b : Bool) : miss b false + miss b true = 1 := by
  cases b <;> rfl

/-- Sum of the four error counts on the two equally likely branches with
origins 0 and N (false and true) and two equiprobable noise signs. -/
def adjacentErrors (N h : Nat) (d : Nat → Bool) : Nat :=
  total N (fun i => miss (d i) false) +
  total N (fun i => miss (d (i+2*h)) false) +
  total N (fun i => miss (d (N+i)) true) +
  total N (fun i => miss (d (N+i+2*h)) true)

theorem adjacent_lower (N h : Nat) (hs : 2*h ≤ N) (d : Nat → Bool) :
    2*h ≤ adjacentErrors N h d := by
  let a := N-2*h
  let b := 2*h
  have ab : a+b=N := by dsimp [a,b]; omega
  have ba : b+a=N := by omega
  have left := total_segments a b (fun i => miss (d (i+2*h)) false)
  have right := total_segments b a (fun i => miss (d (N+i)) true)
  rw [ab] at left
  rw [ba] at right
  have al : total b (fun k => miss (d (a+k+2*h)) false) =
      total b (fun k => miss (d (N+k)) false) := by
    apply total_congr; intro k _
    have e : a+k+2*h=N+k := by dsimp [a] at *; omega
    rw [e]
  have mass : total b (fun k => miss (d (N+k)) false) +
      total b (fun k => miss (d (N+k)) true) = b := by
    rw [←total_add]
    simp only [misses_sum, total_const, Nat.mul_one]
  unfold adjacentErrors
  change b ≤ _
  omega

/-- The threshold at the left endpoint of the second interval attains
the lower bound exactly. Ties in the 2h overlapping ticks go right. -/
theorem adjacent_threshold (N h : Nat) (hs : 2*h ≤ N) :
    adjacentErrors N h (fun y => decide (N ≤ y)) = 2*h := by
  let a := N-2*h
  let b := 2*h
  have ab : a+b=N := by dsimp [a,b]; omega
  have zero_sum (n : Nat) (f : Nat → Nat) (hf : ∀ i, i<n → f i=0) :
      total n f=0 := by rw [total_congr hf, total_const, Nat.mul_zero]
  have ll : total N (fun i => miss (decide (N ≤ i)) false) = 0 := by
    apply zero_sum
    intro i hi; simp [miss, show ¬N≤i by omega]
  have rr : total N (fun i => miss (decide (N ≤ N+i)) true) = 0 := by
    apply zero_sum
    intro i hi; simp [miss, show N≤N+i by omega]
  have rp : total N (fun i => miss (decide (N ≤ N+i+2*h)) true) = 0 := by
    apply zero_sum
    intro i hi; simp [miss, show N≤N+i+2*h by omega]
  have lp := total_segments a b (fun i => miss (decide (N ≤ i+2*h)) false)
  rw [ab] at lp
  have zl : total a (fun i => miss (decide (N ≤ i+2*h)) false) = 0 := by
    apply zero_sum
    intro i hi; simp [miss, show ¬N≤i+2*h by dsimp [a] at hi; omega]
  have ob : total b (fun k => miss (decide (N ≤ a+k+2*h)) false) = b := by
    have eq : ∀ k, k < b → miss (decide (N ≤ a+k+2*h)) false = 1 := by
      intro k _; simp [miss, show N≤a+k+2*h by dsimp [a]; omega]
    rw [total_congr eq, total_const, Nat.mul_one]
  unfold adjacentErrors
  rw [ll, rr, rp, lp, zl, ob]
  simp [b]

/-- If two different sheets have the *same* origin, each report has
the same conditional distribution. Exactly half of the 4N elementary
outcomes are misclassified, for every decoder. -/
theorem coincident_errors (N h : Nat) (d : Nat → Bool) :
    total N (fun i => miss (d i) false + miss (d i) true) +
    total N (fun i => miss (d (i+2*h)) false + miss (d (i+2*h)) true)
      = 2*N := by
  simp only [misses_sum, total_const, Nat.mul_one]; omega

/-- With the sheet known, undo the deterministic h-tick observation
shift, truncating at zero. Both possible reports are within h ticks of i. -/
theorem known_sheet_error (i h y : Nat) (report : y=i ∨ y=i+2*h) :
    y-h ≤ i+h ∧ i ≤ y-h+h := by rcases report with h₀ | h₁ <;> omega

def sq (u : Int) : Nat := u.natAbs * u.natAbs

theorem square_pair (u v : Int) :
    sq (u+v) + sq (u-v) = (sq u + sq u) + (sq v + sq v) := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, sq, Int.natAbs_mul_self, Int.add_mul,
    Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

/-- Integer numerator of any rational estimate d(y)/q and its squared
losses, with q² suppressed from the common denominator. -/
def cost (q : Nat) (d : Nat → Int) (y i : Nat) : Nat :=
  sq (d y - ((q*i : Nat) : Int))

theorem interior_square_pair (q h i : Nat) (d : Nat → Int) :
    cost q d (2*h+i) (2*h+i) + cost q d (2*h+i) i =
    (cost q d (2*h+i) (h+i) + cost q d (2*h+i) (h+i)) +
       (q*h)*(q*h) + (q*h)*(q*h) := by
  let y := 2*h+i
  let v := ((q*h : Nat) : Int)
  let u := d y - ((q*(h+i) : Nat) : Int)
  have hu : d y - ((q*i : Nat) : Int) = u+v := by
    dsimp only [u,v]; rw [Nat.mul_add, Int.natCast_add]; omega
  have hv : d y - ((q*(2*h+i) : Nat) : Int) = u-v := by
    have aux : q*(2*h+i) = (q*h+q*h) + q*i := by
      have e : 2*h=h+h := by omega
      rw [e, Nat.mul_add, Nat.mul_add]
    dsimp only [u,v]
    rw [aux, Nat.mul_add, Int.natCast_add, Int.natCast_add, Int.natCast_add]
    omega
  change sq (d y - ((q*(2*h+i) : Nat) : Int)) + sq (d y - ((q*i : Nat) : Int)) =
    (sq u + sq u) + (q*h)*(q*h) + (q*h)*(q*h)
  rw [hu, hv, Nat.add_comm (sq (u-v)), square_pair]
  have sv : sq v = (q*h)*(q*h) := rfl
  rw [sv, Nat.add_assoc (sq u + sq u)]

def coordinateErrors (N h q : Nat) (d : Nat → Int) : Nat :=
  total N (fun i => cost q d i i) + total N (fun i => cost q d (2*h+i) i)

/-- The singleton/pair/singleton fibers of the known-sheet observation,
grouped by observed tick y. This equality rearranges all 2N outcomes. -/
theorem coordinate_blocks (N h q : Nat) (hs : 2*h≤N) (d : Nat → Int) :
    coordinateErrors N h q d =
      total (2*h) (fun y => cost q d y y) +
      total (N-2*h) (fun i => cost q d (2*h+i) (2*h+i) + cost q d (2*h+i) i) +
      total (2*h) (fun k => cost q d (2*h+((N-2*h)+k)) ((N-2*h)+k)) := by
  let a := N-2*h
  let b := 2*h
  have ab : a+b=N := by dsimp [a,b]; omega
  have ba : b+a=N := by omega
  have left := total_segments b a (fun i => cost q d i i)
  have right := total_segments a b (fun i => cost q d (2*h+i) i)
  rw [ab] at right
  rw [ba] at left
  unfold coordinateErrors
  rw [left, right, total_add]
  dsimp [a,b]
  omega

theorem total_mono {n : Nat} {f g : Nat → Nat}
    (le : ∀ k, k<n → f k ≤ g k) : total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun k hk => le k (by omega))) (le n (by omega))

theorem coordinate_lower (N h q : Nat) (hs : 2*h≤N) (d : Nat → Int) :
    (N-2*h) * ((q*h)*(q*h) + (q*h)*(q*h)) ≤ coordinateErrors N h q d := by
  rw [coordinate_blocks _ _ _ hs]
  have localLower : ∀ i, i<N-2*h → (q*h)*(q*h)+(q*h)*(q*h) ≤
        cost q d (2*h+i) (2*h+i) + cost q d (2*h+i) i := by
    intro i _; rw [interior_square_pair]; omega
  have lo := total_mono localLower
  rw [total_const] at lo
  omega

/-- Optimizing midpoint on a doubleton fiber; on the tails the observed
tick determines i uniquely. The rational numerator q multiplies the
whole estimate. -/
def midpoint (N h q y : Nat) : Int :=
  ((q*(if y<2*h then y else if y<N then y-h else y-2*h) : Nat) : Int)

theorem coordinate_midpoint (N h q : Nat) (hs : 2*h≤N) :
    coordinateErrors N h q (midpoint N h q) =
      (N-2*h) * ((q*h)*(q*h) + (q*h)*(q*h)) := by
  rw [coordinate_blocks _ _ _ hs]
  have zero_cost (d : Nat → Int) (y i : Nat) (choose : d y = ((q*i : Nat) : Int)) :
      cost q d y i = 0 := by simp [cost, choose, sq]
  have left (y : Nat) (hy : y<2*h) : cost q (midpoint N h q) y y=0 := by
    apply zero_cost; simp [midpoint, hy]
  have right (k : Nat) (_ : k<2*h) :
      cost q (midpoint N h q) (2*h+((N-2*h)+k)) ((N-2*h)+k) = 0 := by
    apply zero_cost
    have h0 : ¬ 2*h+((N-2*h)+k)<2*h := by omega
    have h1 : ¬ 2*h+((N-2*h)+k)<N := by omega
    have sub : 2*h+((N-2*h)+k)-2*h = (N-2*h)+k := by omega
    simp only [midpoint, ite_eq_right h0, ite_eq_right h1, sub]
  have middle (i : Nat) (hi : i<N-2*h) :
      cost q (midpoint N h q) (2*h+i) (2*h+i) +
      cost q (midpoint N h q) (2*h+i) i = (q*h)*(q*h)+(q*h)*(q*h) := by
    rw [interior_square_pair]
    have m : cost q (midpoint N h q) (2*h+i) (h+i)=0 := by
      apply zero_cost
      have h0 : ¬ 2*h+i<2*h := by omega
      have h1 : 2*h+i<N := by omega
      have h2 : 2*h+i-h=h+i := by omega
      simp [midpoint, h0, h1, h2]
    omega
  rw [total_congr left, total_congr middle, total_congr right]
  simp [total_const]

end M5Boundary

#print axioms M5Boundary.total_congr
#print axioms M5Boundary.total_segments
#print axioms M5Boundary.total_add
#print axioms M5Boundary.total_const
#print axioms M5Boundary.support_iff
#print axioms M5Boundary.adjacent_overlap
#print axioms M5Boundary.separated_support
#print axioms M5Boundary.misses_sum
#print axioms M5Boundary.adjacent_lower
#print axioms M5Boundary.adjacent_threshold
#print axioms M5Boundary.coincident_errors
#print axioms M5Boundary.known_sheet_error
#print axioms M5Boundary.square_pair
#print axioms M5Boundary.interior_square_pair
#print axioms M5Boundary.coordinate_blocks
#print axioms M5Boundary.total_mono
#print axioms M5Boundary.coordinate_lower
#print axioms M5Boundary.coordinate_midpoint
