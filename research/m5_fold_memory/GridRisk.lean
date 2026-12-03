import Boundary

/-! Quantitative fixed-policy certificate for a single late query.
The effective column j(x) includes its query, chosen action and message.
Multiplying sheet loss by N² places it in squared-tick units. -/
namespace M5Grid
open M5Boundary
variable {H M : Type} [DecidableEq H]

def Gap (j : H → Nat) (m : H → M) (g : Nat) : Prop :=
  ∀ x z, x ≠ z → m x = m z → j x+g ≤ j z ∨ j z+g ≤ j x

def origin (N : Nat) (j : H → Nat) (x : H) := j x * N

def err (guess truth : H) : Nat := if guess = truth then 0 else 1

def branchErrors (j : H → Nat) (m : H → M) (N h : Nat)
    (d : M → Nat → H × Nat) (x : H) : Nat :=
  total N (fun i => err (d (m x) (origin N j x+i)).1 x) +
  total N (fun i => err (d (m x) (origin N j x+(2*h+i))).1 x)

def residualErrors (j : H → Nat) (m : H → M) (N h : Nat)
    (d : M → Nat → H × Nat) (x : H) : Nat :=
  coordinateErrors N h 1 (fun v => ((d (m x) (origin N j x+v)).2 : Int))

def risk (j : H → Nat) (m : H → M) (N h : Nat)
    (d : M → Nat → H × Nat) (x : H) : Nat :=
  (N*N)*branchErrors j m N h d x + residualErrors j m N h d x

theorem interior_floor (j : H → Nat) (m : H → M) (N h : Nat)
    (hs : 2*h≤N) (d : M → Nat → H × Nat) (x : H) :
    (N-2*h)*(h*h + h*h) ≤ risk j m N h d x := by
  have lb := coordinate_lower N h 1 hs (fun v => ((d (m x) (origin N j x+v)).2 : Int))
  simp only [Nat.one_mul] at lb
  unfold risk residualErrors
  omega

/-- Arbitrary output labels can be projected onto a pair; a third guessed
label still incurs an error for both true labels. -/
theorem project_pair (x z u : H) (different : x ≠ z) :
    miss (decide (u ≠ x)) false ≤ err u x ∧ miss (decide (u ≠ x)) true ≤ err u z := by
  by_cases ux : u=x
  · subst u; simp [miss, err, different]
  · simp [miss, err, ux]

theorem touching_lower (j : H → Nat) (m : H → M) (N h : Nat)
    (hs : 2*h≤N) (d : M → Nat → H × Nat) (x z : H) (xz : x ≠ z)
    (same : m x = m z) (touch : j x+1 = j z) :
    2*h ≤ branchErrors j m N h d x + branchErrors j m N h d z := by
  let b := origin N j x
  let f := fun y => decide ((d (m x) (b+y)).1 ≠ x)
  have zo : origin N j z=b+N := by simp [b,origin,←touch,Nat.add_mul]
  have lb := adjacent_lower N h hs f
  unfold adjacentErrors at lb
  have lo (u : Nat → Nat) :
      total N (fun i => miss (f (u i)) false) ≤
      total N (fun i => err (d (m x) (b+u i)).1 x) :=
    total_mono (fun i _ => (project_pair x z _ xz).1)
  have hi (u : Nat → Nat) :
      total N (fun i => miss (f (N+u i)) true) ≤
      total N (fun i => err (d (m x) (b+(N+u i))).1 z) :=
    total_mono (fun i _ => (project_pair x z _ xz).2)
  have a := lo id
  have b' := lo (fun i => 2*h+i)
  have c := hi id
  have d' := hi (fun i => 2*h+i)
  simp only [id_eq] at a c
  have eq1 : (fun i => miss (f (i+2*h)) false) = (fun i => miss (f (2*h+i)) false) := by
    funext i; rw [Nat.add_comm]
  have eq2 : (fun i => miss (f (N+i+2*h)) true) = (fun i => miss (f (N+(2*h+i))) true) := by
    funext i; rw [show N+i+2*h=N+(2*h+i) by omega]
  rw [eq1,eq2] at lb
  unfold branchErrors
  rw [←same,zo]
  change _ ≤ (_ + _) + (_ + _)
  simp only [Nat.add_assoc b N]
  dsimp only [b] at *
  omega

theorem coincident_lower (j : H → Nat) (m : H → M) (N h : Nat)
    (d : M → Nat → H × Nat) (x z : H) (xz : x ≠ z)
    (same : m x=m z) (tied : j x=j z) :
    2*N ≤ branchErrors j m N h d x + branchErrors j m N h d z := by
  let b := origin N j x
  have zo : origin N j z=b := by simp [b, origin, tied]
  have combined (u : Nat → Nat) :
      N ≤ total N (fun i => err (d (m x) (b+u i)).1 x) +
          total N (fun i => err (d (m x) (b+u i)).1 z) := by
    have pt (i : Nat) : 1 ≤ err (d (m x) (b+u i)).1 x + err (d (m x) (b+u i)).1 z := by
      have hg := project_pair x z (d (m x) (b+u i)).1 xz
      have := misses_sum (decide ((d (m x) (b+u i)).1 ≠ x))
      omega
    have sm := @total_mono N (fun _ => 1) _ (fun i _ => pt i)
    simpa only [total_const, Nat.mul_one, total_add] using sm
  have l := combined id
  have r := combined (fun i => 2*h+i)
  simp only [id_eq] at l
  unfold branchErrors
  rw [←same,zo]
  dsimp only [b] at *
  omega

theorem failed_gap_lower (j : H → Nat) (m : H → M) (N h : Nat)
    (hs : 2*h≤N) (d : M → Nat → H × Nat) (failed : ¬Gap j m 2) :
    ∃ x z, x ≠ z ∧ (N*N)*(2*h) ≤ risk j m N h d x + risk j m N h d z := by
  classical
  unfold Gap at failed
  simp only [Classical.not_forall, not_imp, not_or] at failed
  obtain ⟨x,z,ne,same,ng,gn⟩ := failed
  refine ⟨x,z,ne,?_⟩
  have e : 2*h ≤ branchErrors j m N h d x + branchErrors j m N h d z := by
    by_cases eq : j x = j z
    · have := coincident_lower j m N h d x z ne same eq; omega
    · by_cases lt : j x < j z
      · exact touching_lower j m N h hs d x z ne same (by omega)
      · have := touching_lower j m N h hs d z x ne.symm same.symm (by omega); omega
  have := Nat.mul_le_mul_left (N*N) e
  rw [Nat.mul_add] at this
  unfold risk
  omega

omit [DecidableEq H] in
theorem fits_unique (j : H → Nat) (m : H → M) (g N w : Nat)
    (separate : Gap j m g) (hs : 2*w≤N) (clearance : N+2*w≤g*N)
    {x z : H} (cell : m x=m z) {y : Nat}
    (hx : attainable (origin N j x) N w y)
    (hz : attainable (origin N j z) N w y) : x=z := by
  apply Classical.byContradiction
  intro ne
  rw [support_iff _ _ _ _ hs] at hx hz
  unfold origin at hx hz
  rcases separate x z ne cell with lt | gt
  · have le := Nat.mul_le_mul_right N lt
    rw [Nat.add_mul] at le
    omega
  · have le := Nat.mul_le_mul_right N gt
    rw [Nat.add_mul] at le
    omega

variable [Inhabited H]

/-- Decode using the entire set of admissible headers in the message cell.
If no header could give the report, take the default; clip the residual
to keep the squared loss bounded on these reports too. -/
noncomputable def decoder (j : H → Nat) (m : H → M) (N w h : Nat)
    (label : M) (y : Nat) : H × Nat := by
  classical
  let sheet : H := if fit : ∃ x, m x=label ∧ attainable (origin N j x) N w y
    then Classical.choose fit else default
  exact (sheet, min N (y-origin N j sheet-h))

omit [DecidableEq H] in
theorem decoder_on_fit (j : H → Nat) (m : H → M) (g N w h : Nat)
    (separate : Gap j m g) (hs : 2*w≤N) (clearance : N+2*w≤g*N)
    (x : H) (y : Nat) (fits : attainable (origin N j x) N w y) :
    decoder j m N w h (m x) y = (x, min N (y-origin N j x-h)) := by
  classical
  have present : ∃ z, m z=m x ∧ attainable (origin N j z) N w y := ⟨x,rfl,fits⟩
  have spec := Classical.choose_spec present
  have which := fits_unique j m g N w separate hs clearance spec.1 spec.2 fits
  simp only [decoder, dite_eq_left present, which]

omit [DecidableEq H] in
theorem decoder_bounded (j : H → Nat) (m : H → M) (N w h : Nat)
    (label : M) (y : Nat) : (decoder j m N w h label y).2 ≤ N := by
  classical
  exact Nat.min_le_left _ _

theorem square_bound {a b Ht : Nat} (l : a≤b+Ht) (r : b≤a+Ht) :
    sq ((a : Int) - (b : Int)) ≤ Ht*Ht := by
  have mag : ((a : Int) - (b : Int)).natAbs ≤ Ht := by
    by_cases pos : (0 : Int) ≤ (a : Int) - (b : Int)
    · have e := Int.natAbs_of_nonneg pos; omega
    · have pos' : (0 : Int) ≤ -((a : Int) - (b : Int)) := by omega
      have e := Int.natAbs_of_nonneg pos'
      rw [Int.natAbs_neg] at e
      omega
  exact Nat.mul_le_mul mag mag

/-- A correctly identified sheet incurs zero branch error and ≤h²
squared tick loss, for each actual sign. -/
theorem good_read (j : H → Nat) (m : H → M) (g N w h : Nat)
    (separate : Gap j m g) (hs : 2*w≤N) (clearance : N+2*w≤g*N)
    (x : H) (v i : Nat) (hi : i<N) (actual : v=i ∨ v=2*h+i)
    (fits : attainable (origin N j x) N w (origin N j x+v)) :
    err (decoder j m N w h (m x) (origin N j x+v)).1 x = 0 ∧
    cost 1 (fun t => ((decoder j m N w h (m x) (origin N j x+t)).2 : Int)) v i ≤ h*h := by
  have decoded := decoder_on_fit j m g N w h separate hs clearance x _ fits
  constructor
  · rw [decoded]; simp [err]
  · unfold cost
    dsimp only
    rw [decoded]
    simp only [Nat.one_mul, Nat.add_sub_cancel_left]
    apply square_bound <;> rcases actual with h₀ | h₁ <;> omega

/-- Uniform upper bound on the loss for an arbitrary read, including
boundary errors and the decoder fallback case. -/
theorem bad_read (j : H → Nat) (m : H → M) (N w h : Nat) (x : H)
    (v i : Nat) (hi : i<N) :
    err (decoder j m N w h (m x) (origin N j x+v)).1 x ≤ 1 ∧
    cost 1 (fun t => ((decoder j m N w h (m x) (origin N j x+t)).2 : Int)) v i ≤ N*N := by
  constructor
  · unfold err; split <;> omega
  · unfold cost; simp only [Nat.one_mul]
    have := decoder_bounded j m N w h (m x) (origin N j x+v)
    apply square_bound <;> omega

omit [Inhabited H] in
/-- If all minus ticks and the first K plus ticks are good, the remaining
N−K plus ticks have a bounded cost. The finite sum is explicit in risk. -/
theorem aggregate_upper (j : H → Nat) (m : H → M) (N h K : Nat) (hk : K≤N)
    (d : M → Nat → H × Nat) (x : H)
    (minor : ∀ i, i<N → err (d (m x) (origin N j x+i)).1 x=0 ∧
      cost 1 (fun t => ((d (m x) (origin N j x+t)).2 : Int)) i i ≤ h*h)
    (major : ∀ i, i<K → err (d (m x) (origin N j x+(2*h+i))).1 x=0 ∧
      cost 1 (fun t => ((d (m x) (origin N j x+t)).2 : Int)) (2*h+i) i ≤ h*h)
    (tail : ∀ i, i<N → err (d (m x) (origin N j x+(2*h+i))).1 x≤1 ∧
      cost 1 (fun t => ((d (m x) (origin N j x+t)).2 : Int)) (2*h+i) i ≤ N*N) :
    risk j m N h d x ≤ (N+K)*(h*h) + (N-K)*(N*N+N*N) := by
  let f := fun i => err (d (m x) (origin N j x+(2*h+i))).1 x
  let c := fun y i => cost 1 (fun t => ((d (m x) (origin N j x+t)).2 : Int)) y i
  have splitB := total_segments K (N-K) f
  have splitC := total_segments K (N-K) (fun i => c (2*h+i) i)
  have nsum : K+(N-K)=N := by omega
  rw [nsum] at splitB splitC
  have z0 := total_congr (fun i (hi : i<N) => (minor i hi).1)
  have z1 := @total_congr K f (fun _ => 0) (fun i hi => (major i hi).1)
  have t1 := @total_mono (N-K) (fun k => f (K+k)) (fun _ => 1)
    (fun k hk' => (tail (K+k) (by omega)).1)
  simp only [total_const, Nat.mul_zero, Nat.mul_one] at z0 z1 t1
  have cb := @total_mono N (fun i => c i i) (fun _ => h*h) (fun i hi => (minor i hi).2)
  have cc := @total_mono K (fun i => c (2*h+i) i) (fun _ => h*h) (fun i hi => (major i hi).2)
  have ct := @total_mono (N-K) (fun k => c (2*h+(K+k)) (K+k)) (fun _ => N*N)
    (fun k hk' => (tail (K+k) (by omega)).2)
  simp only [total_const] at cb cc ct
  have boundB : branchErrors j m N h d x ≤ N-K := by
    unfold branchErrors
    change _ + total N f ≤ _
    rw [z0,splitB,z1]; omega
  have boundC : residualErrors j m N h d x ≤ (N+K)*(h*h)+(N-K)*(N*N) := by
    change total N (fun i => c i i) + total N (fun i => c (2*h+i) i) ≤ _
    rw [splitC,Nat.add_mul]; omega
  have := Nat.mul_le_mul_left (N*N) boundB
  rw [Nat.mul_comm (N*N) (N-K)] at this
  unfold risk
  rw [Nat.mul_add (N-K)]
  omega

theorem robust_upper (j : H → Nat) (m : H → M) (N h : Nat) (hs : 2*h≤N)
    (separate : Gap j m 2) (x : H) :
    risk j m N h (decoder j m N h h) x ≤ (N+N)*(h*h) := by
  have clear : N+2*h≤2*N := by omega
  have minor (i : Nat) (hi : i<N) :=
    good_read j m 2 N h h separate hs clear x i i hi (Or.inl rfl) ⟨i,hi,Or.inl rfl⟩
  have major (i : Nat) (hi : i<N) :=
    good_read j m 2 N h h separate hs clear x (2*h+i) i hi (Or.inr rfl)
       ⟨i,hi,Or.inr (by omega)⟩
  have := aggregate_upper j m N h N (by omega) _ x minor major
    (fun i hi => bad_read j m N h h x _ i hi)
  simpa using this

theorem noiseless_code_linear_upper (j : H → Nat) (m : H → M) (N h : Nat) (hs : 2*h≤N)
    (separate : Gap j m 1) (x : H) :
    risk j m N h (decoder j m N 0 h) x ≤ (N+(N-2*h))*(h*h) + (2*h)*(N*N+N*N) := by
  have hw : 2*0 ≤ N := by omega
  have clear : N+2*0≤1*N := by omega
  have minor (i : Nat) (hi : i<N) :=
    good_read j m 1 N 0 h separate hw clear x i i hi (Or.inl rfl) ⟨i,hi,Or.inl rfl⟩
  have major (i : Nat) (hi : i<N-2*h) :=
    good_read j m 1 N 0 h separate hw clear x (2*h+i) i (by omega) (Or.inr rfl)
       ⟨2*h+i,by omega,Or.inl rfl⟩
  have := aggregate_upper j m N h (N-2*h) (by omega) _ x minor major
    (fun i hi => bad_read j m N 0 h x _ i hi)
  rwa [show N-(N-2*h)=2*h by omega] at this


omit [Inhabited H] in
theorem failed_exact_lower (j : H → Nat) (m : H → M) (N h : Nat)
    (d : M → Nat → H × Nat) (failed : ¬Gap j m 1) :
    ∃ x z, x ≠ z ∧ (N*N)*(2*N) ≤ risk j m N h d x + risk j m N h d z := by
  classical
  unfold Gap at failed
  simp only [Classical.not_forall, not_imp, not_or] at failed
  obtain ⟨x,z,ne,same,ng,gn⟩ := failed
  refine ⟨x,z,ne,?_⟩
  have e := coincident_lower j m N h d x z ne same (by omega)
  have := Nat.mul_le_mul_left (N*N) e
  rw [Nat.mul_add] at this
  unfold risk
  omega

theorem zero_iff_gap (j : H → Nat) (m : H → M) (N : Nat) (pos : 0<N) :
    (∃ d : M → Nat → H × Nat, ∀ x, risk j m N 0 d x=0) ↔ Gap j m 1 := by
  constructor
  · rintro ⟨d, exact_d⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,z,_,lb⟩ := failed_exact_lower j m N 0 d bad
    rw [exact_d x,exact_d z] at lb
    have nz : 0 < (N*N)*(2*N) :=
      Nat.mul_pos (Nat.mul_pos pos pos) (Nat.mul_pos (by decide) pos)
    omega
  · intro good
    refine ⟨decoder j m N 0 0,fun x => ?_⟩
    have := noiseless_code_linear_upper j m N 0 (by omega) good x
    simpa using this

/-- Optional noisy first read: write the label of the unique header whose
shifted value differs from the received tick by at most 2r. Both signs
of any additive first noise in [-r,r] satisfy the supplied support bound. -/
noncomputable def headerEncoder (key : H → Nat) (r : Nat) (m : H → M) (v : Nat) : M := by
  classical
  exact m (if fit : ∃ x, key x ≤ v ∧ v ≤ key x+2*r then Classical.choose fit else default)

omit [DecidableEq H] in
theorem header_correct (key : H → Nat) (r : Nat) (m : H → M)
    (margin : ∀ x z, x ≠ z → key x+2*r < key z ∨ key z+2*r < key x)
    (x : H) (v : Nat) (lo : key x≤v) (hi : v≤key x+2*r) :
    headerEncoder key r m v = m x := by
  classical
  have fit : ∃ z, key z≤v ∧ v≤key z+2*r := ⟨x,lo,hi⟩
  have spec := Classical.choose_spec fit
  have ident : Classical.choose fit = x := by
    apply Classical.byContradiction
    intro different
    rcases margin _ _ different with left | right <;> omega
  simp only [headerEncoder, dite_eq_left fit, ident]

end M5Grid

#print axioms M5Grid.interior_floor
#print axioms M5Grid.project_pair
#print axioms M5Grid.touching_lower
#print axioms M5Grid.coincident_lower
#print axioms M5Grid.failed_gap_lower
#print axioms M5Grid.fits_unique
#print axioms M5Grid.decoder_on_fit
#print axioms M5Grid.decoder_bounded
#print axioms M5Grid.square_bound
#print axioms M5Grid.good_read
#print axioms M5Grid.bad_read
#print axioms M5Grid.aggregate_upper
#print axioms M5Grid.robust_upper
#print axioms M5Grid.noiseless_code_linear_upper
#print axioms M5Grid.failed_exact_lower
#print axioms M5Grid.zero_iff_gap
#print axioms M5Grid.header_correct
