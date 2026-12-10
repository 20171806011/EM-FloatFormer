import Std

/-! Kernel-checked combinatorics and sign cancellation; no imported model,
FFT library, floating point, or learned-checkpoint assumptions. -/
namespace PhaseIslands

/-- A sample in [t,t+w+h) cannot come from each of two islands if at least
w+h zero samples separate the islands. Left island ends at e (exclusive). -/
theorem footprint_excludes_distinct_islands
    (s e gap w h i j : Nat) (first : i < e) (second : e+gap ≤ j)
    (before : s ≤ i) (after : j < s+w+h)
    (wide : w+h ≤ gap) : False := by omega

theorem max_footprint (w : Nat) (hw : w=64 ∨ w=256 ∨ w=1024) :
    w + w / 4 ≤ 1280 := by rcases hw with rfl | rfl | rfl <;> decide

/-- Coordinate witness of the sesquilinear cancellation, over integers.
Real/complex STFT linearity is used separately in the written argument. -/
def signed (b : Bool) (x : Int) : Int := if b then -x else x
theorem same_sign_product (b : Bool) (x y : Int) :
    signed b x * signed b y = x*y := by cases b <;> simp [signed, Int.neg_mul, Int.mul_neg]

/-- General version avoiding any commitment to a numeric implementation:
a local coefficient may carry an island's sign or be zero. -/
theorem compatible_sign_product (b c : Bool) (x y : Int)
    (locality : b = c ∨ x = 0 ∨ y = 0) :
    signed b x * signed c y = x*y := by
  rcases locality with rfl | rfl | rfl
  · exact same_sign_product _ _ _
  · cases b <;> cases c <;> simp [signed]
  · cases b <;> cases c <;> simp [signed]

structure World where
  amp : Bool
  phase12 : Bool
  phase13 : Bool
deriving DecidableEq

abbrev Code := Bool × Bool
def keep (x : World) : Code := (x.amp, x.phase12)
def drop (x : World) : Code := (x.amp, x.phase13)

theorem indistinguishable_objective {T M : Type} (targets : M → Bool → T)
    (m : M) (x : World) :
    targets m (keep x).1 = targets m x.amp ∧
    targets m (drop x).1 = targets m x.amp := ⟨rfl, rfl⟩

theorem both_codes_onto (a b : Bool) :
    (∃ x, keep x = (a,b)) ∧ (∃ x, drop x = (a,b)) :=
  ⟨⟨⟨a,b,false⟩,rfl⟩,⟨⟨a,false,b⟩,rfl⟩⟩

theorem good_recovers (x : World) : (keep x).2 = x.phase12 := rfl

theorem bad_one_hit (read : Code → Bool) (a nuisance : Bool) :
    (if read (drop ⟨a,false,nuisance⟩) = false then 1 else 0) +
    (if read (drop ⟨a,true,nuisance⟩) = true then 1 else 0) = 1 := by
  change (if read (a,nuisance) = false then 1 else 0) +
         (if read (a,nuisance) = true then 1 else 0) = 1
  cases read (a,nuisance) <;> decide

theorem singleton_can_fit (x : World) :
    ∃ d : Code → Bool, d (drop x) = x.phase12 := ⟨fun _ => x.phase12,rfl⟩

/-- Undirected graph of coherent *signed* pair measurements. -/
inductive Walk {V : Type} (E : V → V → Prop) : V → V → Prop
  | stay (v : V) : Walk E v v
  | step {v w z : V} : Walk E v w → (E w z ∨ E z w) → Walk E v z

def edgeDiff (x : V → Bool) (v w : V) := xor (x v) (x w)
def gap (x y : V → Bool) (v : V) := xor (x v) (y v)

theorem same_edge_iff (x y : V → Bool) (v w : V) :
    edgeDiff x v w = edgeDiff y v w ↔ gap x y v = gap x y w := by
  unfold edgeDiff gap
  cases x v <;> cases x w <;> cases y v <;> cases y w <;> decide

theorem gap_fixed_on_walk {V : Type} {E : V → V → Prop} (x y : V → Bool)
    (same : ∀ v w, E v w → edgeDiff x v w = edgeDiff y v w)
    {a b : V} (p : Walk E a b) : gap x y a = gap x y b := by
  induction p with
  | stay => rfl
  | @step w z _ e ih =>
    rcases e with e | e
    · exact ih.trans ((same_edge_iff x y w z).mp (same w z e))
    · exact ih.trans (((same_edge_iff x y z w).mp (same z w e)).symm)

theorem connected_recovers_all {V : Type} {E : V → V → Prop} (x y : V → Bool)
    (same : ∀ v w, E v w → edgeDiff x v w = edgeDiff y v w)
    (connected : ∀ a b, Walk E a b) (a b : V) :
    edgeDiff x a b = edgeDiff y a b :=
  (same_edge_iff x y a b).mpr (gap_fixed_on_walk x y same (connected a b))

/-- Converse for a *specific* target pair. All measured edges can agree
while the a-to-b phase differs exactly when no measured path joins a,b. -/
theorem exact_pair_identifiability {V : Type} (E : V → V → Prop) (a b : V) :
    (∀ x y : V → Bool,
       (∀ v w, E v w → edgeDiff x v w = edgeDiff y v w) →
       edgeDiff x a b = edgeDiff y a b) ↔ Walk E a b := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    let col : V → Bool := fun v => decide (Walk E a v)
    have ca : col a = true := by simp [col, Walk.stay]
    have cb : col b = false := by simp [col, absent]
    have eqc (v w : V) (e : E v w) : col v = col w := by
      have iff : Walk E a v ↔ Walk E a w :=
        ⟨fun p => Walk.step p (Or.inl e), fun p => Walk.step p (Or.inr e)⟩
      simp [col, iff]
    have edges (v w : V) (e : E v w) :
        edgeDiff (fun _ : V => false) v w = edgeDiff col v w := by
      simp only [edgeDiff,eqc v w e]; cases col w <;> decide
    have eq := h (fun _ => false) col edges
    simp [edgeDiff,ca,cb] at eq
  · intro reachable x y same
    exact (same_edge_iff x y a b).mpr (gap_fixed_on_walk x y same reachable)


/-- One distinguished reference plus a collection of other islands. -/
def anchored (bits : V → Bool) : Option V → Bool
  | none => false
  | some v => bits v

theorem anchored_target (bits : V → Bool) (v : V) :
    edgeDiff (anchored bits) none (some v) = bits v := by
  change xor false (bits v) = bits v
  cases bits v <;> decide

/-- Any message sufficient for every relative query must distinguish every
assignment of signs at the non-reference islands. No linearity assumed. -/
theorem all_late_queries_need_all_bits
    {V C : Type} (encode : (Option V → Bool) → C) (decode : C → V → Bool)
    (ok : ∀ (s : Option V → Bool) v, decode (encode s) v = edgeDiff s none (some v))
    (b c : V → Bool) (h : encode (anchored b) = encode (anchored c)) : b = c := by
  funext v
  have hh := congrArg (fun code => decode code v) h
  simpa only [ok, anchored_target] using hh

/-- Conversely the reference-relative bits themselves answer all pairs. -/
theorem two_anchor_reads_give_pair (s : Option V → Bool) (v w : V) :
    xor (edgeDiff s none (some v)) (edgeDiff s none (some w)) =
      edgeDiff s (some v) (some w) := by
  unfold edgeDiff
  cases s none <;> cases s (some v) <;> cases s (some w) <;> decide

end PhaseIslands

#print axioms PhaseIslands.footprint_excludes_distinct_islands
#print axioms PhaseIslands.max_footprint
#print axioms PhaseIslands.same_sign_product
#print axioms PhaseIslands.compatible_sign_product
#print axioms PhaseIslands.indistinguishable_objective
#print axioms PhaseIslands.both_codes_onto
#print axioms PhaseIslands.good_recovers
#print axioms PhaseIslands.bad_one_hit
#print axioms PhaseIslands.singleton_can_fit
#print axioms PhaseIslands.same_edge_iff
#print axioms PhaseIslands.gap_fixed_on_walk
#print axioms PhaseIslands.connected_recovers_all
#print axioms PhaseIslands.exact_pair_identifiability
#print axioms PhaseIslands.anchored_target
#print axioms PhaseIslands.all_late_queries_need_all_bits
#print axioms PhaseIslands.two_anchor_reads_give_pair
