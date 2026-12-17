import Std
namespace XorBasis

def sums {n : Nat} : List (BitVec n) → List (BitVec n)
  | [] => [0]
  | g :: gs => sums gs ++ (sums gs).map (fun x => g ^^^ x)

def Indep {n : Nat} : List (BitVec n) → Prop
  | [] => True
  | g :: gs => g ∉ sums gs ∧ Indep gs

theorem zero_mem {n} (gs : List (BitVec n)) : (0 : BitVec n) ∈ sums gs := by
  induction gs with
  | nil => simp [sums]
  | cons g gs ih => exact List.mem_append_left _ ih

theorem length_sums {n} (gs : List (BitVec n)) : (sums gs).length = 2 ^ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [sums, ih, Nat.pow_succ, Nat.mul_two]

private theorem xor_medial {n} (a b c d : BitVec n) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [BitVec.xor_assoc a b (c ^^^ d), ← BitVec.xor_assoc b c d,
      BitVec.xor_comm b c, BitVec.xor_assoc c b d, ← BitVec.xor_assoc a c (b ^^^ d)]

private theorem xor_swap {n} (a b c : BitVec n) :
    a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

private theorem split_mem {n} {g : BitVec n} {gs x} :
    x ∈ sums (g :: gs) ↔ x ∈ sums gs ∨ ∃ y ∈ sums gs, g ^^^ y = x := by
  simp [sums]

theorem closed {n} (gs : List (BitVec n)) {x y} (hx : x ∈ sums gs) (hy : y ∈ sums gs) :
    x ^^^ y ∈ sums gs := by
  induction gs generalizing x y with
  | nil => simp [sums] at hx hy ⊢; simp [hx,hy]
  | cons g gs ih =>
    rcases split_mem.mp hx with hx | ⟨a, ha, rfl⟩ <;>
    rcases split_mem.mp hy with hy | ⟨b, hb, rfl⟩
    · exact split_mem.mpr (.inl (ih hx hy))
    · exact split_mem.mpr (.inr ⟨x ^^^ b, ih hx hb, xor_swap g x b⟩)
    · exact split_mem.mpr (.inr ⟨a ^^^ y, ih ha hy, (BitVec.xor_assoc g a y).symm⟩)
    · apply split_mem.mpr
      left
      rw [xor_medial, BitVec.xor_self, BitVec.zero_xor]
      exact ih ha hb

private theorem map_nodup {α : Type} (f : α → α)
    (inj : ∀ x y, f x = f y → x = y) (xs : List α) (nd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp h
      exact a.1 (inj z x eq ▸ hz)
    · exact ih a.2

theorem sums_nodup {n} (gs : List (BitVec n)) (h : Indep gs) : (sums gs).Nodup := by
  induction gs with
  | nil => simp [sums]
  | cons g gs ih =>
    rcases h with ⟨hg,hgs⟩
    have nd := ih hgs
    rw [sums]
    apply List.pairwise_append.mpr
    refine ⟨nd,map_nodup _ (fun a b e => (BitVec.xor_right_inj g).mp e) _ nd,?_⟩
    intro a ha b hb eq
    obtain ⟨z,hz,ee⟩ := List.mem_map.mp hb
    have hmem := closed gs ha hz
    rw [eq, ← ee, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at hmem
    exact hg hmem

def repr {n : Nat} : List (BitVec n) → List Bool → BitVec n
  | g :: gs, true :: cs => g ^^^ repr gs cs
  | _ :: gs, false :: cs => repr gs cs
  | _, _ => 0

theorem repr_mem {n} (gs : List (BitVec n)) (c : List Bool) (len : c.length = gs.length) :
    repr gs c ∈ sums gs := by
  induction gs generalizing c with
  | nil => cases c with
      | nil => simp [repr, sums]
      | cons b bs => simp at len
  | cons g gs ih => cases c with
      | nil => simp at len
      | cons b bs =>
        have le : bs.length = gs.length := by simpa using len
        cases b with
        | false => exact split_mem.mpr (.inl (ih bs le))
        | true => exact split_mem.mpr (.inr ⟨repr gs bs, ih bs le, rfl⟩)

theorem repr_complete {n} (gs : List (BitVec n)) {x} (hx : x ∈ sums gs) :
    ∃ c, c.length = gs.length ∧ repr gs c = x := by
  induction gs generalizing x with
  | nil =>
    have h : x = 0 := by simpa [sums] using hx
    exact ⟨[],rfl,h.symm⟩
  | cons g gs ih =>
    rcases split_mem.mp hx with hx | ⟨y,hy,rfl⟩
    · obtain ⟨cs,lc,eq⟩ := ih hx
      exact ⟨false :: cs, by simp [lc], eq⟩
    · obtain ⟨cs,lc,eq⟩ := ih hy
      exact ⟨true :: cs, by simp [lc], by simp [repr,eq]⟩

theorem repr_unique {n} (gs : List (BitVec n)) (h : Indep gs)
    (a b : List Bool) (la : a.length = gs.length) (lb : b.length = gs.length)
    (eq : repr gs a = repr gs b) : a = b := by
  induction gs generalizing a b with
  | nil => cases a <;> cases b <;> simp_all
  | cons g gs ih =>
    rcases h with ⟨hg,hi⟩
    cases a with
    | nil => simp at la
    | cons ca as =>
      cases b with
      | nil => simp at lb
      | cons cb bs =>
        have al : as.length = gs.length := by simpa using la
        have bl : bs.length = gs.length := by simpa using lb
        cases ca <;> cases cb
        · exact congrArg (false :: ·) (ih hi as bs al bl eq)
        · exfalso
          have e : repr gs as = g ^^^ repr gs bs := eq
          have m := closed gs (repr_mem gs as al) (repr_mem gs bs bl)
          rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at m
          exact hg m
        · exfalso
          have e : repr gs bs = g ^^^ repr gs as := eq.symm
          have m := closed gs (repr_mem gs bs bl) (repr_mem gs as al)
          rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at m
          exact hg m
        · exact congrArg (true :: ·) (ih hi as bs al bl ((BitVec.xor_right_inj g).mp eq))

theorem repr_append {n} (as bs : List (BitVec n)) (a b : List Bool)
    (la : a.length = as.length) :
    repr (as ++ bs) (a ++ b) = repr as a ^^^ repr bs b := by
  induction as generalizing a with
  | nil =>
    cases a with
    | nil => simp [repr, BitVec.zero_xor]
    | cons a as => simp at la
  | cons g gs ih =>
    cases a with
    | nil => simp at la
    | cons a cs =>
      have l : cs.length = gs.length := by simpa using la
      cases a with
      | false => simpa only [List.cons_append, repr] using ih cs l
      | true =>
        simp only [List.cons_append, repr, ih cs l]
        exact (BitVec.xor_assoc _ _ _).symm

theorem join_mem {n} (low ext : List (BitVec n)) {x} :
    x ∈ sums (low ++ ext) ↔ ∃ a ∈ sums low, ∃ b ∈ sums ext, a ^^^ b = x := by
  constructor
  · intro hx
    obtain ⟨c,lc,eq⟩ := repr_complete (low ++ ext) hx
    have la : (c.take low.length).length = low.length := by
      rw [List.length_take, lc, List.length_append]
      omega
    have lb : (c.drop low.length).length = ext.length := by
      rw [List.length_drop, lc, List.length_append]
      omega
    refine ⟨_,repr_mem low _ la,_,repr_mem ext _ lb,?_⟩
    rw [← repr_append low ext _ _ la, List.take_append_drop, eq]
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨ca,la,ea⟩ := repr_complete low ha
    obtain ⟨cb,lb,eb⟩ := repr_complete ext hb
    have h := repr_mem (low ++ ext) (ca ++ cb) (by simp [la,lb])
    rwa [repr_append low ext ca cb la,ea,eb] at h

theorem join_unique {n} (low ext : List (BitVec n)) (ind : Indep (low ++ ext))
    {a a' b b'} (ha : a ∈ sums low) (ha' : a' ∈ sums low)
    (hb : b ∈ sums ext) (hb' : b' ∈ sums ext)
    (eq : a ^^^ b = a' ^^^ b') : a = a' ∧ b = b' := by
  obtain ⟨ca,la,ea⟩ := repr_complete low ha
  obtain ⟨ca',la',ea'⟩ := repr_complete low ha'
  obtain ⟨cb,lb,eb⟩ := repr_complete ext hb
  obtain ⟨cb',lb',eb'⟩ := repr_complete ext hb'
  have h := repr_unique (low ++ ext) ind (ca++cb) (ca'++cb')
       (by simp [la,lb]) (by simp [la',lb'])
       (by rw [repr_append low ext ca cb la,repr_append low ext ca' cb' la',ea,eb,ea',eb',eq])
  obtain ⟨h1,h2⟩ := List.append_inj h (by rw [la,la'])
  exact ⟨by rw [← ea,← ea',h1],by rw [← eb,← eb',h2]⟩

theorem indep_suffix {n} (low ext : List (BitVec n)) (ind : Indep (low ++ ext)) : Indep ext := by
  induction low with
  | nil => exact ind
  | cons g low ih => exact ih ind.2

/-- The quotient actually has a listed transversal of size 2^r, where
r is the number of given extension generators, not a supplied quota.
The final conjunct says distinct listed representatives cannot be
equivalent modulo the lower span. -/
theorem quotient_transversal {n} (low ext : List (BitVec n)) (ind : Indep (low ++ ext)) :
    (sums ext).length = 2 ^ ext.length ∧ (sums ext).Nodup ∧
    (∀ x ∈ sums (low ++ ext), ∃ b ∈ sums ext, x ^^^ b ∈ sums low) ∧
    (∀ b ∈ sums ext, ∀ b' ∈ sums ext, b ^^^ b' ∈ sums low → b = b') := by
  refine ⟨length_sums ext, sums_nodup ext (indep_suffix low ext ind), ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := (join_mem low ext).mp hx
    refine ⟨b,hb,?_⟩
    simpa [BitVec.xor_assoc] using ha
  · intro b hb b' hb' eq
    have he : (b ^^^ b') ^^^ b' = (0 : BitVec n) ^^^ b := by simp [BitVec.xor_assoc]
    exact (join_unique low ext ind eq (zero_mem low) hb' hb he).2.symm

private def eligible {n} (low : List (BitVec n)) (x b : BitVec n) : Bool :=
  decide (x ^^^ b ∈ sums low)

/-- Computable local code: index of the first valid representative. It
needs no choice of logical quotient or externally provided alphabet size. -/
def quotient_code {n} (low ext : List (BitVec n)) (ind : Indep (low ++ ext))
    (x : {v // v ∈ sums (low ++ ext)}) : Fin (2 ^ ext.length) := by
  refine ⟨(sums ext).findIdx (eligible low x.val), ?_⟩
  have ⟨b,hb,h⟩ := (quotient_transversal low ext ind).2.2.1 x.val x.property
  rw [← length_sums ext]
  apply List.findIdx_lt_length_of_exists
  exact ⟨b,hb,by simp [eligible,h]⟩

theorem phase_code_sep {n} (low ext : List (BitVec n)) (ind : Indep (low ++ ext))
    (x y : {v // v ∈ sums (low ++ ext)})
    (eq : quotient_code low ext ind x = quotient_code low ext ind y) :
    x.val ^^^ y.val ∈ sums low := by
  have h := congrArg Fin.val eq
  change (sums ext).findIdx (eligible low x.val) = (sums ext).findIdx (eligible low y.val) at h
  have hx : (sums ext).findIdx (eligible low x.val) < (sums ext).length := by
    rw [length_sums]; exact (quotient_code low ext ind x).isLt
  have hy : (sums ext).findIdx (eligible low y.val) < (sums ext).length := h ▸ hx
  have sx := @List.findIdx_getElem _ (eligible low x.val) (sums ext) hx
  have sy := @List.findIdx_getElem _ (eligible low y.val) (sums ext) hy
  simp only [eligible, decide_eq_true_eq] at sx sy
  have he : (sums ext)[(sums ext).findIdx (eligible low y.val)] =
            (sums ext)[(sums ext).findIdx (eligible low x.val)] :=
    congrArg (sums ext).get (Fin.ext h.symm)
  rw [he] at sy
  have p := closed low sx sy
  rw [xor_medial, BitVec.xor_self, BitVec.xor_zero] at p
  exact p

theorem indep_of_nodup {n} (gs : List (BitVec n)) (nd : (sums gs).Nodup) : Indep gs := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    rw [sums] at nd
    obtain ⟨left, _, between⟩ := List.pairwise_append.mp nd
    constructor
    · intro hg
      have hr : g ∈ (sums gs).map (fun y => g ^^^ y) :=
        List.mem_map.mpr ⟨0,zero_mem gs,by simp⟩
      exact between g hg g hr rfl
    · exact ih left

theorem duplicate_iff_dependent {n} (gs : List (BitVec n)) :
    (sums gs).Nodup ↔ Indep gs :=
  ⟨indep_of_nodup gs, sums_nodup gs⟩

/-- Any XOR-closed safety predicate on the chosen kernel generators holds
on the entire generated kernel, without enumerating its members. -/
theorem span_safe {n} (P : BitVec n → Prop) (zero : P 0)
    (plus : ∀ a b, P a → P b → P (a ^^^ b))
    (gs : List (BitVec n)) (gens : ∀ g ∈ gs, P g) :
    ∀ x ∈ sums gs, P x := by
  induction gs with
  | nil =>
    intro x hx
    have e : x = 0 := by simpa [sums] using hx
    simpa [e] using zero
  | cons g gs ih =>
    intro x hx
    have tail : ∀ z ∈ gs, P z := fun z hz => gens z (by simp [hz])
    rcases split_mem.mp hx with h | ⟨y,hy,rfl⟩
    · exact ih tail x h
    · exact plus g y (gens g (by simp)) (ih tail y hy)

/-- Pairwise distinct nonzero generators are insufficient: the third
is the XOR of the first two. The explicit list therefore collides. -/
theorem reject_distinct_but_dependent :
    ¬ (sums ([3, 5, 6] : List (BitVec 3))).Nodup := by
  decide

theorem positive_transversal_example :
    (sums ([2,4] : List (BitVec 3))).length = 4 ∧
    (sums ([2,4] : List (BitVec 3))).Nodup ∧
    (∀ x ∈ sums ([1,2,4] : List (BitVec 3)),
      ∃ b ∈ sums ([2,4] : List (BitVec 3)), x ^^^ b ∈ sums ([1] : List (BitVec 3))) := by
  have h : Indep ([1,2,4] : List (BitVec 3)) := by
    apply indep_of_nodup
    decide
  have q := quotient_transversal ([1] : List (BitVec 3)) [2,4] h
  exact ⟨q.1,q.2.1,q.2.2.1⟩

#print axioms XorBasis.repr_unique
#print axioms XorBasis.join_unique
#print axioms XorBasis.quotient_transversal
#print axioms XorBasis.phase_code_sep
#print axioms XorBasis.duplicate_iff_dependent
#print axioms XorBasis.span_safe
#print axioms XorBasis.reject_distinct_but_dependent
#print axioms XorBasis.positive_transversal_example
end XorBasis
