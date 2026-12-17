import ParFamily
import TruthDesign

/-! Reindex the star model onto the original rectangular Fin mesh, for all
    binary panels and all whole-row replies, including arbitrary off-star bits. -/
namespace StarBridge

open ParFamily M8Lifetime

def ageId (a : Age m n) : Fin (m*n) :=
  ⟨index a, by
    have h := Nat.add_lt_add_left a.2.isLt (a.1.val*n)
    have h2 := Nat.mul_le_mul_right n a.1.isLt
    simp only [Nat.succ_mul] at h2
    exact Nat.lt_of_lt_of_le h h2⟩

def ageAt (z : Fin (m*n)) : Age m n :=
  let pos : 0 < n := by
    cases n with
    | zero => have h := z.isLt; simp at h
    | succ n => omega
  (⟨z.val/n,(Nat.div_lt_iff_lt_mul pos).mpr z.isLt⟩,⟨z.val%n,Nat.mod_lt _ pos⟩)

theorem at_id (a : Age m n) : ageAt (ageId a) = a := by
  rcases a with ⟨i,j⟩
  have pos := Nat.zero_lt_of_lt j.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (i.val*n+j.val)/n = i.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  · change (i.val*n+j.val)%n = j.val
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt]

theorem id_at (z : Fin (m*n)) : ageId (ageAt z) = z := by
  apply Fin.ext
  change z.val / n * n + z.val % n = z.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

def slotId : Option (Fin n) → Fin (n+1)
  | none => 0
  | some j => j.succ

def slotAt (j : Fin (n+1)) : Option (Fin n) := Fin.cases none some j

def rowId (r : Row m n) : Fin (m*(n+1)) := ageId (r.1,slotId r.2)
def rowAt (z : Fin (m*(n+1))) : Row m n := ((ageAt z).1,slotAt (ageAt z).2)

theorem row_at_id (r : Row m n) : rowAt (rowId r) = r := by
  rcases r with ⟨g,b⟩
  cases b <;> simp [rowId,rowAt,at_id,slotId,slotAt]

theorem row_id_at (z : Fin (m*(n+1))) : rowId (rowAt z) = z := by
  have sid (i : Fin (n+1)) : slotId (slotAt i) = i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simpa [rowId,rowAt,sid] using id_at z

def encode (x : Panel m n) : Trace (m*(n+1)) (m*n) := fun r j => x (rowAt r) (ageAt j)
def decode (y : Trace (m*(n+1)) (m*n)) : Panel m n := fun r j => y (rowId r) (ageId j)

theorem decode_encode (x : Panel m n) : decode (encode x) = x := by
  funext r j; simp [decode,encode,at_id,row_at_id]

theorem encode_decode (y : Trace (m*(n+1)) (m*n)) : encode (decode y) = y := by
  funext r j; simp [decode,encode,id_at,row_id_at]

/-- Every possible full-row answer is carried both ways by the same age order. -/
theorem row_reply_iff (x y : Panel m n) (r : Fin (m*(n+1))) :
    (∀ j, encode x r j = encode y r j) ↔ x (rowAt r) = y (rowAt r) := by
  constructor
  · intro h; funext a
    simpa [encode,at_id] using h (ageId a)
  · intro h j; exact congrFun h (ageAt j)

def report (o : Option (Age m n)) : Nat := (o.map index).getD (m*n)

theorem empty_encoded (x : Panel m n) (a : Age m n) :
    EmptyCol x a ↔ total (encode x) (ageId a) = 0 := by
  unfold total countRows
  rw [List.countP_eq_zero]
  constructor
  · intro h r _
    simp [encode,at_id,h (rowAt r)]
  · intro h r
    have mem : rowId r ∈ List.finRange (m*(n+1)) := by simp [List.finRange,List.mem_ofFn]
    have hz := h _ mem
    simpa [encode,at_id,row_at_id] using hz

theorem lifetime_encoded (x : Panel m n) (o : Option (Age m n)) :
    Lifetime x o ↔ lifetime (encode x) 1 = report o := by
  have is := lifetime_spec (encode x) 1
  have normal : Lifetime x o ↔ LifetimeIs (encode x) 1 (report o) := by
    cases o with
    | none =>
      change (∀ a, ¬EmptyCol x a) ↔ LifetimeIs (encode x) 1 (m*n)
      constructor
      · intro pass
        refine ⟨Nat.le_refl _,?_,?_⟩
        · intro j _
          have h := pass (ageAt j)
          rw [empty_encoded,id_at] at h
          omega
        · intro j h; have := j.isLt; omega
      · intro h a hz
        have hpre := h.2.1 (ageId a) (ageId a).isLt
        rw [empty_encoded] at hz
        omega
    | some a =>
      change (EmptyCol x a ∧ _) ↔ LifetimeIs (encode x) 1 (index a)
      constructor
      · rintro ⟨hz,pre⟩
        refine ⟨Nat.le_of_lt (ageId a).isLt,?_,?_⟩
        · intro j hj
          have hval : index (ageAt j) = j.val := congrArg Fin.val (id_at j)
          have h := pre (ageAt j) (by omega)
          rw [empty_encoded,id_at] at h
          omega
        · intro j hj
          have he : j = ageId a := Fin.ext hj
          subst j
          rw [empty_encoded] at hz
          omega
      · intro h
        refine ⟨(empty_encoded _ _).mpr (by have := h.2.2 (ageId a) rfl; omega),?_⟩
        intro j hj hjz
        have hp := h.2.1 (ageId j) hj
        rw [empty_encoded] at hjz
        omega
  exact normal.trans ⟨fun h => lifetime_unique is h, fun h => h ▸ is⟩

private def Names (xs : List α) : Prop :=
  ∃ u v : Option α, ∀ r ∈ xs, some r = u ∨ some r = v

private theorem names_iff (xs : List α) (hn : xs.Nodup) : Names xs ↔ xs.length ≤ 2 := by
  cases xs with
  | nil =>
    exact ⟨fun _ => by simp,fun _ => ⟨none,none,by simp⟩⟩
  | cons a xs =>
    cases xs with
    | nil =>
      exact ⟨fun _ => by simp,fun _ => ⟨some a,none,by simp⟩⟩
    | cons b xs =>
      cases xs with
      | nil =>
        exact ⟨fun _ => by simp,fun _ => ⟨some a,some b,by simp⟩⟩
      | cons c xs =>
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
        have hac : a ≠ c := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
        have hbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
        constructor
        · rintro ⟨u,v,named⟩
          exfalso
          rcases named a (by simp) with h1|h1 <;>
            rcases named b (by simp) with h2|h2 <;> rcases named c (by simp) with h3|h3 <;>
            first | exact hab (Option.some.inj (h1.trans h2.symm))
                  | exact hbc (Option.some.inj (h2.trans h3.symm))
                  | exact hac (Option.some.inj (h1.trans h3.symm))
        · intro h; simp at h

private theorem range_nodup (s : Nat) : (List.finRange s).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij he
  have h := congrArg Fin.val he
  have eq : i = j := by simpa using h
  omega

theorem ball_encoded (x : Panel m n) :
    Ball x ↔ M8Audit.rowDist (encode x) (encode proxy) ≤ 2 := by
  let bad := (List.finRange (m*(n+1))).filter (M8Design.mismatch (encode x) (encode proxy))
  have mem (r : Fin (m*(n+1))) : r ∈ bad ↔ x (rowAt r) ≠ proxy (rowAt r) := by
    simp [bad,M8Design.mismatch,List.finRange,List.mem_ofFn,row_reply_iff]
  have nodup : bad.Nodup := (range_nodup _).filter _
  rw [M8Design.distance_count, countRows,List.countP_eq_length_filter]
  change Ball x ↔ bad.length ≤ 2
  rw [← names_iff bad nodup]
  constructor
  · rintro ⟨u,v,outside⟩
    refine ⟨u.map rowId,v.map rowId,?_⟩
    intro r hr
    have neq := (mem r).mp hr
    by_cases hu : some (rowAt r) = u
    · left; rw [← hu]; simp [row_id_at]
    by_cases hv : some (rowAt r) = v
    · right; rw [← hv]; simp [row_id_at]
    exact False.elim (neq (outside _ hu hv))
  · rintro ⟨u,v,cover⟩
    refine ⟨u.map rowAt,v.map rowAt,?_⟩
    intro r hu hv
    apply Classical.byContradiction
    intro hr
    have hit : rowId r ∈ bad := (mem _).mpr (by simpa [row_at_id] using hr)
    rcases cover _ hit with eq|eq
    · apply hu; rw [← eq]; simp [row_at_id]
    · apply hv; rw [← eq]; simp [row_at_id]

/-- Number of distinct rows in a sufficient preselected mask, counted on the
    repository's rectangular row axis. -/
theorem static_count (hn : 0 < n) (mask : Row m n → Bool) (h : Static mask) :
    countRows (fun r : Fin (m*(n+1)) => mask (rowAt r)) = m*(n+1) := by
  have hall := (static_exact hn mask).mp h
  simp [countRows,hall]

theorem answer_exists (x : Panel m n) : ∃ o, Lifetime x o := by
  let h := lifetime (encode x) 1
  by_cases before : h < m*n
  · let t : Fin (m*n) := ⟨h,before⟩
    refine ⟨some (ageAt t),(lifetime_encoded _ _).mpr ?_⟩
    exact (congrArg Fin.val (id_at t)).symm
  · have bound : h ≤ m*n := (lifetime_spec (encode x) 1).1
    refine ⟨none,(lifetime_encoded _ _).mpr ?_⟩
    change h = m*n
    omega

theorem static_original (mask : Row m n → Bool) :
    Static mask ↔ M8Design.Identifies
      (fun y => M8Audit.rowDist y (encode (@proxy m n)) ≤ 2) 1 (fun i => mask (rowAt i)) := by
  constructor
  · intro good y z hy hz agree
    have vy : Ball (decode y) := (ball_encoded _).mpr (by simpa [encode_decode] using hy)
    have vz : Ball (decode z) := (ball_encoded _).mpr (by simpa [encode_decode] using hz)
    have same : ∀ r, mask r = true → decode y r = decode z r := by
      intro r hr
      have eq := agree (rowId r) (by simpa [row_at_id] using hr)
      funext a
      exact eq (ageId a)
    obtain ⟨o,oy⟩ := answer_exists (decode y)
    have oz := (good _ _ vy vz same o).mp oy
    rw [lifetime_encoded,encode_decode] at oy oz
    exact oy.trans oz.symm
  · intro good x z hx hz same o
    have agree : M8Audit.agrees (fun i => mask (rowAt i)) (encode x) (encode z) := by
      intro i hi
      exact (row_reply_iff x z i).mpr (same _ hi)
    have eq := good _ _ ((ball_encoded _).mp hx) ((ball_encoded _).mp hz) agree
    rw [lifetime_encoded,lifetime_encoded,eq]

theorem static_original_all (hn : 0 < n) (mask : Row m n → Bool) :
    M8Design.Identifies
      (fun y => M8Audit.rowDist y (encode (@proxy m n)) ≤ 2) 1 (fun i => mask (rowAt i))
        ↔ ∀ r, mask r = true := (static_original mask).symm.trans (static_exact hn mask)

#print axioms answer_exists
#print axioms static_original
#print axioms static_original_all
#print axioms at_id
#print axioms id_at
#print axioms row_at_id
#print axioms row_id_at
#print axioms decode_encode
#print axioms encode_decode
#print axioms row_reply_iff
#print axioms empty_encoded
#print axioms lifetime_encoded
#print axioms names_iff
#print axioms range_nodup
#print axioms ball_encoded
#print axioms static_count

end StarBridge
