import SafeTree
import XorBasis
import Std.Tactic.BVDecide
namespace MatrixChain

abbrev V := BitVec 5
def pilot (e : Bool) : BitVec 1 := BitVec.ofBool e
def x1 (x : V) := x.extractLsb' 0 1
def x2 (x : V) := x.extractLsb' 1 1
def x3 (x : V) := x.extractLsb' 2 1
def x4 (x : V) := x.extractLsb' 3 1
def x5 (x : V) := x.extractLsb' 4 1

def obs1 (x : V) (e : Bool) : BitVec 3 :=
  ((x5 x ^^^ pilot e) ++ (x4 x ^^^ pilot e)) ++ pilot e
def obs2 (x : V) (e : Bool) : BitVec 3 :=
  ((x5 x ^^^ pilot e) ++ pilot e) ++ (x5 x ^^^ pilot e)

def target1 (x : V) : BitVec 2 := (x1 x ^^^ x2 x) ++ x4 x
def target2 (x : V) : BitVec 2 := x1 x ++ x5 x

def U1 : List V := [1,2,4]
def U2 : List V := [1,2,4,8]
def C1 : List V := [4]
def C2 : List V := [2,4,8]

/-- All possible observational collisions, checked with both noise inputs. -/
theorem obs1_fibre (x y : V) (e f : Bool) :
    obs1 x e = obs1 y f ↔ e = f ∧ x ^^^ y ∈ XorBasis.sums U1 := by
  simp [obs1,pilot,x4,x5,U1,XorBasis.sums]
  bv_decide

theorem obs2_fibre (x y : V) (e f : Bool) :
    obs2 x e = obs2 y f ↔ e = f ∧ x ^^^ y ∈ XorBasis.sums U2 := by
  simp [obs2,pilot,x5,U2,XorBasis.sums]
  bv_decide

structure Safe {B : Nat} (L : V → Fin B) : Prop where
  first : ∀ x y e f, L x = L y → obs1 x e = obs1 y f → target1 x = target1 y
  second : ∀ x y e f, L x = L y → obs2 x e = obs2 y f → target2 x = target2 y

theorem small_fibre {B} {L : V → Fin B} (s : Safe L) (x y : V)
    (hc : L x = L y) (h5 : x5 x = x5 y) (h4 : x4 x = x4 y) :
    x ^^^ y ∈ XorBasis.sums C1 := by
  have p := s.first x y false false hc (by simp [obs1,h5,h4])
  have q := s.second x y false false hc (by simp [obs2,h5])
  simp [target1,target2,x1,x2,x3,x4,x5] at p q
  simp [C1,XorBasis.sums]
  simp [x4,x5] at h4 h5
  bv_decide

theorem large_fibre {B} {L : V → Fin B} (s : Safe L) (x y : V)
    (hc : L x = L y) (h5 : x5 x = x5 y) :
    x ^^^ y ∈ XorBasis.sums C2 := by
  have q := s.second x y false false hc (by simp [obs2,h5])
  simp [target2,x1,x5] at q
  simp [C2,XorBasis.sums]
  unfold x5 at h5
  bv_decide

def archive (x : V) : Fin 4 := (x.extractLsb' 0 2).toFin

/-- Real reconstruction algorithms: last and pilot output rows cancel. -/
def restore1 (s : Fin 4) (z : BitVec 3) : BitVec 2 :=
  ((BitVec.ofFin (w:=2) s).extractLsb' 0 1 ^^^ (BitVec.ofFin (w:=2) s).extractLsb' 1 1) ++
    (z.extractLsb' 1 1 ^^^ z.extractLsb' 0 1)
def restore2 (s : Fin 4) (z : BitVec 3) : BitVec 2 :=
  (BitVec.ofFin (w:=2) s).extractLsb' 0 1 ++ (z.extractLsb' 2 1 ^^^ z.extractLsb' 1 1)

private theorem packed_archive (x : V) :
    BitVec.ofFin (w:=2) (archive x) = x.extractLsb' 0 2 := rfl

theorem executable_restore1 (x : V) (e : Bool) :
    restore1 (archive x) (obs1 x e) = target1 x := by
  unfold restore1
  rw [packed_archive]
  unfold obs1 target1 pilot x1 x2 x4 x5
  bv_decide
theorem executable_restore2 (x : V) (e : Bool) :
    restore2 (archive x) (obs2 x e) = target2 x := by
  unfold restore2
  rw [packed_archive]
  unfold obs2 target2 pilot x1 x5
  bv_decide

theorem archive_safe : Safe archive := by
  constructor
  · intro x y e f h o
    rw [← executable_restore1 x e, ← executable_restore1 y f, h, o]
  · intro x y e f h o
    rw [← executable_restore2 x e, ← executable_restore2 y f, h, o]


noncomputable def ref {κ : Type} (key : V → κ) (k : κ) : V := by
  classical
  exact if h : ∃ z, key z = k then Classical.choose h else 0

theorem ref_key {κ : Type} (key : V → κ) (x : V) :
    key (ref key (key x)) = key x := by
  classical
  unfold ref
  rw [dif_pos (show ∃ z, key z = key x from ⟨x,rfl⟩)]
  exact Classical.choose_spec (show ∃ z, key z = key x from ⟨x,rfl⟩)

private theorem ind2 : XorBasis.Indep (([2,4] : List V) ++ [8]) :=
  XorBasis.indep_of_nodup _ (by decide)
private theorem ind1 : XorBasis.Indep (([] : List V) ++ [4]) :=
  XorBasis.indep_of_nodup _ (by decide)

def q2 (v : V) : Fin 2 :=
  if h : v ∈ XorBasis.sums (([2,4] : List V) ++ [8]) then
    XorBasis.quotient_code [2,4] [8] ind2 ⟨v,h⟩ else 0
def q1 (v : V) : Fin 2 :=
  if h : v ∈ XorBasis.sums (([] : List V) ++ [4]) then
    XorBasis.quotient_code [] [4] ind1 ⟨v,h⟩ else 0

theorem q2_sep {x y : V} (hx : x ∈ XorBasis.sums C2) (hy : y ∈ XorBasis.sums C2)
    (h : q2 x = q2 y) : x ^^^ y ∈ XorBasis.sums ([2,4] : List V) := by
  unfold q2 at h
  change x ∈ XorBasis.sums (([2,4] : List V) ++ [8]) at hx
  change y ∈ XorBasis.sums (([2,4] : List V) ++ [8]) at hy
  rw [dif_pos hx,dif_pos hy] at h
  exact XorBasis.phase_code_sep [2,4] [8] ind2 ⟨x,hx⟩ ⟨y,hy⟩ h

theorem q1_sep {x y : V} (hx : x ∈ XorBasis.sums C1) (hy : y ∈ XorBasis.sums C1)
    (h : q1 x = q1 y) : x ^^^ y ∈ XorBasis.sums ([] : List V) := by
  unfold q1 at h
  change x ∈ XorBasis.sums (([] : List V) ++ [4]) at hx
  change y ∈ XorBasis.sums (([] : List V) ++ [4]) at hy
  rw [dif_pos hx,dif_pos hy] at h
  exact XorBasis.phase_code_sep [] [4] ind1 ⟨x,hx⟩ ⟨y,hy⟩ h

private theorem bit4_vanish {x y : V} (h : x ^^^ y ∈ XorBasis.sums ([2,4] : List V)) :
    x4 x = x4 y := by
  simp [XorBasis.sums] at h
  unfold x4
  bv_decide
private theorem singleton_vanish {x y : V} (h : x ^^^ y ∈ XorBasis.sums ([] : List V)) :
    x = y := by simpa [XorBasis.sums,BitVec.xor_eq_zero_iff] using h

noncomputable def concreteCert {B} {L : V → Fin B} (S : Safe L) :
    SafeTree.Cert V [2,2,2] (fun x y => (L x).val = (L y).val) := by
  let key2 : V → Fin B × BitVec 1 := fun x => (L x,x5 x)
  let key1 : V → Fin B × BitVec 1 × BitVec 1 := fun x => (L x,x5 x,x4 x)
  let r2 : V → V := fun x => ref key2 (key2 x)
  let r1 : V → V := fun x => ref key1 (key1 x)
  have a2 (x : V) : x ^^^ r2 x ∈ XorBasis.sums C2 := by
    have h := ref_key key2 x
    exact large_fibre S x (r2 x) (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm
  have a1 (x : V) : x ^^^ r1 x ∈ XorBasis.sums C1 := by
    have h := ref_key key1 x
    exact small_fibre S x (r1 x) (congrArg Prod.fst h).symm
      (congrArg (fun r => r.2.1) h).symm (congrArg (fun r => r.2.2) h).symm
  refine .branch (fun x => (x5 x).toNat) (fun x => (x5 x).toFin)
    (fun _ _ _ h => congrArg Fin.val h) ?_
  refine .branch (fun x => (x4 x).toNat) (fun x => q2 (x ^^^ r2 x)) ?_ ?_
  · intro x y p h
    have e : key2 x = key2 y :=
      Prod.ext (Fin.ext p.1) (BitVec.eq_of_toNat_eq p.2)
    have eqr : r2 x = r2 y := congrArg (ref key2) e
    have t := q2_sep (a2 x) (a2 y) h
    rw [← eqr, SafeTree.xor_ref_cancel] at t
    exact congrArg BitVec.toNat (bit4_vanish t)
  refine .branch (fun x => x.toNat) (fun x => q1 (x ^^^ r1 x)) ?_
    (.leaf (fun _ _ p => BitVec.eq_of_toNat_eq p.2))
  · intro x y p h
    have e : key1 x = key1 y :=
      Prod.ext (Fin.ext p.1.1)
        (Prod.ext (BitVec.eq_of_toNat_eq p.1.2) (BitVec.eq_of_toNat_eq p.2))
    have eqr : r1 x = r1 y := congrArg (ref key1) e
    have t := q1_sep (a1 x) (a1 y) h
    rw [← eqr, SafeTree.xor_ref_cancel] at t
    exact congrArg BitVec.toNat (singleton_vanish t)

def allHistories : List V := (List.range 32).map (BitVec.ofNat 5)

theorem four_labels_needed {B} {L : V → Fin B} (S : Safe L) : 4 ≤ B := by
  have h := SafeTree.seal_capacity allHistories (by decide) L (concreteCert S)
  change 32 ≤ B * 8 at h
  omega

theorem decoder_implies_safe {B} (L : V → Fin B) (d1 d2 : Fin B → BitVec 3 → BitVec 2)
    (a : ∀ x e, d1 (L x) (obs1 x e) = target1 x)
    (b : ∀ x e, d2 (L x) (obs2 x e) = target2 x) : Safe L := by
  constructor <;> intro x y e f h k
  · rw [← a x e, ← a y f, h, k]
  · rw [← b x e, ← b y f, h, k]

theorem arbitrary_decoder_needs_four {B} (L : V → Fin B) (d1 d2 : Fin B → BitVec 3 → BitVec 2)
    (a : ∀ x e, d1 (L x) (obs1 x e) = target1 x)
    (b : ∀ x e, d2 (L x) (obs2 x e) = target2 x) : 4 ≤ B :=
  four_labels_needed (decoder_implies_safe L d1 d2 a b)

/-- Nontrivial negative control: the tempting lower-rank seal is not safe. -/
def wrongArchive (x : V) : Fin 2 := (x1 x).toFin
theorem reject_wrong_kernel : ¬ Safe wrongArchive := by
  intro S
  have h := S.first 0 2 false false (by decide) (by decide)
  exact (by decide : target1 0 ≠ target1 2) h

/-- The claimed C spaces are exact, not only conservative containments. -/
theorem large_space_check (v : V) :
    v ∈ XorBasis.sums C2 ↔ v ∈ XorBasis.sums U2 ∧ target2 v = 0 := by
  simp [C2,U2,XorBasis.sums,target2,x1,x5]
  bv_decide

theorem small_space_check (v : V) :
    v ∈ XorBasis.sums C1 ↔ v ∈ XorBasis.sums U1 ∧ target1 v = 0 ∧ target2 v = 0 := by
  simp [C1,U1,XorBasis.sums,target1,target2,x1,x2,x4,x5]
  bv_decide

theorem actual_kernel (v : V) :
    v.extractLsb' 0 2 = 0 ↔ v ∈ XorBasis.sums ([4,8,16] : List V) := by
  simp [XorBasis.sums]
  bv_decide

theorem reject_wrong_blind_rank :
    ¬ (∀ x : V, obs2 x false = obs2 0 false ↔ x ∈ XorBasis.sums U1) := by
  intro H
  have z := (H 8).mp (by decide)
  exact (by decide : (8 : V) ∉ XorBasis.sums U1) z

#print axioms MatrixChain.obs1_fibre
#print axioms MatrixChain.obs2_fibre
#print axioms MatrixChain.large_space_check
#print axioms MatrixChain.small_space_check
#print axioms MatrixChain.actual_kernel
#print axioms MatrixChain.executable_restore1
#print axioms MatrixChain.executable_restore2
#print axioms MatrixChain.arbitrary_decoder_needs_four
#print axioms MatrixChain.reject_wrong_kernel
#print axioms MatrixChain.reject_wrong_blind_rank

end MatrixChain
