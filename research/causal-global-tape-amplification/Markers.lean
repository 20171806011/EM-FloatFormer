import Lanes

namespace TapeGap
noncomputable section

variable {m N M : ℕ}

def index (a : Fin m) (t : Fin (N*M)) := m+1+a.val*N+t.val/M

/-- In each block, a run of m ones followed by a zero and a single
    further one whose offset encodes the lane AND the block number. -/
def color (m N M : ℕ) : Colors m (N*M) := fun a t =>
  decide (t.val%M<m ∨ t.val%M=index (N:=N) (M:=M) a t)

theorem on (a : Fin m) (t : Fin (N*M)) : color m N M a t=true ↔
    t.val%M<m ∨ t.val%M=index (N:=N) (M:=M) a t := by simp [color]

theorem offset (i : Fin (N*M)) (d : ℕ) : (rot i d).val%M=(i.val%M+d)%M := by
  change ((i.val+d)%(N*M))%M=_
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _),Nat.mod_add_mod]

theorem block (p : 0<M) (i : Fin (N*M)) : i.val/M<N := (Nat.div_lt_iff_lt_mul p).mpr i.isLt

theorem internal (i : Fin (N*M)) {d : ℕ} (l : i.val%M+d<M) :
    (rot i d).val%M=i.val%M+d ∧ (rot i d).val/M=i.val/M := by
  have u := Nat.mul_le_mul_right M (block (by omega) i)
  change (i.val/M+1)*M ≤ N*M at u
  rw [Nat.succ_mul] at u
  have rem := Nat.mod_add_div' i.val M
  have bd : i.val+d<N*M := by omega
  refine ⟨by rw [offset,Nat.mod_eq_of_lt l],?_⟩
  change (i.val+d)%(N*M)/M=i.val/M
  rw [Nat.mod_eq_of_lt bd,show i.val+d=(i.val%M+d)+i.val/M*M by omega,
    Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]

theorem index_range (s : m+m*N+3≤M) (a : Fin m) (i : Fin (N*M)) :
    m < index (N:=N) (M:=M) a i ∧ index (N:=N) (M:=M) a i+2<M := by
  have b := block (by omega) i
  have e := Nat.mul_le_mul_right N a.isLt
  rw [Nat.succ_mul] at e
  have _zi := Nat.zero_le (i.val/M)
  unfold index;omega

theorem next_block (i : Fin (N*M)) (z : i.val%M=M-1)
    {d : ℕ} (l : d<M) : (rot i (1+d)).val%M=d := by
  rw [offset,z,show M-1+(1+d)=d+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt l]

theorem boundary (h : 2≤m) (s : m+m*N+3≤M) (a : Fin m) (i : Fin (N*M)) :
    (color m N M a i=false ∧ color m N M a (rot i 1)=true ∧
     color m N M a (rot i 2)=true) ↔ i.val%M=M-1 := by
  have idx := index_range s a i
  have rem := Nat.mod_lt i.val (by omega : 0<M)
  rw [Bool.eq_false_iff,ne_eq,on,on,on]
  constructor
  · rintro ⟨d,b,c⟩
    by_contra bad
    have hi : m≤i.val%M := by by_contra! x;exact d (Or.inl x)
    have e := internal i (d:=1) (by omega)
    unfold index at *
    rw [e.1,e.2] at b
    have g := internal i (d:=2) (by rcases b with w|w <;> omega)
    rw [g.1,g.2] at c
    rcases b with w|w <;> rcases c with v|v <;> omega
  · intro z
    exact ⟨by omega,Or.inl ((next_block i z (d:=0) (by omega)) ▸ (by omega : 0<m)),
      Or.inl (by rw [show (rot i 2).val%M=1 from next_block i z (d:=1) (by omega)];omega)⟩

theorem find_boundary (p : 0<M) (i : Fin (N*M)) :
    ∃ d, d<M ∧ (rot i d).val%M=M-1 := by
  have v := Nat.mod_lt i.val p
  refine ⟨M-1-i.val%M,by omega,?_⟩
  rw [offset,show i.val%M+(M-1-i.val%M)=M-1 by omega,Nat.mod_eq_of_lt (by omega : M-1<M)]

theorem decode (p : 0<M) (a b : Fin m) (i j : Fin (N*M)) (zi : i.val%M=0) (zj : j.val%M=0)
    (eq : index (N:=N) (M:=M) a i=index (N:=N) (M:=M) b j) : a=b ∧ i=j := by
  have u := block p i
  have v := block p j
  have _zi := Nat.zero_le (i.val/M)
  have _zj := Nat.zero_le (j.val/M)
  unfold index at eq
  have aa : a=b := by
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · have w := Nat.mul_le_mul_right N l
      rw [Nat.succ_mul] at w;omega
    · have w := Nat.mul_le_mul_right N l
      rw [Nat.succ_mul] at w;omega
  subst b
  have sub : i.val/M=j.val/M := by omega
  have x := Nat.mod_add_div' i.val M
  have y := Nat.mod_add_div' j.val M
  rw [sub] at x
  exact ⟨rfl,Fin.ext (by omega)⟩

theorem read_index (s : m+m*N+3≤M) (a b : Fin m) (i j : Fin (N*M)) (zi : i.val%M=0) (zj : j.val%M=0)
    (equal : color m N M a (rot i (index (N:=N) (M:=M) a i))=
             color m N M b (rot j (index (N:=N) (M:=M) a i))) : a=b ∧ i=j := by
  have q := index_range s a i
  have ti := internal i (d:=index (N:=N) (M:=M) a i) (by omega)
  have tj := internal j (d:=index (N:=N) (M:=M) a i) (by omega)
  apply decode (by omega) a b i j zi zj
  have first : color m N M a (rot i (index (N:=N) (M:=M) a i))=true := by
    apply (on _ _).mpr
    right
    rw [ti.1,zi,zero_add]
    unfold index at ti ⊢
    rw [ti.2]
  rw [equal,on,tj.1,zj,zero_add] at first
  have v := first.resolve_left (by omega)
  unfold index at v tj
  rw [tj.2] at v
  exact v

theorem scenery (h : 2≤m) (s : m+m*N+3≤M) : Windows (color m N M) (2*M) := by
  constructor
  · intro a i z
    exact (on a i).mpr (Or.inl (by rw [Nat.mod_eq_of_lt (by omega : i.val<M)];exact z))
  · intro a i b j ne
    by_contra! none
    obtain ⟨d,l,p⟩ := find_boundary (by omega) i
    have see (v : ℕ) (x : d+v≤2*M) :
        color m N M a (rot (rot i d) v)=color m N M b (rot (rot j d) v) := by
      rw [rotate,rotate,none _ x]
    have q : (rot j d).val%M=M-1 := by
      rw [←boundary h s b,←none d (by omega),←see 1 (by omega),←see 2 (by omega)]
      exact (boundary h s a _).mpr p
    have z (x : Fin (N*M)) (e : (rot x d).val%M=M-1) :
        (rot x (d+1)).val%M=0 := by
      rw [←rotate]; exact next_block _ e (d:=0) (by omega)
    have np := Nat.zero_lt_of_lt (block (by omega) i)
    have u : M≤N*M := Nat.le_mul_of_pos_left M np
    have e := read_index s a b _ _ (z i p) (z j q) (by
      rw [rotate,rotate]
      exact none _ (by have r := index_range s a (rot i (d+1));omega))
    exact ne.elim (fun c => c e.1) (fun c => c (shift_inj _ _ _ (by omega) e.2))
  · intro a i b
    obtain ⟨d,l,p⟩ := find_boundary (by omega) i
    have e := (boundary h s a _).mpr p
    cases b with
    | false => exact ⟨d,by omega,e.1⟩
    | true => exact ⟨d+1,by omega,by rw [←rotate];exact e.2.1⟩

#print axioms on
#print axioms offset
#print axioms block
#print axioms internal
#print axioms index_range
#print axioms next_block
#print axioms boundary
#print axioms find_boundary
#print axioms decode
#print axioms read_index
#print axioms scenery
end
end TapeGap
