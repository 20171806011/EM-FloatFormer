import Cycle
namespace Separation
noncomputable section
variable {N M : ℕ}

/-- Block b has ones at 0,1,M-1 and b+3. A unique run of three ones
    straddles each boundary. No external sequence construction is used. -/
def color (N M : ℕ) (i : Fin (N*M)) : Bool :=
  decide (i.val%M=0 ∨ i.val%M=1 ∨ i.val%M=M-1 ∨ i.val%M=i.val/M+3)

theorem paint (i : Fin (N*M)) : color N M i=true ↔
    i.val%M=0 ∨ i.val%M=1 ∨ i.val%M=M-1 ∨ i.val%M=i.val/M+3 := by simp [color]

theorem offset (i : Fin (N*M)) (d : ℕ) : (rot i d).val%M=(i.val%M+d)%M := by
  change ((i.val+d)%(N*M))%M=_
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _),Nat.mod_add_mod]

theorem block (s : M=N+5) (i : Fin (N*M)) : i.val/M<N :=
  (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt

theorem internal (s : M=N+5) (i : Fin (N*M)) {d : ℕ} (l : i.val%M+d<M) :
    (rot i d).val%M=i.val%M+d ∧ (rot i d).val/M=i.val/M := by
  have u := Nat.mul_le_mul_right M (block s i)
  change (i.val/M+1)*M ≤ N*M at u
  rw [Nat.succ_mul] at u
  have rem := Nat.mod_add_div' i.val M
  have bd : i.val+d<N*M := by omega
  refine ⟨by rw [offset,Nat.mod_eq_of_lt l],?_⟩
  change (i.val+d)%(N*M)/M=i.val/M
  rw [Nat.mod_eq_of_lt bd,show i.val+d=(i.val%M+d)+i.val/M*M by omega,
    Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]

theorem post_marker (s : M=N+5) (i : Fin (N*M)) (z : i.val%M=M-1)
    {d : ℕ} (l : d<M) : (rot i (1+d)).val%M=d := by
  rw [offset,z,show M-1+(1+d)=d+M by omega,Nat.add_mod_right,Nat.mod_eq_of_lt l]

theorem exactly_three (s : M=N+5) (i : Fin (N*M)) :
    (color N M i=true ∧ color N M (rot i 1)=true ∧ color N M (rot i 2)=true) ↔
      i.val%M=M-1 := by
  simp only [paint]
  constructor
  · rintro ⟨a,b,c⟩
    rcases a with a|a|a|a
    · have v := internal s i (d:=2) (by omega)
      have zp := Nat.zero_le ((rot i 2).val/M)
      rw [v.1,a] at c; rcases c with x|x|x|x <;> omega
    · have v := internal s i (d:=1) (by omega)
      have zp := Nat.zero_le ((rot i 1).val/M)
      rw [v.1,a] at b; rcases b with x|x|x|x <;> omega
    · exact a
    · have q := block s i
      have v := internal s i (d:=1) (by omega)
      have zp := Nat.zero_le (i.val/M)
      rw [v.1,v.2,a] at b; rcases b with x|x|x|x <;> omega
  · intro h
    exact ⟨Or.inr (Or.inr (Or.inl h)), Or.inl (post_marker s i h (d:=0) (by omega)),
      Or.inr (Or.inl (post_marker s i h (d:=1) (by omega)))⟩

theorem find_marker (s : M=N+5) (i : Fin (N*M)) :
    ∃ d, d<M ∧ (rot i d).val%M=M-1 := by
  have v := Nat.mod_lt i.val (by omega : 0<M)
  refine ⟨M-1-i.val%M,by omega,?_⟩
  rw [offset,show i.val%M+(M-1-i.val%M)=M-1 by omega,Nat.mod_eq_of_lt (by omega : M-1<M)]

theorem shift_inj {L : ℕ} (a b : Fin L) (d : ℕ) (l : d≤L)
    (eq : rot a d=rot b d) : a=b := by
  have back (i : Fin L) : rot (rot i d) (L-d)=i := by
    rw [rotate,Nat.add_sub_of_le l]
    apply Fin.ext
    change (i.val+L)%L=i.val
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  rw [←back a,←back b,eq]

theorem read_index (s : M=N+5) (i j : Fin (N*M)) (zi : i.val%M=0) (zj : j.val%M=0)
    (equal : color N M (rot i (i.val/M+3))=color N M (rot j (i.val/M+3))) : i=j := by
  have u := block s i
  have ti := internal s i (d:=i.val/M+3) (by omega)
  have tj := internal s j (d:=i.val/M+3) (by omega)
  have a := (paint (rot i (i.val/M+3))).mpr (by omega)
  rw [equal,paint] at a
  have zp := Nat.zero_le (i.val/M)
  rw [tj.1,tj.2,zj] at a; have idx : i.val/M=j.val/M := by rcases a with x|x|x|x <;> omega
  have first := Nat.mod_add_div' i.val M
  have last := Nat.mod_add_div' j.val M
  rw [idx] at first
  exact Fin.ext (by omega)

theorem scenery (s : M=N+5) : Windows (color N M) (2*M) := by
  constructor
  · intro i j ne
    by_contra! none
    obtain ⟨d,l,p⟩ := find_marker s i
    have see (a : ℕ) (x : d+a≤2*M) :
        color N M (rot (rot i d) a)=color N M (rot (rot j d) a) := by
      rw [rotate,rotate,none _ x]
    have q : (rot j d).val%M=M-1 := by
      rw [←exactly_three s,←none d (by omega),←see 1 (by omega),←see 2 (by omega)]
      exact (exactly_three s _).mpr p
    have z (x : Fin (N*M)) (e : (rot x d).val%M=M-1) :
        (rot x (d+1)).val%M=0 := by
      rw [←rotate]; exact post_marker s _ e (d:=0) (by omega)
    have np : 0<N := Nat.zero_lt_of_lt (block s i)
    have u : M≤N*M := Nat.le_mul_of_pos_left M np
    apply ne
    apply shift_inj i j (d+1) (by omega)
    apply read_index s _ _ (z i p) (z j q)
    rw [rotate,rotate]
    exact none _ (by have v := block s (rot i (d+1)); omega)
  · intro i b
    obtain ⟨d,l,p⟩ := find_marker s i
    cases b
    · refine ⟨d+3,by omega,?_⟩
      rw [←rotate]
      have eq := post_marker s _ p (d:=2) (by omega)
      apply Bool.eq_false_iff.mpr
      intro a; rw [paint] at a
      change (rot (rot i d) 3).val%M=2 at eq
      have zp := Nat.zero_le ((rot (rot i d) 3).val/M)
      rw [eq] at a; rcases a with x|x|x|x <;> omega
    · exact ⟨d,by omega,((exactly_three s _).mpr p).1⟩

theorem marked (s : M=N+5) (h : 4≤N*M) : Marked h (color N M) := by
  constructor
  · exact (paint _).mpr (Or.inl (Nat.zero_mod _))
  · exact (paint _).mpr (Or.inr (Or.inl (Nat.mod_eq_of_lt (by change 1<M;omega))))
  · have np := Nat.zero_lt_of_lt (block s (last h))
    have enough : M≤N*M := Nat.le_mul_of_pos_left M np
    have eq : (N*M-1)%M=M-1 := by
      rw [show N*M-1=(M-1)+(N-1)*M by rw [Nat.sub_mul,Nat.one_mul]; omega,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : M-1<M)]
    exact (paint _).mpr (Or.inr (Or.inr (Or.inl eq)))

#print axioms paint
#print axioms offset
#print axioms block
#print axioms internal
#print axioms post_marker
#print axioms exactly_three
#print axioms find_marker
#print axioms shift_inj
#print axioms read_index
#print axioms scenery
#print axioms marked
end
end Separation
