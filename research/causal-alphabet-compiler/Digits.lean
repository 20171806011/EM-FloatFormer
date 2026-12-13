import Orbit
namespace Bridge
open Rolling Beacon

variable {d n k a t : Nat} {g : Nat → Nat} {F : Word → Nat}

def digits (d : Nat) : Nat → Nat → Word
  | 0, _ => []
  | t+1, i => i%d :: digits d t (i/d)

theorem digits_ok (p : 0<d) (i t : Nat) : Legal d (digits d t i) ∧ (digits d t i).length=t := by
  induction t generalizing i with
  | zero => exact ⟨trivial,rfl⟩
  | succ t ih =>
    obtain ⟨u,v⟩ := ih (i/d)
    exact ⟨⟨u,Nat.mod_lt _ p⟩,by simp [digits,v]⟩

theorem digits_diff (p : 0<d) {i j : Nat} (hi : i<d^t) (hj : j<d^t)
    (eq : digits d t i=digits d t j) : i=j := by
  induction t generalizing i j with
  | zero => simp at hi hj; omega
  | succ t ih =>
    rw [Nat.pow_succ] at hi hj
    simp only [digits,List.cons.injEq] at eq
    have e := ih ((Nat.div_lt_iff_lt_mul p).mpr hi) ((Nat.div_lt_iff_lt_mul p).mpr hj) eq.2
    have a := Nat.div_add_mod i d
    rw [e,eq.1,Nat.div_add_mod] at a
    exact a.symm

theorem all_marks {q : Nat} {f : Nat → Nat} (m : Marks q q f) {i : Nat} (l : i<q) :
    ∃ j, j<q ∧ f j=i := by
  apply Classical.byContradiction
  intro h
  exact pigeon (extend m l (fun j u z => h ⟨j,u,z.symm⟩))

theorem complete (p : 0<d) (e : d^k=2^n) (b : ∀ w, Legal d w → F w<2^n)
    (inj : ∀ u v, Legal d u → Legal d v → u.length=k → v.length=k → F u=F v → u=v) :
    Reaches d (2^n) k F := by
  have m : Marks (2^n) (2^n) (fun i => F (digits d k i)) := by
    refine ⟨fun i _ => b _ (digits_ok p i k).1,?_⟩
    intro i j x y eq
    obtain ⟨a,c⟩ := digits_ok p i k
    obtain ⟨r,t⟩ := digits_ok p j k
    have same := inj _ _ a r c t eq
    exact Nat.ne_of_lt x (digits_diff p (by omega) (by omega) same)
  intro i l
  obtain ⟨j,_,v⟩ := all_marks m l
  obtain ⟨a,h⟩ := digits_ok p j k
  exact ⟨_,a,h,v⟩

/-- During the first k ticks each fresh column has support S.
No other active coordinate feeds into S within the first k−1 shifts. -/
structure Spaced (d n k : Nat) (g : Nat → Nat) (S : Nat → Prop) : Prop where
  positive : 0<n
  span : 0<k
  bound : Columns d n g
  room : ∀ i, S i → i+k≤n
  quiet : ∀ i a j, S i → a<d → 0<j → j<k → (g a).testBit (i+j)=false
  decoder : ∀ a b, a<d → b<d → (∀ i, S i → (g a).testBit i=(g b).testBit i) → a=b

variable {S : Nat → Prop}

theorem quiet_after (s : Spaced d n k g S) {w : Word} (l : Legal d w)
    {i j : Nat} (u : S i) (q : 0<j) (p : j+w.length≤k) :
    (track (shift n g) w).testBit (i+j)=false := by
  induction w generalizing j with
  | nil => simp [track]
  | cons a w ih =>
    rw [List.length_cons] at p
    have r := s.room _ u
    rw [track,shift,Nat.testBit_xor,s.quiet i a j u l.2 q (by omega),Bool.xor_false,
        turn_at _ (by omega : i+j<n)]
    by_cases x : i+j+1=n
    · have e : w=[] := List.eq_nil_of_length_eq_zero (by omega)
      rw [e,track,Nat.zero_testBit]
    · rw [ite_eq_right x,Nat.add_assoc]
      exact ih l.1 (by omega) (by omega)

theorem last_read (s : Spaced d n k g S) {w : Word} (l : Legal d w) (lt : w.length<k)
    {i : Nat} (u : S i) (a : Nat) :
    (track (shift n g) (a::w)).testBit i=(g a).testBit i := by
  have r := s.room _ u
  have t := s.span
  rw [track,shift,Nat.testBit_xor,turn_at _ (by omega : i<n)]
  by_cases x : i+1=n
  · have e : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e,track,Nat.zero_testBit,Bool.false_xor]
  · rw [ite_eq_right x,quiet_after s l u (by decide : 0<1) (by omega),Bool.false_xor]

theorem spaced_injection (s : Spaced d n k g S) {u v : Word} (p : Legal d u) (q : Legal d v)
    (len : u.length=v.length) (small : u.length≤k)
    (z : track (shift n g) u=track (shift n g) v) : u=v := by
  induction u generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp only [List.length_cons] at len small
      have e : a=b := by
        apply s.decoder _ _ p.2 q.2
        intro i h
        rw [←last_read s p.1 (by omega) h,←last_read s q.1 (by omega) h,z]
      subst b
      have t := congrArg (fun x => x ^^^ g a) z
      simp only [track,shift,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at t
      have j := spin_injective s.positive (legal_shift s.positive s.bound p.1)
        (legal_shift s.positive s.bound q.1) t
      rw [ih p.1 q.1 (by omega) (by omega) j]

theorem spaced_reach (s : Spaced d n k g S) (p : 0<d) (e : d^k=2^n) :
    Reaches d (2^n) k (track (shift n g)) :=
  complete p e (fun _ l => legal_shift s.positive s.bound l)
    (fun _ _ a b c h => spaced_injection s a b (c.trans h.symm) (Nat.le_of_eq c))

end Bridge

#print axioms Bridge.digits_ok
#print axioms Bridge.digits_diff
#print axioms Bridge.all_marks
#print axioms Bridge.complete
#print axioms Bridge.quiet_after
#print axioms Bridge.last_read
#print axioms Bridge.spaced_injection
#print axioms Bridge.spaced_reach
