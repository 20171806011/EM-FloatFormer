import Cycle

namespace Separation
noncomputable section
open Letter Name
variable {L n : ℕ} {h : 4≤L} {f : Fin L → Bool}

def draw (pulse : Bool) : Rule (Name L)
  | bright, _ => if pulse then dark else bright
  | dark, _ => dark
  | clock i, x => base (clock i) x

def play (z : Name L) : List Bool → Word → Name L
  | b::bs,x::xs => play (draw b z x) bs xs
  | _,_ => z

def global (h : 4≤L) (f : Fin L → Bool) (t : List Bool) :=
  ∀ x : Word, x.length=t.length →
    (script h f).out (play (clock (c0 h)) t x)=target (script h f) x

theorem play_join (z : Name L) (a b : List Bool) (x y : Word) (eq : x.length=a.length) :
    play z (a++b) (x++y)=play (play z a x) b y := by
  induction a generalizing z x with
  | nil => simp at eq; subst x; rfl
  | cons c a ih =>
    cases x with
    | nil => simp at eq
    | cons d x => exact ih (draw c z d) x (Nat.succ.inj eq)

variable {t u : List Bool} {x : Word}

theorem stays_dark (t : List Bool) (x : Word) : play (dark : Name L) t x=dark := by
  induction t generalizing x with
  | nil => rfl
  | cons b t ih => cases x with
    | nil => rfl
    | cons a x => exact ih x

theorem pulse_effect (eq : x.length=t.length) :
    play (bright : Name L) t x=if true∈t then dark else bright := by
  induction t generalizing x with
  | nil => simp [play]
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons a x =>
      cases b
      · simpa [play,draw] using ih (Nat.succ.inj eq : x.length=t.length)
      · simp [play,draw,stays_dark]

theorem clear (no : true∉t) (eq : x.length=t.length) (z : Name L) :
    play z t x=walk base z x := by
  induction t generalizing z x with
  | nil => simp at eq; subst x; rfl
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons a x =>
      have off : b=false := by cases b <;> simp_all
      have e : draw b z a=base z a := by subst b; cases z <;> rfl
      rw [play,e,walk]
      exact ih (fun g => no (List.mem_cons_of_mem _ g)) (Nat.succ.inj eq) _

/-- Before the final step of the long prefix, a non-shortcut path cannot
    see the exceptional row. This covers every ternary word, not just pure runs. -/
theorem quiet (i : Fin L) (pos : 0<i.val) (len : i.val+t.length≤L)
    (eq : x.length=t.length) : play (clock i) t x=walk base (clock i) x := by
  induction t generalizing i x with
  | nil => simp at eq; subst x; rfl
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons a x =>
      rw [play,draw,walk]
      have l : x.length=t.length := Nat.succ.inj eq
      by_cases zero : t.length=0
      · have y := List.length_eq_zero_iff.mp zero
        have z := List.length_eq_zero_iff.mp (l.trans zero)
        rw [y,z]; rfl
      have lt : i.val+1<L := by simp only [List.length_cons] at len;omega
      have ri : (rot i 1).val=i.val+1 := Nat.mod_eq_of_lt lt
      have cont := ih (rot i 1) (by omega)
        (by simp only [List.length_cons] at len;omega) l
      cases a with
      | C => exact cont
      | S => simpa only [base,ite_eq_right pos.ne'] using cont
      | H =>
        rw [base,ite_eq_right pos.ne',ite_eq_right lt.ne]
        exact ih i pos (by simp only [List.length_cons] at len;omega) l

theorem no_shortcut (h : 4≤L) (b : Bool) (l : t.length=L-1) (eq : x.length=t.length)
    (a : Letter) (neq : a≠S) :
    play (clock (c0 h)) (b::t) (a::x)=loc (script h f) (a::x) := by
  have q := quiet (c1 h) (by simp [c1]) (by simp [c1,l];omega) eq
  cases a with
  | C => rw [play,draw,base,from_zero]; exact q
  | S => exact (neq rfl).elim
  | H =>
    have e : draw b (clock (c0 h)) H=clock (c1 h) := by
      rw [draw,base,ite_eq_left (by rfl : (c0 h).val=0),from_zero]
    rw [play,e]; exact q

theorem first_block (h : 4≤L) (b : Bool) (l : t.length=L-1)
    (hit : true∈t) (eq : x.length=L) :
    play (clock (c0 h)) (b::t) x=loc (script h f) x := by
  cases x with
  | nil => simp at eq;omega
  | cons a y =>
    have ly : y.length=t.length := by simp only [List.length_cons] at eq;omega
    by_cases e : a=S
    · subst a
      have k : draw b (clock (c0 h)) S=bright := rfl
      rw [play,k,pulse_effect ly,ite_eq_left hit]
      exact (constant_walk (P:=script h f) (z:=dark) (fun _ => rfl) y).symm
    · exact no_shortcut h b l ly a e

theorem valid (h : 4≤L) (f : Fin L → Bool) (b : Bool) (l : t.length=L-1)
    (hit : true∈t) (off : true∉u) : global h f ((b::t)++u) := by
  intro x eq
  have first : (b::t).length=L := by simp [l];omega
  have len : x.length=L+u.length := by rwa [List.length_append,first] at eq
  let y := x.take L
  let z := x.drop L
  have ly : y.length=L := by simp [y,len]
  have lz : z.length=u.length := by simp [z,len]
  rw [show x=y++z from (List.take_append_drop ..).symm,play_join _ _ _ _ _ (ly.trans first.symm),
    first_block (f:=f) h b l hit ly,clear off lz]
  unfold target
  rw [loc_join (script h f) (by omega)]
  rfl

theorem invalid_late (h : 4≤L) (f : Fin L → Bool) (b : Bool) (l : t.length=L-1)
    (late : true∈u) : ¬global h f ((b::t)++u) := by
  intro success
  have len : (atEnd L).length=L := by simp [atEnd];omega
  have first : (b::t).length=L := by simp [l];omega
  have hit : play (clock (c0 h)) (b::t) (atEnd L)=bright := by
    rw [←access_A h f]
    exact no_shortcut h b l (by simp [l];omega : (List.replicate (L-2) C++[H]).length=t.length)
      C (by intro g;cases g)
  have z := success (atEnd L++List.replicate u.length H) (by simp [len];omega)
  unfold target at z
  rw [play_join _ _ _ _ _ (len.trans first.symm),hit,pulse_effect (List.length_replicate ..),
    ite_eq_left late,loc_join _ (by omega),access_A,constant_walk (z:=bright) (P:=script h f)
      (fun _ => rfl)] at z
  cases z

theorem invalid_early (h : 4≤L) (f : Fin L → Bool) (b : Bool)
    (miss : true∉t) (off : true∉u) : ¬global h f ((b::t)++u) := by
  intro success
  have z := success (S::List.replicate (t++u).length H) (by simp)
  unfold target at z
  have pulse : draw b (clock (c0 h)) S=bright := rfl
  have no : true∉t++u := by simp [miss,off]
  change (script h f).out (play (clock (c0 h)) (b::(t++u)) _) = _ at z
  rw [play,pulse,pulse_effect (List.length_replicate ..),ite_eq_right no,loc] at z
  change true=(script h f).out (walk (script h f).next dark _) at z
  rw [constant_walk (z:=dark) (P:=script h f) (fun _ => rfl)] at z
  cases z

theorem exact_event (h : 4≤L) (f : Fin L → Bool) (b : Bool) (l : t.length=L-1) :
    global h f ((b::t)++u) ↔ true∈t ∧ true∉u := by
  constructor
  · intro yes
    have off : true∉u := fun late => invalid_late h f b l late yes
    exact ⟨Classical.byContradiction fun miss => invalid_early h f b miss off yes,off⟩
  · exact fun g => valid h f b l g.1 g.2

#print axioms play_join
#print axioms stays_dark
#print axioms pulse_effect
#print axioms clear
#print axioms quiet
#print axioms no_shortcut
#print axioms first_block
#print axioms valid
#print axioms invalid_late
#print axioms invalid_early
#print axioms exact_event
end
end Separation
