import Cost
namespace TapeGap
open Name Letter
noncomputable section

variable {m L n : ℕ}

def draw (pulse : Bool) : Rule (Name m L)
  | bright,_ => if pulse then dark else bright
  | dark,_ => dark
  | lane a i,x => base (lane a i) x

def play (z : Name m L) : List Bool → Word → Name m L
  | b::bs,a::xs => play (draw b z a) bs xs
  | _,_ => z

def global (h : Layout m L) (f : Colors m L) (t : List Bool) :=
  ∀ x : Word, x.length=t.length → paint f (play (start h) t x)=target h f x

theorem play_join (z : Name m L) (a b : List Bool) (x y : Word) (eq : x.length=a.length) :
    play z (a++b) (x++y)=play (play z a x) b y := by
  induction a generalizing z x with
  | nil => simp at eq; subst x; rfl
  | cons c a ih =>
    cases x with
    | nil => simp at eq
    | cons v x => exact ih (draw c z v) x (Nat.succ.inj eq)

variable {a t u : List Bool} {x y : Word}

theorem stays_dark (t : List Bool) (x : Word) : play (dark : Name m L) t x=dark := by
  induction t generalizing x with
  | nil => rfl
  | cons b t ih => cases x with
    | nil => rfl
    | cons i x => exact ih x

theorem pulse_effect (eq : x.length=t.length) :
    play (bright : Name m L) t x=if true∈t then dark else bright := by
  induction t generalizing x with
  | nil => simp [play]
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons i x =>
      cases b
      · simpa [play,draw] using ih (Nat.succ.inj eq : x.length=t.length)
      · simp [play,draw,stays_dark]

theorem clear (no : true∉t) (eq : x.length=t.length) (z : Name m L) :
    play z t x=walk base z x := by
  induction t generalizing z x with
  | nil => simp at eq;subst x;rfl
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons i x =>
      have off : b=false := by cases b <;> simp_all
      have e : draw b z i=base z i := by subst b;cases z <;> rfl
      rw [play,e,walk]
      exact ih (fun g => no (List.mem_cons_of_mem _ g)) (Nat.succ.inj eq) _

/-- Steps up to and including the earliest possible visit to bright. -/
def distance (m : ℕ) (i : Fin L) := if i.val<m then m-i.val else L-i.val+m

theorem move_distance (h : Layout m L) (i : Fin L) :
    distance m i ≤ distance m (rot i 1)+1 := by
  have pos := h.count
  have room := h.room
  by_cases q : i.val+1=L
  · have e : (rot i 1).val=0 := by simp [rot,q]
    unfold distance;rw [e];split_ifs <;> omega
  · have e : (rot i 1).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
    unfold distance;rw [e];split_ifs <;> omega

/-- Covers arbitrary mixed binary words, whether or not they wait. -/
theorem quiet (h : Layout m L) (b : Fin m) (i : Fin L)
    (time : t.length≤distance m i) (eq : x.length=t.length) :
    play (lane b i) t x=walk base (lane b i) x := by
  induction t generalizing b i x with
  | nil => simp at eq; subst x;rfl
  | cons e t ih =>
    cases x with
    | nil => simp at eq
    | cons j x =>
      have len : x.length=t.length := Nat.succ.inj eq
      have next := move_distance h i
      rw [List.length_cons] at time
      rw [play,draw,walk]
      cases j with
      | C => rw [base];exact ih _ _ (by omega) len
      | S =>
        rw [base]
        split
        · exact ih _ _ (by omega) len
        · split
          · rename_i q
            have d : distance m i=1 := by unfold distance;split <;> omega
            have nil : t=[] := List.length_eq_zero_iff.mp (by omega)
            have empty : x=[] := List.length_eq_zero_iff.mp (by omega)
            subst x;subst t;rfl
          · exact ih _ _ (by omega) len

theorem quiet_start (h : Layout m L) (l : a.length=m) (eq : x.length=m) :
    play (start h) a x=walk base (start h) x := by
  have p := h.count
  unfold start
  apply quiet h
  · simp [distance,l,show 0<m by omega]
  · exact eq.trans l.symm

theorem quiet_live (h : Layout m L) (b : Fin m) (l : t.length=L) (eq : y.length=L) :
    play (lane b (live h)) t y=walk base (lane b (live h)) y := by
  have room := h.room
  apply quiet h
  · simp [distance,live,l];omega
  · exact eq.trans l.symm

theorem first_block (h : Layout m L) (p : a.length=m) (l : t.length=L)
    (hit : true∈t) (eq : x.length=m+L) :
    play (start h) (a++t) x=loc h x := by
  have count := h.count
  obtain ⟨u,j,v,lu,rfl⟩ := before (m:=m) (by omega) (by omega : m≤x.length)
  have b : (u++[j]).length=m := by simp [lu];omega
  have len : v.length=L := by simp at eq;omega
  obtain ⟨g,d⟩ := at_gate h lu
  rw [show u++j::v=(u++[j])++v by simp,play_join _ _ _ _ _ (b.trans p.symm),
    quiet_start h p b,walk_join,d,walk,walk,List.append_assoc,List.singleton_append,
    loc_split h lu,d]
  cases j with
  | C => rw [first,at_C,quiet_live h _ l len]
  | S =>
    rw [at_S,pulse_effect (len.trans l.symm),ite_eq_left hit,first]
    exact (hold (D:=base) (a:=dark) (fun _ => rfl) _).symm

theorem valid (h : Layout m L) (f : Colors m L) (p : a.length=m) (l : t.length=L)
    (hit : true∈t) (off : true∉u) : global h f ((a++t)++u) := by
  intro x eq
  have len : x.length=m+L+u.length := by simpa [p,l,Nat.add_assoc] using eq
  obtain ⟨v,w,lv,rfl⟩ := factor (by omega : m+L≤x.length)
  have lw : w.length=u.length := by simp [lv] at len;exact len
  unfold target
  rw [play_join _ _ _ _ _ (by simp [lv,p,l]),first_block h p l hit lv,clear off lw,
    loc_join h (by omega)]

theorem invalid_late (h : Layout m L) (f : Colors m L) (p : a.length=m) (l : t.length=L)
    (late : true∈u) : ¬global h f ((a++t)++u) := by
  intro good
  have count := h.count
  let v := route (zero h)++[C]
  let y := revisit L
  let z := List.replicate u.length C
  have lv : v.length=m := by simp [v,length_route];omega
  have ly : y.length=L := revisit_length h
  have lz : z.length=u.length := List.length_replicate ..
  have vC : walk base (start h) v=lane (zero h) (live h) := by
    unfold v;rw [walk_join,access,walk,at_C,walk]
  have g := good ((v++y)++z) (by simp [lv,ly,lz,p,l])
  unfold target at g
  rw [play_join _ _ _ _ _ (by simp [lv,ly,p,l]),
      play_join _ _ _ _ _ (lv.trans p.symm),quiet_start h p lv,vC,quiet_live h _ l ly,
      show y=revisit L from rfl,revisit_A,pulse_effect lz,ite_eq_left late,
      loc_join h (by simp [lv]), show v=route (zero h)++[C] from rfl,
      List.append_assoc,List.singleton_append,go,revisit_A,hold (D:=base) (a:=bright)
        (fun _ => rfl)] at g
  cases g

theorem invalid_early (h : Layout m L) (f : Colors m L) (p : a.length=m)
    (miss : true∉t) (off : true∉u) : ¬global h f ((a++t)++u) := by
  intro good
  have count := h.count
  let v := route (zero h)++[S]
  let z := List.replicate (t++u).length C
  have lv : v.length=m := by simp [v,length_route];omega
  have lz : z.length=(t++u).length := List.length_replicate ..
  have vS : walk base (start h) v=bright := by
    unfold v;rw [walk_join,access,walk,at_S,walk]
  have g := good (v++z) (by simp [lv,lz,p])
  have no : true∉t++u := by simp [miss,off]
  unfold target at g
  rw [List.append_assoc a,play_join _ _ _ _ _ (lv.trans p.symm),quiet_start h p lv,vS,
    pulse_effect lz,ite_eq_right no,show v=route (zero h)++[S] from rfl,
    List.append_assoc,List.singleton_append,stop] at g
  cases g

theorem exact_event (h : Layout m L) (f : Colors m L) (p : a.length=m) (l : t.length=L) :
    global h f ((a++t)++u) ↔ true∈t ∧ true∉u := by
  constructor
  · intro good
    have no : true∉u := fun hit => invalid_late h f p l hit good
    exact ⟨Classical.byContradiction (fun miss => invalid_early h f p miss no good),no⟩
  · exact fun ok => valid h f p l ok.1 ok.2

#print axioms play_join
#print axioms stays_dark
#print axioms pulse_effect
#print axioms clear
#print axioms move_distance
#print axioms quiet
#print axioms quiet_start
#print axioms quiet_live
#print axioms first_block
#print axioms valid
#print axioms invalid_late
#print axioms invalid_early
#print axioms exact_event
end
end TapeGap
