import Bandwidth
namespace Weave
open TapeGap Letter Name
noncomputable section
variable {d m j r L n : ℕ} {f : Colors m L}

abbrev Live (m L : ℕ) := Option (Fin m × Fin L)
def view : Live m L → Name m L
  | none => bright
  | some (a,t) => lane a t
def hide : Name m L → Live m L
  | bright | dark => none
  | lane a t => some (a,t)

theorem live_count (m L : ℕ) : Fintype.card (Live m L)=m*L+1 := by simp [Live]

theorem visible (x : Live m L) : hide (view x)=x := by
  rcases x with (_|⟨a,t⟩) <;> rfl

theorem nonzero (x : Live m L) : view x ≠ dark := by
  rcases x with (_|⟨a,t⟩) <;> simp [view]

def turn : Rule (Live m L) := fun u x => hide (base (view u) x)

theorem update (x : Live m L) (b : Letter) : view (turn x b)=base (view x) b := by
  rcases x with (_|⟨a,t⟩)
  · rfl
  cases b with
  | C => rfl
  | S => unfold turn;rw [view,base];split <;> try split
         all_goals rfl

theorem moves (x : Live m L) (w : Word) : view (walk turn x w)=walk base (view x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [walk,ih,update,walk]

variable (h : Layout m L)
def zeroLive (h : Layout m L) : Live m L := hide (start h)
theorem initial_moves (x : Word) : view (walk turn (zeroLive h) x)=walk base (start h) x := by
  rw [moves];rfl

theorem is_flag (x : Word) : walk turn (zeroLive h) x=none ↔ walk base (start h) x=bright := by
  rw [←initial_moves]
  cases walk turn (zeroLive h) x with
  | none => simp [view]
  | some v => cases v; simp [view]

theorem ring_spec (f : Colors m L) (x y : Word) (l : x.length=m) :
    target h f (x++y)=true ↔
      walk turn (zeroLive h) x≠none ∧ paint f (view (walk turn (zeroLive h) (x++y)))=true := by
  have p := h.count
  obtain ⟨u,a,v,lu,rfl⟩ := before (m:=m) (by omega) l.ge
  have nil : v=[] := List.length_eq_zero_iff.mp (by simp at l;omega)
  subst v
  obtain ⟨b,eq⟩ := at_gate h lu
  rw [ne_eq,is_flag,initial_moves,walk_join,eq,walk,walk,walk_join,walk_join,eq,walk,walk,
    List.append_assoc,List.singleton_append]
  cases a with
  | C => rw [at_C,target,loc_split h lu,eq,first,at_C];simp
  | S => rw [at_S,target,loc_split h lu,first,hold (D:=base) (a:=dark) (fun _ => rfl)];simp [paint]

def ring (h : Layout m L) (f : Colors m L) : Core (Live m L) m (target h f) where
  D := turn
  s := zeroLive h
  A := none
  out := fun z => paint f (view z)
  stable := fun _ => rfl
  spec := ring_spec h f

include h in
theorem lane_wait (b : Fin m) (i : Fin L) (x : Word) (l : x.length<distance m i) :
    walk base (lane b i) x≠bright := by
  induction x generalizing b i with
  | nil => simp [walk]
  | cons a x ih =>
    have next := move_distance h i
    rw [List.length_cons] at l
    rw [walk]
    cases a with
    | C => rw [base];exact ih _ _ (by omega)
    | S =>
      rw [base];split
      · exact ih _ _ (by omega)
      · split
        · rename_i eq
          have r : distance m i=1 := by unfold distance;split <;> omega
          omega
        · exact ih _ _ (by omega)

theorem ring_guard (f : Colors m L) : Guard (ring h f) (L-1) := by
  intro x y lx ly q
  change walk turn (zeroLive h) x≠none at q
  change walk turn (zeroLive h) (x++y)≠none
  rw [ne_eq,is_flag] at q ⊢
  have p := h.count
  have small := h.room
  obtain ⟨u,a,v,lu,rfl⟩ := before (m:=m) (by omega) lx.ge
  have nil : v=[] := List.length_eq_zero_iff.mp (by simp at lx;omega)
  subst v
  obtain ⟨b,eq⟩ := at_gate h lu
  rw [walk_join,eq,walk,walk] at q
  rw [walk_join,walk_join,eq,walk,walk]
  cases a with
  | S => exact (q (at_S h b)).elim
  | C =>
    rw [at_C]
    apply lane_wait h
    simp [distance,live,ly];omega

def ring_full (h : Layout m L) (w : Windows f r) (jl : m+L≤j) (nl : r≤n) :
    Full (Live m L) j n (target h f) := by
  choose rep len eq using reachable h jl
  have read (v : Name m L) (x : Word) :
      target h f (rep v++x)=paint f (walk base v x) := by
    rw [target,loc_join h (by rw [len];omega),eq]
  have dead (x : Word) : paint f (walk base (dark : Name m L) x)=false := by
    rw [hold (D:=base) (a:=dark) (fun _ => rfl)];rfl
  refine ⟨rep dark,len _,fun x _ => (read _ _).trans (dead x),fun z => rep (view z),
    fun z => len _,?_,?_⟩
  · intro z
    obtain ⟨x,l,q⟩ := all_apart h w nl _ _ (nonzero z)
    rw [dead] at q
    exact ⟨x,l,by rw [read]; exact Bool.eq_true_of_not_eq_false q⟩
  · intro z v ne
    have nz : view z ≠ view v := by
      intro p
      exact ne (by rw [←visible z,←visible v,p])
    obtain ⟨x,l,q⟩ := all_apart h w nl _ _ nz
    exact ⟨x,l,by rwa [read,read]⟩

#print axioms live_count
#print axioms visible
#print axioms nonzero
#print axioms update
#print axioms moves
#print axioms initial_moves
#print axioms is_flag
#print axioms ring_spec
#print axioms lane_wait
#print axioms ring_guard
end
end Weave
