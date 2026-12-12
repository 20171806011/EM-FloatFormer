import Lanes
namespace TapeGap
open Name Letter
noncomputable section
variable {m L r n j : ℕ}

def zero (h : Layout m L) : Fin m := ⟨0,by have q := h.count;omega⟩
def start (h : Layout m L) : Name m L := lane (zero h) ⟨0,by have q := h.room;omega⟩
def gate (h : Layout m L) : Fin L := ⟨m-1,by have q := h.room;omega⟩
def live (h : Layout m L) : Fin L := ⟨m,h.room⟩

def first (z : Name m L) : Letter → Name m L
  | C => base z C
  | S => dark

/-- The time-specific update is part of the target function, not
    part of the iid machine. Every binary word is admissible. -/
def loc (h : Layout m L) (x : Word) : Name m L :=
  match x.drop (m-1) with
  | [] => walk base (start h) x
  | a::y => walk base (first (walk base (start h) (x.take (m-1))) a) y

def target (h : Layout m L) (f : Colors m L) (x : Word) := paint f (loc h x)

def route (a : Fin m) : Word := List.replicate a.val S ++ List.replicate (m-1-a.val) C

theorem length_route (a : Fin m) : (route a).length=m-1 := by simp [route];omega

theorem factor {Z : Type} {x : List Z} (le : j≤x.length) :
    ∃ u v, u.length=j ∧ x=u++v := by
  exact ⟨x.take j,x.drop j,List.length_take_of_le le,(List.take_append_drop ..).symm⟩

theorem before {Z : Type} {x : List Z} (p : 0<m) (le : m≤x.length) :
    ∃ u a v, u.length=m-1 ∧ x=u++a::v := by
  obtain ⟨u,v,l,rfl⟩ := factor (by omega : m-1≤x.length)
  cases v with
  | nil => simp at le;omega
  | cons a v => exact ⟨u,a,v,l,rfl⟩

theorem loc_split (h : Layout m L) {u : Word} (l : u.length=m-1) (a : Letter) (v : Word) :
    loc h (u++a::v)=walk base (first (walk base (start h) u) a) v := by
  simp [loc,List.take_left' l,List.drop_left' l]

theorem loc_join (h : Layout m L) {x : Word} (le : m≤x.length) (y : Word) :
    loc h (x++y)=walk base (loc h x) y := by
  have pos := h.count
  obtain ⟨u,a,v,l,rfl⟩ := before (by omega : 0<m) le
  rw [List.append_assoc,List.cons_append,loc_split h l,loc_split h l,walk_join]

theorem selector (h : Layout m L) {x : Word} (l : x.length<m) :
    ∃ a : Fin m, walk base (start h) x=lane a ⟨x.length,lt_trans l h.room⟩ := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨zero h,rfl⟩
  | append_singleton x b ih =>
    have room := h.room
    have len : (x++[b]).length=x.length+1 := by simp
    have u : x.length+1<m := by omega
    obtain ⟨a,p⟩ := ih (by omega)
    have r : rot (⟨x.length,by omega⟩ : Fin L) 1=⟨(x++[b]).length,by omega⟩ :=
      Fin.ext ((Nat.mod_eq_of_lt (by omega : x.length+1<L)).trans len.symm)
    rw [walk_join,p,walk]
    cases b with
    | C => exact ⟨a,by rw [base,r];rfl⟩
    | S => exact ⟨rot a 1,by rw [base,ite_eq_left u,r];rfl⟩

theorem at_gate (h : Layout m L) {x : Word} (eq : x.length=m-1) :
    ∃ a : Fin m, walk base (start h) x=lane a (gate h) := by
  have p := h.count
  obtain ⟨a,v⟩ := selector h (x:=x) (by omega)
  exact ⟨a,v.trans (congrArg (lane a) (Fin.ext eq))⟩

theorem all_S (h : Layout m L) {t : ℕ} (lt : t<m) :
    walk base (start h) (List.replicate t S)=lane ⟨t,lt⟩ ⟨t,lt_trans lt h.room⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have room := h.room
    rw [List.replicate_succ',walk_join,ih (by omega),walk,base,ite_eq_left lt,walk]
    exact congrArg₂ lane (Fin.ext (Nat.mod_eq_of_lt lt))
      (Fin.ext (Nat.mod_eq_of_lt (by omega : t+1<L)))

theorem access (h : Layout m L) (a : Fin m) :
    walk base (start h) (route a)=lane a (gate h) := by
  have room := h.room
  unfold route
  rw [walk_join,all_S h a.isLt,advance]
  apply congrArg (lane a)
  apply Fin.ext
  change (a.val+(m-1-a.val))%L=m-1
  rw [Nat.add_sub_of_le (by omega : a.val≤m-1),Nat.mod_eq_of_lt (by omega)]

theorem at_C (h : Layout m L) (a : Fin m) : base (lane a (gate h)) C=lane a (live h) := by
  have p := h.count
  rw [base]
  apply congrArg (lane a)
  apply Fin.ext
  change (m-1+1)%L=m
  rw [Nat.sub_add_cancel (by omega : 1≤m),Nat.mod_eq_of_lt h.room]

theorem at_S (h : Layout m L) (a : Fin m) : base (lane a (gate h)) S=bright := by
  have p := h.count
  simp [base,gate,show m-1+1=m by omega]

theorem go (h : Layout m L) (a : Fin m) (v : Word) :
    loc h (route a++C::v)=walk base (lane a (live h)) v := by
  rw [loc_split h (length_route a),access,first,at_C]

theorem stop (h : Layout m L) (a : Fin m) (v : Word) :
    loc h (route a++S::v)=dark := by
  rw [loc_split h (length_route a),first]
  exact hold (D:=base) (a:=dark) (fun _ => rfl) v

theorem wait_live (h : Layout m L) (a : Fin m) (k : ℕ) :
    walk base (lane a (live h)) (List.replicate k S)=lane a (live h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : base (lane a (live h)) S=lane a (live h) := by simp [base,live]
    rwa [List.replicate_succ,walk,e]

def revisit (L : ℕ) : Word := List.replicate (L-1) C ++ [S]

theorem revisit_length (h : Layout m L) : (revisit L).length=L := by
  have u := h.room
  simp [revisit];omega

theorem revisit_A (h : Layout m L) (a : Fin m) : walk base (lane a (live h)) (revisit L)=bright := by
  have p := h.count
  have room := h.room
  have eq : rot (live h) (L-1)=gate h := by
    apply Fin.ext
    change (m+(L-1))%L=m-1
    rw [show m+(L-1)=(m-1)+L by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [revisit,walk_join,advance,eq,walk,at_S,walk]

theorem reachable (h : Layout m L) (len : m+L≤j) (z : Name m L) :
    ∃ x : Word, x.length=j ∧ loc h x=z := by
  have p := h.count
  have room := h.room
  cases z with
  | bright =>
    refine ⟨route (zero h)++ C::(revisit L++List.replicate (j-(m+L)) S),?_,?_⟩
    · simp [length_route,revisit_length h];omega
    · rw [go,walk_join,revisit_A]
      exact hold (D:=base) (a:=bright) (fun _ => rfl) _
  | dark =>
    refine ⟨route (zero h)++ S::List.replicate (j-m) S,?_,stop h _ _⟩
    simp [length_route];omega
  | lane a t =>
    obtain ⟨k,lk,e⟩ : ∃ k, k<L ∧ rot (live h) k=t := by
      by_cases u : m≤t.val
      · exact ⟨t.val-m,by omega,Fin.ext (by
          change (m+(t.val-m))%L=t.val
          rw [Nat.add_sub_of_le u,Nat.mod_eq_of_lt t.isLt])⟩
      · exact ⟨t.val+L-m,by omega,Fin.ext (by
          change (m+(t.val+L-m))%L=t.val
          rw [Nat.add_sub_of_le (by omega : m≤t.val+L),Nat.add_mod_right,Nat.mod_eq_of_lt t.isLt])⟩
    refine ⟨route a++ C::(List.replicate (j-m-k) S++List.replicate k C),?_,?_⟩
    · simp [length_route];omega
    · rw [go,walk_join,wait_live,advance,e]

#print axioms length_route
#print axioms factor
#print axioms before
#print axioms loc_split
#print axioms loc_join
#print axioms selector
#print axioms at_gate
#print axioms all_S
#print axioms access
#print axioms at_C
#print axioms at_S
#print axioms go
#print axioms stop
#print axioms wait_live
#print axioms revisit_length
#print axioms revisit_A
#print axioms reachable
end
end TapeGap
