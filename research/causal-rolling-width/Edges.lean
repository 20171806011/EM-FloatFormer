import Counting
namespace Rolling

variable {d r k b i j t a : Nat} {p : Reg b}

/-- Any path assignment from the converse relaxation. No requirement that
all histories at one word give the same physical update. -/
structure Path (r k d b : Nat) where
  size : Size r k d
  label : Word → Reg b
  sep : Separates d (X d k) label
  mob : ∀ w i, Legal d w → i<d → Sparse (label w) (label (i::w))

namespace Path

variable (m : Path r k d b)

def live (t : Nat) (p : Reg b) :=
  ∃ w : Word, Legal d w ∧ w.length=t ∧ m.label w=p

noncomputable def rep (t : Nat) (p : Reg b) : Word := by
  classical
  exact if h : m.live t p then Classical.choose h else []

theorem rep_ok (h : m.live t p) :
    Legal d (m.rep t p) ∧ (m.rep t p).length=t ∧ m.label (m.rep t p)=p := by
  unfold rep
  rw [dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def value (t : Nat) (p : Reg b) := X d k (m.rep t p)
noncomputable def chooseMove (t : Nat) (p : Reg b) (a : Nat) :=
  move p (m.label (a::m.rep t p))

theorem chosen (h : m.live t p) (g : a<d) :
    m.chooseMove t p a≤b ∧ m.label (a::m.rep t p)=flip p (m.chooseMove t p a) := by
  obtain ⟨l,_,u⟩ := m.rep_ok h
  have y := m.mob (m.rep t p) a l g
  rw [u] at y
  exact valid_move y

/-- Representative choice is consistent at the logical level: X is an
update congruence, even if an omniscient writer used different aliases. -/
theorem advance (h : m.live t p) (g : a<d) :
    let q := flip p (m.chooseMove t p a)
    m.live (t+1) q ∧ m.value (t+1) q=Xstep d k (m.value t p) a := by
  dsimp only
  obtain ⟨l,v,_⟩ := m.rep_ok h
  have y := (m.chosen h g).2
  have z : m.live (t+1) (flip p (m.chooseMove t p a)) :=
    ⟨a::m.rep t p,⟨l,g⟩,by rw [List.length_cons,v],y⟩
  obtain ⟨f,j,u⟩ := m.rep_ok z
  exact ⟨z,m.sep _ (a::m.rep t p) f ⟨l,g⟩ (by rw [j,List.length_cons,v]) (u.trans y.symm)⟩

theorem marked (h : m.live t p) : Marks (b+1) d (m.chooseMove t p) := by
  refine ⟨fun _ e => Nat.lt_succ_of_le (m.chosen h e).1,?_⟩
  intro i j ij e eq
  have l : i<d := by omega
  have y := (m.advance h l).2
  rw [eq,(m.advance h e).2] at y
  have := (letters m.size (m.value t p) 0 e l).1.mp y
  omega

def edge (t : Nat) (p : Reg b) (i : Nat) :=
  m.live t p ∧ ∃ a, a<d ∧ m.chooseMove t p a=i

def back (t : Nat) (p : Reg b) (i : Nat) :=
  m.edge t p i ∧ m.edge (t+1) (flip p i) i

def debt (t : Nat) (p : Reg b) (i : Nat) :=
  m.edge t p i ∧ ¬m.edge (t+1) (flip p i) i

theorem prev_digit (x : Nat) (s : Size r k d) (e : a<d) :
    Xstep d k x a / d % d=x%d := by
  have q := s.slots
  have p : d^(k-1)=d^(k-2)*d := by
    rw [←Nat.pow_succ,show (k-2).succ=k-1 by omega]
  rw [Xstep,Nat.mul_add_div (pos s),Nat.div_eq_of_lt e,Nat.add_zero,p,Nat.mod_mul_left_mod]

/-- If the reverse edge is used on the very next tick then the first letter
can be recovered from the old physical word at the *later* time t+2.
This does not identify a time-t label with its time-(t+2) decoding. -/
theorem back_index (h : m.back t p i) :
    i=m.chooseMove t p (m.value (t+2) p / d % d) := by
  obtain ⟨⟨a0,a,ha,rfl⟩,b0,c,hc,eq⟩ := h
  have u := (m.advance a0 ha).2
  have v := (m.advance b0 hc).2
  rw [eq,twice] at v
  rw [v,prev_digit _ m.size hc,u,(X_change m.size ha _).2]

theorem count_edge (t : Nat) (p : Reg b) :
    total (b+1) (fun i => hit (m.edge t p i))=d*hit (m.live t p) := by
  by_cases h : m.live t p
  · simp only [edge,h,true_and,hits trivial,Nat.mul_one]
    exact mark_sum (m.marked h)
  · rw [zero_hits (fun _ _ a => h a.1)]
    unfold hit
    rw [ite_eq_right h,Nat.mul_zero]

theorem count_back (t : Nat) (p : Reg b) :
    total (b+1) (fun i => hit (m.back t p i))≤1 := by
  apply one_hit
  intro i j _ _ hi hj
  exact (m.back_index hi).trans (m.back_index hj).symm

theorem debt_lower (t : Nat) (p : Reg b) :
    (d-1)*hit (m.live t p)≤total (b+1) (fun i => hit (m.debt t p i)) := by
  by_cases u : m.live t p
  · have part (i : Nat) :
        hit (m.edge t p i)=hit (m.back t p i)+hit (m.debt t p i) := by
      unfold back debt hit
      split <;> split <;> split <;> grind
    have z := m.count_edge t p
    rw [eq_sum (fun i _ => part i),sum_add,hits u,Nat.mul_one] at z
    rw [hits u,Nat.mul_one]
    have := m.count_back t p
    omega
  · have x : hit (m.live t p)=0 := by unfold hit; rw [ite_eq_right u]
    rw [x,Nat.mul_zero]; omega

theorem debt_upper (t : Nat) (p : Reg b) :
    total (b+1) (fun i => hit (m.debt t (flip p i) i)) + d*hit (m.live (t+1) p) ≤
      (b+1)*hit (m.live (t+1) p) := by
  have term (i : Nat) :
      hit (m.debt t (flip p i) i)+hit (m.edge (t+1) p i) ≤ hit (m.live (t+1) p) := by
    have l (x : m.debt t (flip p i) i) : m.live (t+1) p := by
      obtain ⟨h,a,ha,e⟩ := x.1
      have z := (m.advance h ha).1
      rw [e,twice] at z
      exact z
    have no (x : m.debt t (flip p i) i) : ¬m.edge (t+1) p i := by
      have e := x.2
      rwa [twice] at e
    have f (x : m.edge (t+1) p i) : m.live (t+1) p := x.1
    unfold hit
    split <;> split <;> split <;> grind
  have z := le_sum (n:=b+1) (fun i _ => term i)
  rw [sum_add,m.count_edge,sum_const] at z
  exact z

end Path
end Rolling

#print axioms Rolling.Path.rep_ok
#print axioms Rolling.Path.chosen
#print axioms Rolling.Path.advance
#print axioms Rolling.Path.marked
#print axioms Rolling.Path.prev_digit
#print axioms Rolling.Path.back_index
#print axioms Rolling.Path.count_edge
#print axioms Rolling.Path.count_back
#print axioms Rolling.Path.debt_lower
#print axioms Rolling.Path.debt_upper
