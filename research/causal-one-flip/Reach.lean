import Banks
namespace FlipBudget

variable {d z n q : Nat} {F : Word → Nat}

theorem times_four (s : Size d) : d%4=0 := by
  have := s.big
  obtain ⟨r,e⟩ := s.power
  cases r with
  | zero => simp at e; omega
  | succ r =>
    cases r with
    | zero => simp at e; omega
    | succ j => rw [Nat.pow_succ,Nat.pow_succ] at e; omega

theorem xor8 (u v : Nat) (e : v<8) : 8*u ^^^ v=8*u+v := by
  have a : (8*u ^^^ v)/8= (8*u)/8 ^^^ v/8 := Nat.xor_div_two_pow (n:=3)
  have b : (8*u ^^^ v)%8= (8*u)%8 ^^^ v%8 := Nat.xor_mod_two_pow (n:=3)
  rw [show v/8=0 by omega,Nat.xor_zero] at a
  rw [show (8*u)%8=0 by omega,Nat.zero_xor] at b
  omega

theorem twice8 (u v : Nat) : 8*u ^^^ 8*v=8*(u ^^^ v) := by
  have a : (8*u ^^^ 8*v)/8= (8*u)/8 ^^^ (8*v)/8 := Nat.xor_div_two_pow (n:=3)
  have b : (8*u ^^^ 8*v)%8= (8*u)%8 ^^^ (8*v)%8 := Nat.xor_mod_two_pow (n:=3)
  rw [show (8*v)/8=v by omega, show (8*u)/8=u by omega] at a
  rw [show (8*u)%8=0 by omega,Nat.zero_xor] at b
  omega

theorem xor_odd (u : Nat) (h : u%2=1) : (u-1) ^^^ 1=u := by
  have a : ((u-1) ^^^ 1)/2= (u-1)/2 ^^^ 1/2 := Nat.xor_div_two
  have b : ((u-1) ^^^ 1)%2= (u-1)%2 ^^^ 1%2 := Nat.xor_mod_two_pow (n:=1)
  rw [show 1/2=0 by rfl,Nat.xor_zero] at a
  rw [show (u-1)%2=0 by omega,Nat.zero_xor] at b
  omega

theorem even_dir (u : Nat) (hu : 1≤u) : dir (2*u+2)=8*u := by
  unfold dir
  repeat' first | split | omega

theorem high_witness (s : Size d) {u : Nat} (h : u<d/2) :
    ∃ a b, a<d ∧ b<d ∧ dir a ^^^ dir b=8*u := by
  have t := times_four s
  have big := s.big
  by_cases e : u=0
  · exact ⟨0,0,by omega,by omega,by rw [e]; rfl⟩
  by_cases g : u+1<d/2
  · exact ⟨2*u+2,0,by omega,by omega,by rw [even_dir u (by omega),dir_zero,Nat.xor_zero]⟩
  · refine ⟨2*(u-1)+2,4,by omega,by omega,?_⟩
    rw [even_dir (u-1) (by omega), show dir 4=8*1 by rfl,twice8,xor_odd u (by omega)]

theorem low_witness {v : Nat} (e : v<8) :
    ∃ i j k, i<4 ∧ j<4 ∧ k<4 ∧ dir i ^^^ dir j ^^^ dir k=v := by
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,0,by decide⟩
  · exact ⟨1,0,0,by decide⟩
  · exact ⟨0,2,0,by decide⟩
  · exact ⟨1,2,0,by decide⟩
  · exact ⟨0,0,3,by decide⟩
  · exact ⟨1,0,3,by decide⟩
  · exact ⟨0,2,3,by decide⟩
  · exact ⟨1,2,3,by decide⟩

theorem shuffle (i a j b k : Nat) :
    i ^^^ a ^^^ j ^^^ b ^^^ k=(a ^^^ b) ^^^ (i ^^^ j ^^^ k) := by
  rw [Nat.xor_comm i a,Nat.xor_assoc a i j,Nat.xor_assoc a (i ^^^ j) b,
     Nat.xor_comm (i ^^^ j) b,← Nat.xor_assoc a b (i ^^^ j),Nat.xor_assoc (a ^^^ b)]

def Reaches (d : Nat) (F : Word → Nat) :=
  ∀ z, z<4*d → ∃ w : Word, Legal d w ∧ w.length=5 ∧ F w=z

theorem reaches_X (s : Size d) : Reaches d X := by
  intro z h
  have := s.big
  refine ⟨[z%4,z/4,0,0,0],?_,rfl,?_⟩
  · simp [Legal]; omega
  · simp [X,Xstep]; omega

theorem reaches_Y (s : Size d) : Reaches d Y := by
  intro z h
  have even := times_four s
  have := s.big
  obtain ⟨i,j,k,bi,bj,bk,lo⟩ := low_witness (v:=z%8) (by omega)
  obtain ⟨a,b,ba,bb,hi⟩ := high_witness s (u:=z/8) (by omega)
  refine ⟨[k,b,j,a,i],?_,rfl,?_⟩
  · simp [Legal]; omega
  · simp [Y,Ystep,select,Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bj,Nat.mod_eq_of_lt bk]
    rw [shuffle,hi,lo,xor8 (z/8) (z%8) (by omega)]
    omega

/-- An unrestricted state is just a natural label in [0,q). Initial state
is fixed, and clocked transition and report maps are causal. -/
def Labels (d : Nat) (F : Word → Nat) (q : Nat) :=
  ∃ (tag : Word → Nat) (step : Nat → Nat → Nat → Nat) (dec : Nat → Nat → Nat),
    (∀ w, Legal d w → tag w<q ∧ dec w.length (tag w)=F w) ∧
    (∀ w i, Legal d w → i<d → tag (i::w)=step w.length (tag w) i)

theorem abstract_min (f : Reaches d F) (tag : Word → Nat)
    (bd : ∀ w, Legal d w → tag w<q) (sep : Separates d F tag) : 4*d≤q := by
  classical
  let word (j : Nat) : Word := if e : j<4*d then Classical.choose (f j e) else []
  have ok (j : Nat) (e : j<4*d) : Legal d (word j) ∧ (word j).length=5 ∧ F (word j)=j := by
    unfold word
    rw [dite_eq_left e]
    exact Classical.choose_spec (f j e)
  apply count (f:=fun i => tag (word i))
  refine ⟨fun i hi => bd _ (ok i hi).1,?_⟩
  intro i j e hj eq
  obtain ⟨a,b,c⟩ := ok i (by omega)
  obtain ⟨r,t,u⟩ := ok j hj
  have := sep _ _ a r (b.trans t.symm) eq
  omega

theorem label_bound (f : Reaches d F) (h : Labels d F q) : 4*d≤q := by
  obtain ⟨tag,step,dec,g,_⟩ := h
  apply abstract_min f tag (fun w h => (g w h).1)
  intro u v a b l eq
  rw [← (g u a).2,← (g v b).2,l,eq]

theorem labels_exact (s : Size d) (q : Nat) :
    (Labels d X q ↔ 4*d≤q) ∧ (Labels d Y q ↔ 4*d≤q) := by
  constructor
  · refine ⟨label_bound (reaches_X s),fun h => ⟨X,Xstep,fun _ => id,?_,?_⟩⟩
    · exact fun w g => ⟨Nat.lt_of_lt_of_le (x_bound s g) h,rfl⟩
    · exact fun _ _ _ _ => rfl
  · refine ⟨label_bound (reaches_Y s),fun h => ⟨Y,Ystep,fun _ => id,?_,?_⟩⟩
    · exact fun w g => ⟨Nat.lt_of_lt_of_le (y_bound s g) h,rfl⟩
    · exact fun _ _ _ _ => rfl

end FlipBudget

#print axioms FlipBudget.times_four
#print axioms FlipBudget.xor8
#print axioms FlipBudget.twice8
#print axioms FlipBudget.xor_odd
#print axioms FlipBudget.even_dir
#print axioms FlipBudget.high_witness
#print axioms FlipBudget.low_witness
#print axioms FlipBudget.shuffle
#print axioms FlipBudget.reaches_X
#print axioms FlipBudget.reaches_Y
#print axioms FlipBudget.abstract_min
#print axioms FlipBudget.label_bound
#print axioms FlipBudget.labels_exact
