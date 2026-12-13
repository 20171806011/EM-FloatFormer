import Reach
namespace Rolling

variable {r k d b n Q q : Nat} {F : Word → Nat} {e : Rat}

def Separates {α : Type} (d : Nat) (F : Word → Nat) (tag : Word → α) :=
  ∀ u v, Legal d u → Legal d v → u.length=v.length → tag u=tag v → F u=F v

/-- A relaxed converse even lets the writer know all earlier observations. -/
def Weak (d : Nat) (F : Word → Nat) (b : Nat) :=
  ∃ tag : Word → Reg b, Separates d F tag ∧
    ∀ w i, Legal d w → i<d → Sparse (tag w) (tag (i::w))

abbrev Encoder (b : Nat) := Nat → Reg b → Nat → Nat

def run (enc : Encoder b) : Word → Reg b
  | [] => initial b
  | i::w => flip (run enc w) (enc w.length (run enc w) i)

def Realize (d : Nat) (F : Word → Nat) (b : Nat) :=
  ∃ (enc : Encoder b) (dec : Nat → Reg b → Nat),
    (∀ u i, Legal d u → i<d → enc u.length (run enc u) i≤b) ∧
    (∀ u, Legal d u → dec u.length (run enc u)=F u)

def Accurate {α : Type} (d Q : Nat) (F : Word → Nat) (tag : Word → α)
    (out : Nat → α → Rat) (e : Rat) :=
  ∀ u, Legal d u →
    out u.length (tag u)≤((2*Q+F u:Nat):Rat)+e ∧
    ((2*Q+F u:Nat):Rat)≤out u.length (tag u)+e

def Physical (d Q : Nat) (F : Word → Nat) (e : Rat) (b : Nat) :=
  ∃ (tag : Word → Reg b) (enc : Encoder b) (out : Nat → Reg b → Rat),
    (∀ u i, Legal d u → i<d → enc u.length (tag u) i≤b ∧
      tag (i::u)=flip (tag u) (enc u.length (tag u) i)) ∧ Accurate d Q F tag out e

def Abstract (d Q : Nat) (F : Word → Nat) (e : Rat) (q : Nat) :=
  ∃ (tag : Word → Nat) (step : Nat → Nat → Nat → Nat) (out : Nat → Nat → Rat),
    (∀ w, Legal d w → tag w<q) ∧
    (∀ w i, Legal d w → i<d → tag (i::w)=step w.length (tag w) i) ∧ Accurate d Q F tag out e

theorem reduce_error {α : Type} {tag : Word → α} {out : Nat → α → Rat}
    (a : Accurate d Q F tag out e) (small : e<1/2) : Separates d F tag := by
  intro u v hu hv l eq
  have x := a u hu
  have y := a v hv
  rw [l,eq] at x
  have ab : (2*Q+F u:Nat)<2*Q+F v+1 := by
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_add (2*Q+F v) 1]
    grind
  have ba : (2*Q+F v:Nat)<2*Q+F u+1 := by
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_add (2*Q+F u) 1]
    grind
  omega

theorem scaled {α : Type} {tag : Word → α} {dec : Nat → α → Nat}
    (h : 0≤e) (eq : ∀ u, Legal d u → dec u.length (tag u)=F u) :
    Accurate d Q F tag (fun t p => ((2*Q+dec t p:Nat):Rat)) e := by
  intro u hu
  simp only [eq u hu]
  grind

theorem exact_ok (h : 0≤e) (a : Realize d F b) : Physical d Q F e b := by
  obtain ⟨enc,dec,mob,eq⟩ := a
  exact ⟨run enc,enc,_,fun u i x y => ⟨mob u i x y,rfl⟩,scaled h eq⟩

theorem weak (h : e<1/2) (a : Physical d Q F e b) : Weak d F b := by
  obtain ⟨tag,enc,out,mob,acc⟩ := a
  exact ⟨tag,reduce_error acc h,fun u i x y => (hamming _ _).mp ⟨_,mob u i x y⟩⟩

theorem abstract_lower (reach : Reaches d Q n F) (h : e<1/2)
    (a : Abstract d Q F e q) : Q≤q := by
  obtain ⟨tag,step,out,bd,_,acc⟩ := a
  have sep := reduce_error acc h
  apply count (f:=fun i => tag (exampleWord reach i))
  refine ⟨fun i hi => bd _ (ex_spec reach hi).1,?_⟩
  intro i j e hj eq
  obtain ⟨a,b,c⟩ := ex_spec reach (show i<Q by omega)
  obtain ⟨r,t,u⟩ := ex_spec reach hj
  have := sep _ _ a r (b.trans t.symm) eq
  omega

theorem abstract_both (s : Size r k d) (h : 0≤e) (a : e<1/2) (q : Nat) :
    (Abstract d (d^k) (X d k) e q ↔ d^k≤q) ∧ (Abstract d (d^k) (Y r k) e q ↔ d^k≤q) := by
  obtain ⟨_,x,y⟩ := two_times s
  constructor
  · refine ⟨abstract_lower x a,fun u => ⟨X d k,fun _ => Xstep d k,fun _ p => ((2*d^k+p:Nat):Rat),?_,?_,?_⟩⟩
    · exact fun w g => Nat.lt_of_lt_of_le (X_bound s g) u
    · exact fun _ _ _ _ => rfl
    · exact scaled (dec:=fun _ => id) h (fun _ _ => rfl)
  · refine ⟨abstract_lower y a,fun u => ⟨Y r k,fun _ => Ystep r k,fun _ p => ((2*d^k+p:Nat):Rat),?_,?_,?_⟩⟩
    · exact fun w g => Nat.lt_of_lt_of_le (Y_bound s g) u
    · exact fun _ _ _ _ => rfl
    · exact scaled (dec:=fun _ => id) h (fun _ _ => rfl)

end Rolling

#print axioms Rolling.reduce_error
#print axioms Rolling.scaled
#print axioms Rolling.exact_ok
#print axioms Rolling.weak
#print axioms Rolling.abstract_lower
#print axioms Rolling.abstract_both
