import Tape
namespace Beacon
open Rolling

variable {A : Rule} {d n b q : Nat} {e : Rat}

def Causal {α : Type} (d : Nat) (tag : Word → α) :=
  ∀ u v i, Legal d u → Legal d v → i<d → u.length=v.length →
    tag u=tag v → tag (i::u)=tag (i::v)

def Pass {α : Type} (d : Nat) (A : Rule) (e : Rat) (tag : Word → α)
    (out : Nat → α → Rat) :=
  ∀ u, Legal d u →
    out u.length (tag u)≤forecast (track A u)+e ∧
    forecast (track A u)≤out u.length (tag u)+e

def Admissible (d : Nat) (enc : Encoder b) :=
  ∀ u i, Legal d u → i<d → enc u.length (run enc u) i≤b

def Works (d : Nat) (A : Rule) (e : Rat) (b : Nat) :=
  ∃ (enc : Encoder b) (out : Nat → Reg b → Rat), Admissible d enc ∧ Pass d A e (run enc) out

def Names (d : Nat) (A : Rule) (e : Rat) (q : Nat) :=
  ∃ (tag : Word → Nat) (step : Nat → Nat → Nat → Nat) (out : Nat → Nat → Rat),
    (∀ w, Legal d w → tag w<q) ∧
    (∀ w i, Legal d w → i<d → tag (i::w)=step w.length (tag w) i) ∧ Pass d A e tag out

theorem synchronized (d : Nat) (enc : Encoder b) : Causal d (run enc) := by
  intro u v i _ _ _ l z
  rw [run,run,l,z]

theorem present {x y : Nat} {p : Rat} (h : e<1/8)
    (a : p≤forecast x+e ∧ forecast x≤p+e)
    (c : p≤forecast y+e ∧ forecast y≤p+e) : x.testBit 0=y.testBit 0 := by
  unfold forecast at *
  cases hx : x.testBit 0 <;> cases hy : y.testBit 0 <;> rw [hx] at a <;> rw [hy] at c <;> simp_all <;> grind

theorem matching_prefix {α : Type} {tag : Word → α} {out : Nat → α → Rat}
    (h : e<1/8) (p : 0<d) (c : Causal d tag) (a : Pass d A e tag out)
    {u v : Word} (x : Legal d u) (y : Legal d v) (l : u.length=v.length) (z : tag u=tag v)
    (t : Nat) : Agree d A t (track A u) (track A v) := by
  induction t generalizing u v with
  | zero => trivial
  | succ t ih =>
    have w := a u x
    rw [l,z] at w
    exact ⟨present h w (a v y),0,p,ih (u:=0::u) (v:=0::v) ⟨x,p⟩ ⟨y,p⟩
      (by simp [l]) (c u v 0 x y p l z)⟩

theorem identify {α : Type} {tag : Word → α} {out : Nat → α → Rat}
    (h : e<1/8) (p : 0<d) (scan : Scans d A n)
    (bound : ∀ w, Legal d w → track A w<2^n) (c : Causal d tag) (a : Pass d A e tag out) :
    Separates d (track A) tag :=
  fun u v x y l z => scan _ _ (bound u x) (bound v y) (matching_prefix h p c a x y l z n)

theorem untag {α : Type} {tag : Word → α} {F : Word → Nat}
    (s : Separates d F tag) :
    ∃ dec : Nat → α → Nat, ∀ w, Legal d w → dec w.length (tag w)=F w := by
  classical
  let ok := fun (t : Nat) (z : α) (w : Word) => Legal d w ∧ w.length=t ∧ tag w=z
  refine ⟨fun t z => if h : ∃ w, ok t z w then F (Classical.choose h) else 0,?_⟩
  intro w h
  have ex : ∃ v, ok w.length (tag w) v := ⟨w,h,rfl,rfl⟩
  dsimp only
  rw [dite_eq_left ex]
  obtain ⟨p,q,r⟩ := Classical.choose_spec ex
  exact s _ w p h q r

theorem logical (p : 0<d) (scan : Scans d A n) (bound : ∀ w, Legal d w → track A w<2^n)
    (lo : 0≤e) (hi : e<1/8) (b : Nat) :
    Works d A e b ↔ Realize d (track A) b := by
  constructor
  · rintro ⟨enc,out,m,a⟩
    obtain ⟨dec,h⟩ := untag (identify hi p scan bound (synchronized d enc) a)
    exact ⟨enc,dec,m,h⟩
  · rintro ⟨enc,dec,m,h⟩
    refine ⟨enc,fun t z => forecast (dec t z),m,?_⟩
    intro w l
    dsimp only
    rw [h w l]
    grind

theorem logical_names (p : 0<d) (scan : Scans d A n) (bound : ∀ w, Legal d w → track A w<2^n)
    (reach : Reaches d (2^n) n (track A)) (lo : 0≤e) (hi : e<1/8) (q : Nat) :
    Names d A e q ↔ 2^n≤q := by
  constructor
  · rintro ⟨tag,step,out,b,m,a⟩
    have c : Causal d tag := by
      intro u v i x y e l z
      rw [m u i x e,m v i y e,l,z]
    have sep := identify hi p scan bound c a
    apply count (f:=fun i => tag (exampleWord reach i))
    refine ⟨fun i h => b _ (ex_spec reach h).1,?_⟩
    intro i j h hj eq
    obtain ⟨u,f,g⟩ := ex_spec reach (show i<2^n by omega)
    obtain ⟨v,w,z⟩ := ex_spec reach hj
    have := sep _ _ u v (f.trans w.symm) eq
    omega
  · intro h
    refine ⟨track A,fun _ => A,fun _ => forecast,fun w l => Nat.lt_of_lt_of_le (bound w l) h,
      fun _ _ _ _ => rfl,?_⟩
    intro u _
    grind

theorem below_resolution (h : 1/8≤e) (d : Nat) (A : Rule) : Works d A e 0 ∧ Names d A e 1 := by
  have near (x : Nat) : 1/4≤forecast x+e ∧ forecast x≤1/4+e := by unfold forecast;split <;> grind
  exact ⟨⟨fun _ _ _ => 0,fun _ _ => 1/4,fun _ _ _ _ => Nat.le_refl _,fun u _ => near (track A u)⟩,
    ⟨fun _ => 0,fun _ _ _ => 0,fun _ _ => 1/4,fun _ _ => Nat.zero_lt_one,fun _ _ _ _ => rfl,
       fun u _ => near (track A u)⟩⟩

end Beacon

#print axioms Beacon.synchronized
#print axioms Beacon.present
#print axioms Beacon.matching_prefix
#print axioms Beacon.identify
#print axioms Beacon.untag
#print axioms Beacon.logical
#print axioms Beacon.logical_names
#print axioms Beacon.below_resolution
