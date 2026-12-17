import Canonical

namespace PassiveGrid.Rigidity
open Letter

variable {h n k N q : Nat} {r : Rat}

/-- Accuracy from the parent time n+1 onwards, not stationary behavior. -/
def After (p : Forecast q) (r : Rat) (n : Nat) :=
  ∀ w : Word, n+1≤w.length → say p w ≤ x w+r ∧ x w ≤ say p w+r

theorem After.later {p : Forecast q} (g : After p r n) : After p r (n+1) :=
  fun w hw => g w (by omega)

structure Fine (h n k : Nat) (r : Rat) : Prop where
  pos : 0<k
  fit : (2*h+1)*k<2^n
  gap : 2*r*((2^n:Nat):Rat)<(k:Rat)

theorem Fine.step (w : Fine h n k r) : Fine h (n+1) (2*k) r := by
  obtain ⟨a,b,c⟩ := w
  constructor
  · omega
  · rw [Nat.mul_left_comm,Nat.pow_succ]; omega
  · rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_mul]
    grind

theorem fine_exists (hr : 0≤r) (bound : 2*((2*h+1:Nat):Rat)*r<1) :
    ∃ n k, Fine h n k r := by
  obtain ⟨u,v,a,b,c⟩ := pick (m:=2*h+1) (by omega) r hr bound
  exact ⟨u,v,a,b,c⟩

theorem far {p : Forecast q} (g : After p r n) {t i j d : Nat}
    (gap : 2*r*(d:Rat)<(k:Rat)) {u v : Word} (hu : u.length=t)
    (hv : v.length=t) (hb : n+1≤t)
    (xu : x u*(d:Rat)=(i:Rat)) (xv : x v*(d:Rat)=(j:Rat))
    (sp : i+k≤j) : p.tag u≠p.tag v := by
  intro e
  have a := g u (by omega)
  have b := g v (by omega)
  have eq : say p u=say p v := by unfold say; rw [hu,hv,e]
  have diff : x v ≤ x u + 2*r := by grind
  have mul := Rat.mul_le_mul_of_nonneg_right diff (Rat.natCast_nonneg (a:=d))
  have lt := Rat.natCast_le_natCast.mpr sp
  rw [Rat.natCast_add] at lt
  grind

theorem lo_mesh (n i : Nat) (hi : i≤2^n) :
    (L::history n i).length=n+1+1 ∧
    x (L::history n i)*((2^(n+1):Nat):Rat)=(i:Rat) := by
  obtain ⟨l,xl⟩ := mesh n i hi
  simp only [List.length_cons,l,true_and,x,Nat.pow_succ,Rat.natCast_mul]
  grind

theorem hi_mesh (n i : Nat) (hi : i≤2^n) :
    (H::history n i).length=n+1+1 ∧
    x (H::history n i)*((2^(n+1):Nat):Rat)=((2^n+i:Nat):Rat) := by
  obtain ⟨l,xl⟩ := mesh n i hi
  simp only [List.length_cons,l,true_and,x,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_add]
  grind

variable {p : Forecast (2*h+1+1)}

def frame (p : Forecast (2*h+1+1)) (g : After p r n) (c : Causal p)
    (w : Fine h n k r) : Split (2*h+1+1) (2^n) k where
  old i := p.tag (history n i)
  lo i := p.tag (L::history n i)
  hi i := p.tag (H::history n i)
  pc _ _ := p.cap _
  lc _ _ := p.cap _
  hc _ _ := p.cap _
  ps i j s b :=
    far g w.gap (mesh n i (by omega)).1 (mesh n j b).1 (by omega)
      (mesh n i (by omega)).2 (mesh n j b).2 s
  ls i j s b :=
    far g w.step.gap (lo_mesh n i (by omega)).1 (lo_mesh n j b).1 (by omega)
      (lo_mesh n i (by omega)).2 (lo_mesh n j b).2 s
  hs i j s b :=
    far g w.step.gap (hi_mesh n i (by omega)).1 (hi_mesh n j b).1 (by omega)
      (hi_mesh n i (by omega)).2 (hi_mesh n j b).2 (by omega)
  cross i j a b s :=
    far g w.step.gap (lo_mesh n i a).1 (hi_mesh n j b).1 (by omega)
      (lo_mesh n i a).2 (hi_mesh n j b).2 s
  left i j a b := c L _ _ ((mesh n i a).1.trans (mesh n j b).1.symm)
  right i j a b := c H _ _ ((mesh n i a).1.trans (mesh n j b).1.symm)

def advance (a : Chain (2*h+1) (2^n) k) : Chain (2*h+1) (2^(n+1)) (2*k) where
  atI := (next a).atI
  first := (next a).first
  last := by rw [(next a).last,Nat.pow_succ]; omega
  sep := (next a).sep

def rank (p : Forecast (2*h+1+1)) (n : Nat) (a : Chain (2*h+1) (2^n) k)
    (i : Nat) := p.tag (history n (a.atI i))

theorem rank_ordered (g : After p r n) (c : Causal p) (w : Fine h n k r)
    (a : Chain (2*h+1) (2^n) k) :
    Marks (2*h+1+1) (2*h+1+1) (rank p n a) :=
  ordered_marks (frame p g c w) a

theorem rank_L (p : Forecast (2*h+1+1)) (a : Chain (2*h+1) (2^n) k)
    (i : Nat) (b : i≤h) :
    rank p (n+1) (advance a) i = p.tag (L::history n (a.atI (2*i))) := by
  have v := a.bound (2*i) (by omega)
  unfold rank
  simp only [advance,next,ite_eq_left b,history,ite_eq_left v]

theorem rank_H (hk : 0<k) (p : Forecast (2*h+1+1)) (a : Chain (2*h+1) (2^n) k)
    (i : Nat) (b : i≤h) :
    rank p (n+1) (advance a) (h+1+i) = p.tag (H::history n (a.atI (2*i+1))) := by
  have v : 0<a.atI (2*i+1) := by
    have := a.sep 0 (2*i+1) (by omega) (by omega)
    omega
  unfold rank
  simp only [advance,next,ite_eq_right (show ¬ h+1+i≤h by omega),
    show h+1+i-(h+1)=i by omega,history,
    ite_eq_right (show ¬2^n+a.atI (2*i+1)≤2^n by omega),Nat.add_sub_cancel_left]

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.After.later
#print axioms PassiveGrid.Rigidity.Fine.step
#print axioms PassiveGrid.Rigidity.fine_exists
#print axioms PassiveGrid.Rigidity.far
#print axioms PassiveGrid.Rigidity.lo_mesh
#print axioms PassiveGrid.Rigidity.hi_mesh
#print axioms PassiveGrid.Rigidity.rank_ordered
#print axioms PassiveGrid.Rigidity.rank_L
#print axioms PassiveGrid.Rigidity.rank_H
