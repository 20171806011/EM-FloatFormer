import Grid

namespace PassiveGrid

inductive Letter where
  | A | B | L | H
  deriving DecidableEq

open Letter
abbrev Word := List Letter

/-- Histories newest first. The underlying P4 posterior is x. -/
def x : Word → Rat
  | [] => 1/2
  | A::_ => 0
  | B::_ => 1
  | L::w => x w/2
  | H::w => (1+x w)/2

/-- No causal restriction yet: even a whole-history recoder is included. -/
structure Forecast (q : Nat) where
  tag : Word → Nat
  cap : ∀ w, tag w < q
  out : Nat → Nat → Rat

variable {q m k N : Nat}

def say (p : Forecast q) (u : Word) := p.out u.length (p.tag u)

/-- Radial bound in posterior units, i.e. four times the probability error. -/
def Accurate (p : Forecast q) (r : Rat) :=
  ∀ w, say p w ≤ x w+r ∧ x w ≤ say p w+r

def Causal (p : Forecast q) :=
  ∀ (a : Letter) (u v : Word), u.length=v.length → p.tag u=p.tag v →
    p.tag (a::u)=p.tag (a::v)

def Tie (p : Forecast q) :=
  ∀ (u v : Word), u.length=v.length → x u=x v → say p u=say p v

def Global (p : Forecast q) :=
  ∀ (u v : Word), x u=x v → say p u=say p v

def history : Nat → Nat → Word
  | 0,i => if i=0 then [A] else [B]
  | n+1,i => if i≤2^n then L::history n i else H::history n (i-2^n)

theorem mesh (n i : Nat) (hi : i≤2^n) :
    (history n i).length=n+1 ∧ x (history n i)*((2^n:Nat):Rat)=(i:Rat) := by
  induction n generalizing i with
  | zero =>
    have h : i=0 ∨ i=1 := by simp at hi; omega
    rcases h with rfl|rfl <;> simp [history,x] <;> grind
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    rw [history,Nat.pow_succ,Rat.natCast_mul]
    split
    · rename_i h
      have e := ih i h
      simp only [List.length_cons,x]
      grind
    · rename_i h
      have e := ih (i-2^n) (by omega)
      have f : ((i-2^n:Nat):Rat) + ((2^n:Nat):Rat) = (i:Rat) := by
        rw [← Rat.natCast_add,Nat.sub_add_cancel (by omega : 2^n≤i)]
      simp only [List.length_cons,x]
      grind

theorem radius_nonneg (p : Forecast q) {r : Rat} (g : Accurate p r) : 0 ≤ r := by
  have := g []
  grind

theorem mesh_sep (p : Forecast q) {r : Rat} (g : Accurate p r) (n : Nat)
    (gap : 2*r*((2^n:Nat):Rat) < (k:Rat)) (i j : Nat) (sep : i+k≤j) (hj : j≤2^n) :
    p.out (n+1) (p.tag (history n i)) ≠ p.out (n+1) (p.tag (history n j)) := by
  intro eq
  have a := g (history n i)
  have b := g (history n j)
  obtain ⟨li,ei⟩ := mesh n i (by omega)
  obtain ⟨lj,ej⟩ := mesh n j hj
  unfold say at a b
  rw [li] at a
  rw [lj] at b
  have diff : x (history n j) ≤ x (history n i) + 2*r := by grind
  have mul := Rat.mul_le_mul_of_nonneg_right diff (Rat.natCast_nonneg (a:=2^n))
  have lt := Rat.natCast_le_natCast.mpr sep
  rw [Rat.natCast_add] at lt
  grind

/-- Existence of a finite dyadic witness for every strict inequality. -/
theorem pick (hm : 0<m) (r : Rat) (hr : 0≤r) (h : 2*(m:Rat)*r < 1) :
    ∃ n k : Nat, 0<k ∧ m*k<2^n ∧ 2*r*((2^n:Nat):Rat) < (k:Rat) := by
  let d := 1-2*(m:Rat)*r
  let t := (m:Rat)/d
  let n := (t.floor+1).toNat
  let k := (2^n-1)/m
  have dp : 0<d := by unfold d; grind
  have p := Nat.lt_two_pow_self (n:=n)
  have a : t.floor < ((2^n:Nat):Int) := by
    have b : t.floor < (n:Int) := by dsimp [n]; omega
    omega
  have ar : t < ((2^n:Nat):Rat) := Rat.floor_lt_iff.mp a
  have big := (Rat.div_lt_iff dp).mp ar
  have k1 : m*k ≤ 2^n-1 := Nat.mul_div_le _ _
  have k2 : 2^n-1 < m*(k+1) := by
    exact Nat.lt_mul_div_succ _ hm
  rw [Nat.mul_add,Nat.mul_one] at k2
  have est := Rat.natCast_le_natCast.mpr (show 2^n≤m*k+m by omega)
  rw [Rat.natCast_add,Rat.natCast_mul] at est
  have mp : 0 < (m:Rat) := Rat.natCast_pos.mpr hm
  have close : 2*r*((2^n:Nat):Rat) < (k:Rat) := by
    apply (Rat.mul_lt_mul_left mp).mp
    unfold d at big
    grind
  have rp : 0 ≤ 2*r*((2^n:Nat):Rat) :=
    Rat.mul_nonneg (by grind) Rat.natCast_nonneg
  have kp : 0 < (k:Rat) := by grind
  exact ⟨n,k,Rat.natCast_pos.mp kp,by omega,close⟩

theorem offline_lb (p : Forecast q) {r : Rat} (g : Accurate p r) :
    1 ≤ 2*(q:Rat)*r := by
  have hq := p.cap []
  by_cases h : 2*(q:Rat)*r < 1
  · obtain ⟨n,k,_,mk,gap⟩ := pick (m:=q) (by omega) r (radius_nonneg p g) h
    exfalso
    apply baseline (f:=fun i => p.tag (history n i)) (N:=2^n) (q:=q) (k:=k)
      (fun _ _ => p.cap _) _ (by omega)
    intro i j sep hj eq
    exact mesh_sep p g n gap i j sep hj (congrArg (p.out (n+1)) eq)
  · grind

def Middle (p : Forecast q) (n : Nat) :=
  say p (L::history n (2^n)) = say p (H::history n 0)

theorem tie_middle (p : Forecast q) (t : Tie p) (n : Nat) : Middle p n := by
  apply t
  · simp [(mesh n _ (Nat.le_refl _)).1,(mesh n 0 (Nat.zero_le _)).1]
  · have a := (mesh n _ (Nat.le_refl _)).2
    have b := (mesh n 0 (Nat.zero_le _)).2
    have d : 0 < ((2^n:Nat):Rat) := Rat.natCast_pos.mpr (by have := Nat.lt_two_pow_self (n:=n); omega)
    have h : x (history n (2^n)) = 1 := by
      apply Rat.le_antisymm
      · apply Rat.le_of_mul_le_mul_right _ d; grind
      · apply Rat.le_of_mul_le_mul_right _ d; grind
    have l : x (history n 0) = 0 := by
      apply Rat.le_antisymm
      · apply Rat.le_of_mul_le_mul_right _ d; grind
      · apply Rat.le_of_mul_le_mul_right _ d; grind
    simp only [x,h,l]
    grind

theorem before_after (p : Forecast q) (c : Causal p) {r : Rat} (g : Accurate p r)
    (n : Nat) (gap : 2*r*((2^n:Nat):Rat) < (k:Rat)) (mid : Middle p n) :
    Nonempty (Layer Rat q (2^n) k) := by
  let child := fun i => p.tag (history (n+1) i)
  let post := fun i => p.out (n+2) (child i)
  have branch (a : Letter) {i j : Nat} (hi : i≤2^n) (hj : j≤2^n)
      (eq : p.tag (history n i)=p.tag (history n j)) :
      say p (a::history n i) = say p (a::history n j) := by
    have l := (mesh n i hi).1.trans (mesh n j hj).1.symm
    unfold say
    rw [c a _ _ l eq, List.length_cons,List.length_cons,l]
  have left' (i : Nat) (hi : i≤2^n) : post i=say p (L::history n i) := by
    simp only [post,child,say,history,ite_eq_left hi,List.length_cons,(mesh n i hi).1]
  have right' (i : Nat) (hi : i≤2^n) : post (2^n+i)=say p (H::history n i) := by
    by_cases h : i=0
    · subst i
      rw [Nat.add_zero,left' _ (Nat.le_refl _)]
      exact mid
    · have gt : ¬ 2^n+i≤2^n := by omega
      simp only [post,child,say,history,ite_eq_right gt,Nat.add_sub_cancel_left,
        List.length_cons,(mesh n i hi).1]
  refine ⟨⟨fun i => p.tag (history n i), child, p.out (n+2), fun _ _ => p.cap _,
    fun _ _ => p.cap _, ?_, ?_, ?_, ?_⟩⟩
  · intro i j sep hj eq
    exact mesh_sep p g n gap i j sep hj (congrArg (p.out (n+1)) eq)
  · intro i j sep hj
    have gap' : 2*r*((2^(n+1):Nat):Rat) < ((2*k:Nat):Rat) := by
      rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_mul]
      grind
    exact mesh_sep p g (n+1) gap' i j sep (by rw [Nat.pow_succ,Nat.mul_comm]; exact hj)
  · intro i j hi hj eq
    exact (left' i hi).trans ((branch L hi hj eq).trans (left' j hj).symm)
  · intro i j hi hj eq
    exact (right' i hi).trans ((branch H hi hj eq).trans (right' j hj).symm)

theorem even_lb {h : Nat} (hh : 1≤h) (p : Forecast (2*h+1+1))
    (c : Causal p) {r : Rat} (g : Accurate p r) (t : ∀ n, Middle p n) :
    1 ≤ 2*((2*h+1:Nat):Rat)*r := by
  by_cases b : 2*((2*h+1:Nat):Rat)*r < 1
  · obtain ⟨n,k,hk,hN,gap⟩ := pick (m:=2*h+1) (by omega) r (radius_nonneg p g) b
    obtain ⟨s⟩ := before_after p c g n gap (t n)
    exact False.elim (no_layer hh hk hN s)
  · grind

end PassiveGrid

#print axioms PassiveGrid.mesh
#print axioms PassiveGrid.radius_nonneg
#print axioms PassiveGrid.mesh_sep
#print axioms PassiveGrid.pick
#print axioms PassiveGrid.offline_lb
#print axioms PassiveGrid.tie_middle
#print axioms PassiveGrid.before_after
#print axioms PassiveGrid.even_lb
