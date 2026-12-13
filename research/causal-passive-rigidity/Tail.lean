import Joint

namespace PassiveGrid.Rigidity
open Letter

variable {h n t : Nat} {r : Rat} {p : Forecast (2*h+1+1)}

structure Scale (h n : Nat) (r : Rat) where
  k : Nat
  w : Fine h n k r
  a : Chain (2*h+1) (2^n) k

def Scale.raise (s : Scale h n r) : Scale h (n+1) r :=
  ⟨2*s.k,s.w.step,advance s.a⟩

def Scale.run (s : Scale h n r) : (d : Nat) → Scale h (n+d) r
  | 0 => s
  | d+1 => (s.run d).raise

/-- A single coherent sequence of renamings for the entire tail. Both
the original updates and the original decoder may use a public clock. -/
def Tail (p : Forecast (2*h+1+1)) (n : Nat) (key : Nat → Nat → Nat) :=
  ∀ d : Nat, Marks (2*h+1+1) (2*h+1+1) (key d) ∧
    ∀ u : Word, u.length=n+d+1 → ∃ j, j≤2*h+1 ∧ p.tag u=key d j ∧
    (∀ i, i≤2*h+1 → p.tag u=key d i → i=j) ∧
    p.tag (A::u)=key (d+1) 0 ∧
    p.tag (B::u)=key (d+1) (2*h+1) ∧
    p.tag (L::u)=key (d+1) (j/2) ∧
    p.tag (H::u)=key (d+1) (h+1+j/2)

theorem coherent_tail (hh : 1≤h) (g : After p r t) (c : Causal p)
    (u : 0≤r) (b : 2*((2*h+1:Nat):Rat)*r<1) :
    ∃ n, t≤n ∧ ∃ key, Tail p n key := by
  obtain ⟨n,k,w⟩ := fine_exists (h:=h) u b
  let seed : Scale h n r := ⟨k,w,grid w.fit (by omega)⟩
  let s := seed.run t
  let key (d : Nat) := rank (h:=h) p (n+t+d) (s.run d).a
  refine ⟨n+t,by omega,key,?_⟩
  intro d
  have g' : After p r (n+t+d) := fun x l => g x (by omega)
  exact ⟨rank_ordered g' c (s.run d).w (s.run d).a,fun v l =>
    force_table hh g' c (s.run d).w (s.run d).a v l⟩

/-- A boundary counterexample for the abstract finite lemma at 3k=N.
N=3 is not a dyadic filter mesh. -/
def edge : Split 4 3 1 where
  old i := i
  lo i := i/2
  hi i := (3+i)/2
  pc i h := by omega
  lc i h := by omega
  hc i h := by omega
  ps i j a b := by omega
  ls i j a b := by omega
  hs i j a b := by omega
  cross i j a b c := by omega
  left i j a b e := by omega
  right i j a b e := by omega

theorem strict_needed : edge.hi 0 ≠ edge.hi 1 := by decide

/-- A genuinely non-stationary first move, then the exact stationary
four-bin update. It cannot be repaired at the first move by renaming. -/
def initStep : Letter → Nat
  | A | L => 0
  | B | H => 3

def earlyTag : Word → Nat
  | [] => 2
  | a::w => if w.length=0 then initStep a else nextBin 4 a (earlyTag w)

theorem early_cap (w : Word) : earlyTag w < 4 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> simp only [earlyTag,initStep,nextBin] <;> split <;> omega

theorem early_band (w : Word) : Band (earlyTag w) ((4:Rat)*x w) := by
  induction w with
  | nil => simp [earlyTag,x,Band]; grind
  | cons a w ih =>
    by_cases b : w.length=0
    · have e : w=[] := List.length_eq_zero_iff.mp b
      subst w
      cases a <;> simp [earlyTag,initStep,x,Band] <;> grind
    · unfold Band at ih
      cases a with
      | A => simp only [earlyTag,ite_eq_right b,nextBin,x,Band]; grind
      | B => simp [earlyTag,b,nextBin,x,Band]; grind
      | L =>
        have := halves (earlyTag w)
        simp only [earlyTag,ite_eq_right b,nextBin,x,Band]
        grind
      | H =>
        have u := halves (4+earlyTag w)
        rw [Rat.natCast_add] at u
        simp only [earlyTag,ite_eq_right b,nextBin,x,Band]
        grind

def early : Four := ⟨earlyTag,early_cap,fun _ => center 4⟩

theorem early_causal : Causal early := by
  intro a u v l eq
  change earlyTag u=earlyTag v at eq
  change earlyTag (a::u)=earlyTag (a::v)
  simp only [earlyTag,l,eq]

theorem early_optimal : Accurate early (1/8) := by
  intro w
  have b : Band (earlyTag w) (((4:Nat):Rat)*x w) := by simpa using early_band w
  have z := fit (q:=4) (by decide) (x w) b
  rw [show rad 4=1/8 by unfold rad; grind] at z
  exact z

theorem early_eventually (a : Letter) (w : Word) (l : 0<w.length) :
    early.tag (a::w)=nextBin 4 a (early.tag w) := by
  simp only [early,earlyTag,ite_eq_right (show ¬w.length=0 by omega)]

theorem early_not_stationary : ¬ Stationary early := by
  intro st
  have t := st.1 L [] [H,A] (by decide)
  exact (by decide : early.tag [L] ≠ early.tag [L,H,A]) t

theorem no_rename_at_start :
    early.tag [A]=early.tag [L] ∧ early.tag [B]=early.tag [H] ∧
    ¬∃ j, j<4 ∧ nextBin 4 A j=nextBin 4 L j ∧ nextBin 4 B j=nextBin 4 H j := by
  refine ⟨by decide,by decide,?_⟩
  simp only [nextBin]
  omega

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.coherent_tail
#print axioms PassiveGrid.Rigidity.strict_needed
#print axioms PassiveGrid.Rigidity.early_cap
#print axioms PassiveGrid.Rigidity.early_band
#print axioms PassiveGrid.Rigidity.early_causal
#print axioms PassiveGrid.Rigidity.early_optimal
#print axioms PassiveGrid.Rigidity.early_eventually
#print axioms PassiveGrid.Rigidity.early_not_stationary
#print axioms PassiveGrid.Rigidity.no_rename_at_start
