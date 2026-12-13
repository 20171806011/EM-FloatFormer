import Scenery

namespace Separation
noncomputable section
open Letter Name

variable {U V : Type} {L n j k r T : ℕ}

def rigid (u : U → U) := ∀ g : U ≃ U, (∀ z, g (u z)=u (g z)) → ∀ z, g z=z

/-- Suppose a binary table used by a reference script admits a factor
    D_S = D_C ∘ u, where D_C is injective and u has no nonidentity
    permutations commuting with it. Two complete consecutive intertwining
    equations force the first two labellings to agree. -/
theorem rigid_labels {D : Rule U} {d : Rule V} {f g h : U → V} {u : U → U}
    (bf : Function.Bijective f) (bg : Function.Bijective g)
    (fg : ∀ z x, d (f z) x=g (D z x))
    (gh : ∀ z x, d (g z) x=h (D z x))
    (inj : Function.Injective (fun z => D z C))
    (factor : ∀ z, D (u z) C=D z S)
    (auto : rigid u) : ∀ z, f z=g z := by
  let e := Equiv.ofBijective f bf
  let b := (Equiv.ofBijective g bg).trans e.symm
  have lab (z) : f (b z)=g z := e.apply_symm_apply _
  have comm (z) : b (u z)=u (b z) := by
    apply inj
    change D (b (u z)) C = D (u (b z)) C
    apply bg.1
    rw [←fg,lab,gh,factor,←gh,←lab,fg,factor]
  intro z
  have same := lab z
  rwa [auto b comm z] at same

/-- Any autonomous rival with at most the reference width must reproduce
    the entire reference transition table up to one change of names. -/
theorem three_cut_rigidity [Fintype U] [Fintype V]
    {P : Script U} {d : Rule V} {s : V} {o : V → Bool} {u : U → U}
    (size : Fintype.card V≤Fintype.card U) (sol : exactAt P T d s o)
    (pos : 0<j) (len : j+(k+2)=T)
    (r0 : reaches P j) (r1 : reaches P (j+1)) (r2 : reaches P (j+2))
    (q0 : apart P (k+2)) (q1 : apart P (k+1)) (q2 : apart P k)
    (inj : Function.Injective (fun z => P.next z C))
    (factor : ∀ z, P.next (u z) C=P.next z S)
    (auto : rigid u) :
    ∃ f, aligns P d s j f ∧ ∀ z x, d (f z) x=f (P.next z x) := by
  obtain ⟨f,hf⟩ := align size sol pos len r0 q0
  obtain ⟨g,hg⟩ := align size sol (by omega) (by omega) r1 q1
  obtain ⟨h,hh⟩ := align size sol (by omega) (by omega) r2 q2
  have fg := intertwine pos r0 hf hg
  have gh := intertwine (by omega) r1 hg hh
  have eq := rigid_labels hf.1 hg.1 fg gh inj factor auto
  exact ⟨f,hf,fun z x => (fg z x).trans (eq _).symm⟩

theorem conjugate {D : Rule U} {d : Rule V} {f : U → V}
    (eq : ∀ z x, d (f z) x=f (D z x)) (z : U) (x : Word) :
    walk d (f z) x=f (walk D z x) := by
  induction x generalizing z with
  | nil => rfl
  | cons a x ih => rw [walk,eq,ih,walk]

def chain : Name L → Name L
  | bright => bright
  | dark => dark
  | clock i => if i.val=0 then bright else clock ⟨i.val-1,by omega⟩

def top (h : 4≤L) : Fin L := ⟨L-1,by omega⟩

theorem end_nonimage (h : 4≤L) (z : Name L) :
    chain z≠clock (top h) := by
  cases z with
  | bright => intro e;cases e
  | dark => intro e;cases e
  | clock i =>
    rw [chain]
    split
    · intro e;cases e
    · intro e
      have a := congrArg Fin.val (Name.clock.inj e)
      change i.val-1=L-1 at a
      omega

theorem unique_nonimage (h : 4≤L) (z : Name L) (a : ∀ y, chain y≠z) :
    z=clock (top h) := by
  cases z with
  | bright => exact (a bright rfl).elim
  | dark => exact (a dark rfl).elim
  | clock i =>
    by_cases l : i.val+1<L
    · have e : chain (clock ⟨i.val+1,l⟩)=clock i := by simp [chain]
      exact (a _ e).elim
    · exact congrArg clock (Fin.ext (by change i.val=L-1; omega))

theorem chain_rigid (h : 4≤L) : rigid (chain (L:=L)) := by
  intro b com
  have high : b (clock (top h))=clock (top h) := by
    apply unique_nonimage
    intro y eq
    obtain ⟨w,rfl⟩ := b.surjective y
    exact end_nonimage h w (b.injective ((com w).trans eq))
  have fix (m : ℕ) (i : Fin L) (e : i.val+m=L-1) : b (clock i)=clock i := by
    induction m generalizing i with
    | zero =>
      have p : i=top h := Fin.ext (by change i.val=L-1; omega)
      rwa [p]
    | succ m ih =>
      let w : Fin L := ⟨i.val+1,by omega⟩
      have d : chain (clock w)=clock i := by simp [chain,w]
      rw [←d,com,ih w (by change i.val+1+m=L-1;omega)]
  have clocks (i : Fin L) := fix (L-1-i.val) i (by omega)
  have a : b bright=bright := by
    have sub := com (clock (c0 h))
    rw [clocks] at sub
    exact sub
  intro z
  cases z with
  | bright => exact a
  | clock i => exact clocks i
  | dark =>
    cases e : b dark with
    | dark => rfl
    | bright => have p := b.injective (e.trans a.symm);cases p
    | clock i => have p := b.injective (e.trans (clocks i).symm);cases p

theorem move_inj (h : 4≤L) : Function.Injective (fun z : Name L => base z C) := by
  intro z w eq
  cases z <;> cases w <;> simp [base] at eq ⊢
  · exact shift_inj _ _ 1 (by omega) eq

theorem chain_factor (z : Name L) : base (chain z) C=base z S := by
  cases z with
  | bright => rfl
  | dark => rfl
  | clock i =>
    rw [chain,base]
    split
    · rfl
    · rw [base]
      apply congrArg clock
      apply Fin.ext
      change (i.val-1+1)%L=i.val
      rw [Nat.sub_add_cancel (by omega : 1≤i.val),Nat.mod_eq_of_lt i.isLt]

variable {h : 4≤L} {f : Fin L → Bool}

theorem early_forces (h : 4≤L) (i : Fin L) (pos : 0<n) :
    ∃ x : Word, x.length=L+n ∧ walk base (clock i) (S::x)=bright := by
  let x := List.replicate (L-i.val) C ++ S::List.replicate (n+i.val-1) S
  refine ⟨x,by simp [x];omega,?_⟩
  rw [walk,base]
  split
  · exact constant_walk (z:=bright) (fun _ => rfl) _
  · unfold x
    rw [walk_join,forward_clock,back_zero h,walk]
    exact stay_A _

theorem different_start (mark : Marked h f)
    {d : Rule V} {s : V} {o : V → Bool} (sol : exactAt (script h f) (L+1+n) d s o) :
    d s C≠d s S := by
  intro eq
  let x := List.replicate (L+n) S
  have yes := sol (C::x) (by simp [x];omega)
  have no := sol (S::x) (by simp [x];omega)
  rw [walk,eq] at yes
  rw [walk] at no
  have bad := yes.symm.trans no
  change (script h f).out (walk base (clock (c1 h)) x)=(script h f).out (walk base dark x) at bad
  rw [constant_walk (z:=dark) (fun _ => rfl),stay_one] at bad
  exact Bool.noConfusion (mark.one.symm.trans bad)

/-- The transition table is rigid. For every choice of initial state that
    distinguishes C from S, a word beginning with S must give the late bright
    output instead of the prescribed dark output. -/
theorem deterministic_cost [Fintype V] {d : Rule V} {s : V} {o : V → Bool}
    (mark : Marked h f) (w : Windows f r) (nr : r+2≤n)
    (sol : exactAt (script h f) (L+1+n) d s o) : L+3≤Fintype.card V := by
  by_contra! small
  have size : Fintype.card V≤Fintype.card (Name L) := by rw [count_names];omega
  obtain ⟨g,lab,fixed⟩ := three_cut_rigidity (j:=L+1) (k:=n-2) size sol (by omega) (by omega)
    (clock_reach h f le_rfl) (clock_reach h f (by omega)) (clock_reach h f (by omega))
    (cycle_apart mark w (by omega)) (cycle_apart mark w (by omega))
    (cycle_apart mark w (by omega)) (move_inj h) chain_factor (chain_rigid h)
  have fixed' : ∀ z x, d (g z) x=g (base z x) := fixed
  obtain ⟨z,start⟩ := lab.1.2 s
  have from_cycle : ∃ i, g (clock i)=s := by
    cases z with
    | clock i => exact ⟨i,start⟩
    | bright => exact (different_start mark sol (by rw [←start,fixed',fixed'];rfl)).elim
    | dark => exact (different_start mark sol (by rw [←start,fixed',fixed'];rfl)).elim
  obtain ⟨i,ig⟩ := from_cycle
  obtain ⟨x,l,e⟩ := early_forces (n:=n) h i (by omega)
  have no := sol (S::x) (by simp [l];omega)
  rw [←ig,conjugate fixed',e] at no
  change o (g bright)=(script h f).out (walk base dark x) at no
  rw [constant_walk (z:=dark) (fun _ => rfl)] at no
  have len : (atEnd L).length=L+1 := by simp [atEnd];omega
  have yes := sol (atEnd L++List.replicate n S) (by simp [len])
  rw [walk_join,lab.2 _ len,access_A,conjugate fixed',stay_A] at yes
  unfold target at yes
  rw [loc_join _ (by omega),access_A] at yes
  change o (g bright)=(script h f).out (walk base bright (List.replicate n S)) at yes
  rw [stay_A] at yes
  exact Bool.noConfusion (yes.symm.trans no)

#print axioms rigid_labels
#print axioms three_cut_rigidity
#print axioms conjugate
#print axioms end_nonimage
#print axioms unique_nonimage
#print axioms chain_rigid
#print axioms move_inj
#print axioms chain_factor
#print axioms early_forces
#print axioms different_start
#print axioms deterministic_cost
end
end Separation
