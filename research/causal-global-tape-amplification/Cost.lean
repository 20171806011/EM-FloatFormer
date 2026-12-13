import Script

namespace TapeGap
noncomputable section
open Name Letter Function
variable {V : Type} {m L k T j r n : ℕ} {h : Layout m L} {f : Colors m L}

def saturated (h : Layout m L) (f : Colors m L) (j n : ℕ) :=
  ∃ w : Name m L → Word, (∀ u,(w u).length=j) ∧
    ∀ a b, a≠b → ∃ y : Word, y.length=n ∧ target h f (w a++y)≠target h f (w b++y)

def exactAt (h : Layout m L) (f : Colors m L) (T : ℕ) (d : Rule V) (s : V) (o : V → Bool) :=
  ∀ x : Word, x.length=T → o (walk d s x)=target h f x

theorem plateau (h : Layout m L) (w : Windows f r) (len : m+L≤j) (le : r≤n) :
    saturated h f j n := by
  choose rep l e using reachable h len
  refine ⟨rep,l,?_⟩
  intro a b ne
  obtain ⟨x,lx,neq⟩ := all_apart h w le _ _ ne
  refine ⟨x,lx,?_⟩
  unfold target
  rwa [loc_join h (by rw [l];omega),loc_join h (x:=rep b) (by rw [l];omega),e,e]

/-- Any successful factorization through a cut, including a fixed
    realization of a non-stationary tape, pays for every logical name. -/
theorem cut_cost [Fintype V] (sat : saturated h f j n) (P : Word → V) (Q : V → Word → Bool)
    (ok : ∀ x y : Word, x.length=j → y.length=n → Q (P x) y=target h f (x++y)) :
    m*L+2≤Fintype.card V := by
  obtain ⟨rep,l,dist⟩ := sat
  rw [←count_names]
  apply Fintype.card_le_of_injective (fun u => P (rep u))
  intro a b eq
  by_contra ne
  obtain ⟨y,ly,neq⟩ := dist _ _ ne
  exact neq ((ok _ _ (l a) ly).symm.trans ((congrArg (fun z => Q z y) eq).trans (ok _ _ (l b) ly)))

variable {d : Rule V} {s : V} {o : V → Bool}

theorem gates_distinct (w : Windows f r) (enough : r≤n)
    (sol : exactAt h f (m+L+n) d s o) : Injective (fun a : Fin m => walk d s (route a)) := by
  have count := h.count
  intro a b eq
  by_contra ne
  have neq : lane a (live h)≠lane b (live h) := fun v => ne (Name.lane.inj v).1
  obtain ⟨x,l,diff⟩ := all_apart h w (show r≤L+n by omega) _ _ neq
  have p (i : Fin m) := sol (route i++C::x) (by simp [length_route,l];omega)
  have u := p a
  have v := p b
  change walk d s (route a)=walk d s (route b) at eq
  unfold target at u v
  rw [walk_join,eq,go] at u
  rw [walk_join,go] at v
  exact diff (u.symm.trans v)

theorem early_dark (sol : exactAt h f (m+L+n) d s o) (i : Fin m) :
    pureAt d o false (L+n) (d (walk d s (route i)) S) := by
  have count := h.count
  intro x l
  have p := sol (route i++S::x) (by simp [length_route,l];omega)
  unfold target at p
  rw [walk_join,walk,stop] at p
  exact p

theorem late_map (sol : exactAt h f (m+L+n) d s o) :
    ∃ a : Name m L → V, ∀ u, same d o base (paint f) n (a u) u := by
  choose rep l e using reachable h (le_refl _ : m+L≤m+L)
  refine ⟨fun i => walk d s (rep i),?_⟩
  intro u x lx
  have p := sol (rep u++x) (by simp [l,lx])
  unfold target at p
  rw [walk_join,loc_join h (by rw [l];omega),e] at p
  exact p

theorem autonomous_cost [Fintype V] (w : Windows f r) (enough : k+2+r≤n)
    (many : (2*k+1)*(k+1)<m) (sol : exactAt h f (m+L+n) d s o) :
    m*L+2+k+1≤Fintype.card V := by
  classical
  by_contra! small
  have cap : Fintype.card V≤Fintype.card (Name m L)+k := by rw [count_names];omega
  obtain ⟨a,lab⟩ := late_map sol
  exact (not_le_of_gt many) (slack_bound (L:=L) (hub h f) (all_apart h w le_rfl) cap enough lab
    (gates_distinct w (by omega) sol) (early_dark sol))

#print axioms plateau
#print axioms cut_cost
#print axioms gates_distinct
#print axioms early_dark
#print axioms late_map
#print axioms autonomous_cost
end
end TapeGap
