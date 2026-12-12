import Recursion

-- Pair
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}


def witnesses (S : Set H) (s : H) (t : Tree H A O W) (b : ℝ) (w : H → ℝ) :=
  stopCost b w s t < b → ∃ z, ∀ h ∈ S, 0 < w h → (desk t).valid h z

def duties (S : Set H) (s : H) : Tree H A O W → ℝ → (H → ℝ) → Prop
  | .endAt r, b, w => witnesses S s (.endAt r : Tree H A O W) b w
  | .ask r l n, b, w =>
      witnesses S s (.ask r l n) b w ∧
      ∀ a o, 0 < gap r l n b w s a →
        duties S s (n a o) (gap r l n b w s a) (edge l w a o)

def pairTests (S : Set H) (t : Tree H A O W) (b : ℝ) (w : H → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, test {i,j} i t b w

def pairsWin (S : Set H) (t : Tree H A O W) :=
  ∀ i ∈ S, ∀ j ∈ S, localWin {i,j} t

theorem proof_here (u : visible S s b w t) : witnesses S s t b w := by
  intro p
  obtain ⟨_,z,g⟩ := u.2.2 p
  exact ⟨z,fun h i q => (g h i q).2⟩

theorem all_duties (u : test S s t b w) : duties S s t b w := by
  induction t generalizing b w with
  | endAt r => exact proof_here u
  | ask r l n ih =>
    exact ⟨proof_here u.1,fun a o p => ih a o (u.2.2 a o p)⟩

theorem pair_visible (m : s ∈ S) (v : pairTests S t b w) (z : witnesses S s t b w) :
    visible S s b w t := by
  have eq (h : H) (i : h ∈ S) := (node_data _ (v s m h i)).1 h (by simp)
  refine ⟨eq,fun p h i => (node_data _ (v s m h i)).2.1 p h (by simp),?_⟩
  intro u
  obtain ⟨j,g⟩ := z u
  by_cases x : ∃ i ∈ S, 0 < w i
  · obtain ⟨i,iS,wi⟩ := x
    refine ⟨(desk t).p i,j,?_⟩
    intro k kS wk
    obtain ⟨d,_,q⟩ := (node_data _ (v i iS k kS)).2.2 ((eq i iS).trans_lt u)
    exact ⟨(q i (by simp) wi).1.symm.trans (q k (by simp) wk).1,g k kS wk⟩
  exact ⟨0,j,fun i iS wi => False.elim (x ⟨i,iS,wi⟩)⟩

theorem pair_join (m : s ∈ S) (v : pairTests S t b w) (z : duties S s t b w) :
    test S s t b w := by
  induction t generalizing b w with
  | endAt r => exact pair_visible m v z
  | ask r l n ih =>
    have eq (i : H) (j : i ∈ S) := (v s m i j).2.1 i (by simp)
    refine ⟨pair_visible m v z.1,eq,?_⟩
    intro a o u
    apply ih a o _ (z.2 a o u)
    intro i iS j jS
    have sub := (v i iS j jS).2.2 a o (u.trans_eq (eq i iS a).symm)
    rwa [eq i iS a] at sub

theorem group_iff (m : s ∈ S) (t : Tree H A O W) :
    localWin S t ↔ pairsWin S t ∧ duties S s t 1 (fun _ => 1) := by
  constructor
  · intro u
    refine ⟨?_,all_duties ((root_iff m t).mp u)⟩
    intro i iS j jS P
    obtain ⟨π,p⟩ := u P
    refine ⟨π,?_⟩
    intro h hS
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hS
    rcases hS with rfl|rfl
    · exact p _ iS
    exact p _ jS
  intro u
  exact (root_iff m t).mpr (pair_join m
    (fun i iS j jS => (root_iff (s:=i) (by simp) t).mp (u.1 i iS j jS)) u.2)

end Holes
end

-- Color
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}


def automatic : Tree H A O W → Prop
  | .endAt r => ∃ z, ∀ h, r.valid h z
  | .ask r _ n => (∃ z, ∀ h, r.valid h z) ∧ ∀ a o, automatic (n a o)

theorem trivial_duties (v : automatic t) (s : H) (S : Set H) (b : ℝ) (w : H → ℝ) :
    duties S s t b w := by
  induction t generalizing b w with
  | endAt r =>
    obtain ⟨z,p⟩ := v
    exact fun _ => ⟨z,fun h _ _ => p h⟩
  | ask r l n ih =>
    obtain ⟨z,p⟩ := v.1
    exact ⟨fun _ => ⟨z,fun h _ _ => p h⟩,fun a o _ => ih a o (v.2 a o) _ _⟩

theorem economic_pairs (m : s ∈ S) (v : automatic t) :
    localWin S t ↔ pairsWin S t := by
  rw [group_iff m,and_iff_left (trivial_duties v s S _ _)]

theorem single_report (s : H) (t : Tree H A O W) (b : ℝ) (w : H → ℝ) :
    visible {s} s b w t := by
  obtain ⟨z,g⟩ := (desk t).possible s
  refine ⟨?_,?_,fun _ => ⟨(desk t).p s,z,?_⟩⟩
  · intro i e; rw [Set.mem_singleton_iff.mp e]
  · intro _ i e; rw [Set.mem_singleton_iff.mp e]
  intro i e _
  rw [Set.mem_singleton_iff.mp e]
  exact ⟨rfl,g⟩

theorem single_test (s : H) (t : Tree H A O W) (b : ℝ) (w : H → ℝ) :
    test {s} s t b w := by
  induction t generalizing b w with
  | endAt r => exact single_report s _ _ _
  | ask r l n ih =>
    refine ⟨single_report s _ _ _,?_,fun a o _ => ih a o _ _⟩
    intro h i a; rw [Set.mem_singleton_iff.mp i]

theorem attainable (s : H) (t : Tree H A O W) : localWin {s} t :=
  (root_iff (s:=s) (by simp) _).mpr (single_test s t _ _)

def clash (t : Tree H A O W) (h k : H) := ¬localWin {h,k} t

theorem loopless (t : Tree H A O W) (h : H) : ¬clash t h h := by
  simp [clash,attainable]

theorem symmetric (t : Tree H A O W) (h k : H) : clash t h k ↔ clash t k h := by
  have e : ({h,k} : Set H)={k,h} := by ext x; simp [or_comm]
  rw [clash,clash,e]

variable {M : Type}

def serves (t : Tree H A O W) (f : H → M) :=
  ∀ h, localWin {k | f k=f h} t

def proper (G : H → H → Prop) (f : H → M) :=
  ∀ h k, G h k → f h ≠ f k

theorem coloring_iff (v : automatic t) (f : H → M) :
    serves t f ↔ proper (clash t) f := by
  constructor
  · intro p h k e same
    exact e ((economic_pairs (s:=h) (S:={j | f j=f h}) rfl v).mp
      (p h) h rfl k same.symm)
  intro u h
  apply (economic_pairs (s:=h) (S:={j | f j=f h}) rfl v).mpr
  intro i a j b
  change f i=f h at a
  change f j=f h at b
  by_contra z
  exact u i j z (a.trans b.symm)

end Holes
end

-- Wildcard
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}


def flat (S : Set H) (w : H → ℝ) (t : Tree H A O W) :=
  (∀ i ∈ S, 0 < w i → gain i t free=0) ∧
    (∃ d z, ∀ i ∈ S, 0 < w i → d=(desk t).p i ∧ (desk t).valid i z)

theorem flat_cost (f : flat S w t) (p : 0 < b) (z : ∀ i, 0 ≤ w i) (i : H) (u : i ∈ S) :
    stopCost b w i t=0 := by
  rw [stopCost]
  rcases (z i).eq_or_lt with e|e
  · rw [← e,zero_mul,min_eq_right p.le]
  rw [f.1 i u e,mul_zero,min_eq_right p.le]

theorem flat_visible (f : flat S w t) (m : s ∈ S) (p : 0 < b) (z : ∀ i, 0 ≤ w i) :
    visible S s b w t := by
  have e := flat_cost f p z s m
  exact ⟨fun h u => (flat_cost f p z h u).trans e.symm,
    fun g => False.elim (g.ne e.symm),fun _ => f.2⟩

theorem flat_test (f : flat S w t) (m : s ∈ S) (p : 0 < b) (z : ∀ i, 0 ≤ w i) :
    test S s t b w := by
  cases t with
  | endAt r => exact flat_visible f m p z
  | ask r l n =>
    have gone (i : H) (u : i ∈ S) (a : A) : gap r l n b w i a=0 := by
      rw [gap,flat_cost f p z i u,zero_sub,max_eq_left]
      exact neg_nonpos.mpr (bill_nonneg _ _ _ (z i) _ a)
    exact ⟨flat_visible f m p z,fun h u a => (gone h u a).trans (gone s m a).symm,
      fun a _ v => False.elim (v.ne (gone s m a).symm)⟩

theorem wildcard_iff (m : s ∈ S) (p : 0 < b) (z : ∀ i, 0 ≤ w i)
    (k0 : k ∈ S) (u : w k=0) :
    test S s t b w ↔ flat S w t := by
  refine ⟨?_,fun f => flat_test f m p z⟩
  intro e
  have v := node_data _ e
  have c := v.1 k k0
  rw [stopCost,u,zero_mul,min_eq_right p.le] at c
  exact ⟨fun i j a => missing_branch e k0 u j a p,v.2.2 (c.symm.trans_lt p)⟩

theorem shared_slope (x : test S s t b w) (p : 0 < b)
    (i : h ∈ S) (y : 0 < w h) (g : 0 < gain h t free) (j : k ∈ S) :
    w k=w h := by
  have v := node_data _ x
  have d := (lt_min p (mul_pos y g)).trans_eq (v.1 h i)
  exact (v.2.1 d k j).trans (v.2.1 d h i).symm

end Holes
end

#print axioms Holes.proof_here
#print axioms Holes.all_duties
#print axioms Holes.pair_visible
#print axioms Holes.pair_join
#print axioms Holes.group_iff
#print axioms Holes.trivial_duties
#print axioms Holes.economic_pairs
#print axioms Holes.single_report
#print axioms Holes.single_test
#print axioms Holes.attainable
#print axioms Holes.loopless
#print axioms Holes.symmetric
#print axioms Holes.coloring_iff
#print axioms Holes.flat_cost
#print axioms Holes.flat_visible
#print axioms Holes.flat_test
#print axioms Holes.wildcard_iff
#print axioms Holes.shared_slope
