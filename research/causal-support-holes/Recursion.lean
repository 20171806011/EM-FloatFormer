import Cutoff

-- Descent
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


theorem winner_children {P : Tariff A O} {π : Policy A O W} {a : A}
    (e : wins h (.ask r l n) P π) (f : (π []).buy=some a) (o : O) (e0 : 0 < l.q h a o) :
    wins h (n a o) (child P a o) (child π a o) := by
  have u := optimal_move r l n h P π e
  rw [f,pick] at u
  obtain ⟨q,y⟩ := e
  rw [allowed,f] at q
  rw [loss,f,opt,desk,bellman,← u,bid,amount] at y
  refine ⟨q o e0,?_⟩
  let d (i : O) := loss h (n a i) (child P a i) (child π a i)-opt h (n a i) (child P a i)
  have m (i : O) : 0 ≤ l.q h a i * d i :=
    mul_nonneg (l.nonneg _ _ _) (sub_nonneg.mpr (floor_loss _ _ _ _))
  have v : (∑ i, l.q h a i*d i)=0 := by
    dsimp only at y
    simp only [d,opt,mul_sub (l.q h a _) (loss _ _ _ _),Finset.sum_sub_distrib]
    linarith
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => m i)).mp v o (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left e0.ne')

theorem gap_common (m : s ∈ S) (p : 0 < b) (z : ∀ h, 0 ≤ w h)
    (f : contract S s b w (.ask r l n)) (h : H) (u : h ∈ S) (a : A) :
    gap r l n b w h a=gap r l n b w s a := by
  have q := f.1 h u (isolate free a 0)
  rw [gap_test _ _ _ _ (z h),gap_test _ _ _ _ (z s),(visible_from m p f).1 h u] at q
  exact sub_right_inj.mp q

theorem base_common (m : s ∈ S) (p : 0 < b) (z : ∀ h, 0 ≤ w h)
    (f : contract S s b w (.ask r l n)) (h : H) (u : h ∈ S)
    {a : A} (d : 0 < gap r l n b w s a) :
    bill r l n w h free a=bill r l n w s free a := by
  have e := gap_common r l n m p z f h u a
  rw [base_recover _ _ _ (d.trans_eq e.symm),base_recover _ _ _ d,
      (visible_from m p f).1 h u,e]

theorem child_contract (m : s ∈ S) (p : 0 < b) (z : ∀ h, 0 ≤ w h)
    (f : contract S s b w (.ask r l n)) {a : A} (o : O) (d : 0 < gap r l n b w s a) :
    contract S s (gap r l n b w s a) (edge l w a o) (n a o) := by
  have g (h : H) (u : h ∈ S) := d.trans_eq (gap_common r l n m p z f h u a).symm
  have same (h : H) (u : h ∈ S) (P : Tariff A O) :
      seen (gap r l n b w s a) (edge l w a o) h (n a o) P=
      seen (gap r l n b w s a) (edge l w a o) s (n a o) P := by
    have e := f.1 h u (focus a o P)
    rw [focused_seen _ _ _ (z h) (g h u),focused_seen _ _ _ (z s) d,
        gap_common _ _ _ m p z f h u,base_common _ _ _ m p z f h u d] at e
    exact add_left_cancel e
  refine ⟨same,?_⟩
  intro P u
  have c : seen b w s (.ask r l n) (focus a o P) < b := by
    rw [focused_seen _ _ _ (z s) d,base_recover _ _ _ d]
    have e : stopCost b w s (.ask r l n) ≤ b := min_le_left _ _
    linarith
  obtain ⟨π,y⟩ := f.2 _ c
  have sp := path_positive ((bill_nonneg r l n (z s) free a).trans_lt
    (sub_pos.mp (clip_pos d)))
  have k := focused_forces r l n (z s) d u (y s m sp)
  refine ⟨child π a o,?_⟩
  intro h i j
  have wp := pos_of_mul_pos_left j (l.nonneg _ _ _)
  have qp := pos_of_mul_pos_right j (z h)
  have v := winner_children r l n (y h i wp) k o qp
  rwa [focus_hit] at v

theorem descent (m : s ∈ S) (p : 0 < b) (z : ∀ h, 0 ≤ w h)
    (f : contract S s b w t) : test S s t b w := by
  induction t generalizing b w with
  | endAt r => exact visible_from m p f
  | ask d q n ih =>
    exact ⟨visible_from m p f,gap_common d q n m p z f,
      fun a o e => ih a o e (edge_nonneg q z a o) (child_contract d q n m p z f o e)⟩

end Holes
end

-- Transport
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


def joined (S : Set H) (s : H) (b : ℝ) (w : H → ℝ) :=
  visible S s b w (.ask r l n) ∧
  (∀ h ∈ S, ∀ a, gap r l n b w h a=gap r l n b w s a) ∧
  (∀ a o, 0 < gap r l n b w s a →
    contract S s (gap r l n b w s a) (edge l w a o) (n a o))

theorem child_strict (z : 0 ≤ w h) {P : Tariff A O} {a : A}
    (u : bill r l n w h P a < stopCost b w h (.ask r l n)) (o : O) :
    seen (gap r l n b w h a) (edge l w a o) h (n a o) (child P a o) < gap r l n b w h a := by
  apply lt_of_le_of_lt (min_le_right _ _)
  have g := (bill_strict _ _ _ z u).2
  have y := Finset.single_le_sum (a:=o)
    (f:=fun i => edge l w a i h * shift h (n a i) (child P a i))
    (fun i _ => mul_nonneg (mul_nonneg z (l.nonneg _ _ _)) (shift_pos _ _ _)) (Finset.mem_univ o)
  have p := mul_nonneg z (show 0 ≤ price P a from le_max_left _ _)
  rw [bill_split,base_recover r l n g] at u
  linarith

theorem activate (z : ∀ h, 0 ≤ w h) (v : joined r l n S s b w)
    {P : Tariff A O} {a : A} (m : h ∈ S)
    (u : bill r l n w h P a < stopCost b w h (.ask r l n)) :
    0 < gap r l n b w s a ∧
    ∀ i ∈ S, ∀ o, seen (gap r l n b w s a) (edge l w a o) i (n a o) (child P a o) <
      gap r l n b w s a := by
  have g := (bill_strict _ _ _ (z h) u).2.trans_eq (v.2.1 h m a)
  refine ⟨g,?_⟩
  intro i j o
  have c := v.2.2 a o g
  have t := child_strict _ _ _ (z h) u o
  rw [v.2.1 h m a,c.1 h m] at t
  rw [c.1 i j]; exact t

theorem move_transfer (z : ∀ h, 0 ≤ w h) (v : joined r l n S s b w)
    {P : Tariff A O} {a : A} (m : h ∈ S)
    (u : bill r l n w h P a < stopCost b w h (.ask r l n)) (k : H) (j : k ∈ S) :
    bill r l n w k P a=bill r l n w h P a := by
  obtain ⟨g,e⟩ := activate _ _ _ z v m u
  have f : 0 < stopCost b w s (.ask r l n) :=
    ((bill_nonneg r l n (z h) P a).trans_lt u).trans_eq (v.1.1 h m)
  have paid : w k * price P a=w h*price P a := by
    rw [v.1.2.1 f k j,v.1.2.1 f h m]
  have base : bill r l n w k free a=bill r l n w h free a := by
    rw [base_recover _ _ _ (g.trans_eq (v.2.1 k j a).symm),
      base_recover _ _ _ (g.trans_eq (v.2.1 h m a).symm),
      v.1.1 k j,v.1.1 h m,v.2.1 k j a,v.2.1 h m a]
  rw [bill_split,bill_split r l n w h P a,base,paid]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  have c := v.2.2 a o g
  rw [← actual_cost (e k j o),← actual_cost (e h m o),c.1 k j,c.1 h m]

theorem observed_equal (z : ∀ h, 0 ≤ w h) (v : joined r l n S s b w)
    (P : Tariff A O) (h : H) (m : h ∈ S) (k : H) (r0 : k ∈ S) :
    seen b w h (.ask r l n) P=seen b w k (.ask r l n) P := by
  have le (i j : H) (iy : i ∈ S) (jy : j ∈ S) :
      seen b w i (.ask r l n) P ≤ seen b w j (.ask r l n) P := by
    rcases lt_or_eq_of_le (seen_le b (z j) (.ask r l n) P) with u|u
    · obtain ⟨a,y⟩ := purchase_if _ _ _ (z j) u
      exact (seen_bill _ _ _ _ (z i) P a).trans_eq
        ((move_transfer _ _ _ z v jy (y.trans_lt u) i iy).trans y)
    exact (seen_le b (z i) _ _).trans_eq ((v.1.1 i iy).trans ((v.1.1 j jy).symm.trans u.symm))
  exact le_antisymm (le h k m r0) (le k h r0 m)

end Holes
end

-- Assembly
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


theorem compile_halt (h : H) (P : Tariff A O)
    {d : ℝ} {v : W} (p : d=(desk t).p h) (q : (desk t).valid h v)
    (z : gain h t P=0) :
    wins h t P (fun _ => ⟨none,d,v⟩) := by
  refine ⟨?_,?_⟩
  · cases t <;> exact q
  rw [opt,z,sub_zero]
  cases t <;> exact (strict_score _ _ _).mpr p

theorem compile_trial (h : H) (P : Tariff A O) (a : A) (v : W)
    (tail : O → Policy A O W)
    (p : bid r l n h P a=gain h (.ask r l n) P)
    (q : ∀ o, 0 < l.q h a o → wins h (n a o) (child P a o) (tail o)) :
    wins h (.ask r l n) P (stitch ⟨some a,0,v⟩ (fun _ => tail)) := by
  refine ⟨fun o x => (q o x).1,?_⟩
  change price P a+(∑ o, l.q h a o * loss h (n a o) (child P a o) (tail o))=_
  have z (o : O) : l.q h a o * loss h (n a o) (child P a o) (tail o) =
      l.q h a o * opt h (n a o) (child P a o) := by
    rcases (l.nonneg h a o).eq_or_lt with d|d
    · rw [← d,zero_mul,zero_mul]
    rw [(q o d).2]
  rw [opt,desk,← p,bid,amount]
  simp only [z,opt]
  ring

theorem assemble_node (m : s ∈ S) (z : ∀ h, 0 ≤ w h) (v : joined r l n S s b w) :
    contract S s b w (.ask r l n) := by
  have u (h : H) (e : h ∈ S) (P : Tariff A O) := observed_equal r l n z v P h e s m
  refine ⟨u,?_⟩
  intro P c
  rcases lt_or_eq_of_le (seen_le b (z s) (.ask r l n) P) with e|e
  · obtain ⟨a,d⟩ := purchase_if r l n (z s) e
    have y := d.trans_lt e
    obtain ⟨g,f⟩ := activate r l n z v m y
    choose π q using fun o => (v.2.2 a o g).2 (child P a o) (f s m o)
    obtain ⟨v₀,_⟩ := r.possible s
    refine ⟨stitch ⟨some a,0,v₀⟩ (fun _ => π),?_⟩
    intro h t0 x
    have i := ((move_transfer r l n z v m y h t0).trans d).trans (u h t0 P).symm
    exact compile_trial _ _ _ h P a v₀ π
      (exposed_move r l n x i ((u h t0 P).trans_lt c)) (fun o p => q o h t0 (mul_pos x p))
  obtain ⟨d,j,q⟩ := v.1.2.2 (e.symm.trans_lt c)
  refine ⟨fun _ => ⟨none,d,j⟩,?_⟩
  intro h i x
  exact compile_halt h P (q h i x).1 (q h i x).2
    (tie_stop x ((u h i P).trans_lt c) (((u h i P).trans e).trans (v.1.1 h i).symm))

theorem assemble_leaf (p : 0 < b)
    (u : visible S s b w (.endAt r : Tree H A O W)) :
    contract S s b w (.endAt r : Tree H A O W) := by
  have z (h : H) (P : Tariff A O) :
      seen b w h (.endAt r) P=stopCost b w h (.endAt r : Tree H A O W) := by
    simp only [seen,stopCost,shift,gain,sub_zero]
  have y : stopCost b w s (.endAt r : Tree H A O W)<b := by
    simpa [stopCost,gain] using p
  obtain ⟨d,i,g⟩ := u.2.2 y
  exact ⟨fun h j P => (z h P).trans ((u.1 h j).trans (z s P).symm),
    fun P _ => ⟨fun _ => ⟨none,d,i⟩,fun h j k => compile_halt h P (g h j k).1 (g h j k).2 rfl⟩⟩

theorem assembly (m : s ∈ S) (p : 0 < b) (z : ∀ h, 0 ≤ w h) (u : test S s t b w) :
    contract S s b w t := by
  induction t generalizing b w with
  | endAt d => exact assemble_leaf d p u
  | ask d q n ih => exact assemble_node d q n m z ⟨u.1,u.2.1,fun a o e =>
      ih a o e (edge_nonneg q z a o) (u.2.2 a o e)⟩

theorem exact_frame (m : s ∈ S) (p : 0 < b) (z : ∀ h, 0 ≤ w h) :
    contract S s b w t ↔ test S s t b w :=
  ⟨descent m p z,assembly m p z⟩

end Holes
end

-- Root
noncomputable section
namespace Holes

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {S : Set H} {s h k : H} {t : Tree H A O W}


def start (S : Set H) (s : H) (t : Tree H A O W) := test S s t 1 (fun _ => 1)

theorem economic_equality {t : Tree H A O W} (p : localWin S t)
    (h k : H) (e : h ∈ S) (f : k ∈ S) (P : Tariff A O) : gain h t P=gain k t P := by
  cases t with
  | endAt d => rfl
  | ask r l n =>
    rw [bellman,bellman,← best_clamp,← best_clamp (bid r l n k P)]
    congr 1
    funext a
    have q := local_threshold _ _ _ p e f P a
    have z : 0 ≤ price P a := le_max_left _ _
    rw [bid,bid,← clip_sub _ z,q,clip_sub _ z]

theorem root_frame (m : s ∈ S) (t : Tree H A O W) :
    localWin S t ↔ contract S s 1 (fun _ => 1) t := by
  constructor
  · intro p
    refine ⟨?_,?_⟩
    · intro h i P
      rw [seen,seen,shift,shift,economic_equality p h s i m P,economic_equality p h s i m free]
    intro P _
    obtain ⟨π,q⟩ := p P
    exact ⟨π,fun h i _ => q h i⟩
  intro e P
  obtain ⟨π,y⟩ := e.2 P ((min_le_right _ _).trans_lt
    (by rw [one_mul]; exact (shift_le _ _ _).trans_lt (stop_lt s t)))
  exact ⟨π,fun h i => y h i zero_lt_one⟩

theorem root_iff (m : s ∈ S) (t : Tree H A O W) :
    localWin S t ↔ start S s t :=
  (root_frame m t).trans (exact_frame m zero_lt_one (fun _ => zero_le_one))

theorem independent_anchor (m : s ∈ S) (n : k ∈ S) (t : Tree H A O W) :
    start S s t ↔ start S k t :=
  (root_iff m t).symm.trans (root_iff n t)

theorem node_data (t : Tree H A O W) (u : test S s t b w) : visible S s b w t := by
  cases t
  · exact u
  exact u.1

theorem missing_branch (v : test S s t b w) (i : h ∈ S) (x : w h=0)
    (j : k ∈ S) (y : 0 < w k) (p : 0 < b) :
    gain k t free=0 := by
  have v0 := node_data t v
  have e := (v0.1 h i).trans (v0.1 k j).symm
  rw [stopCost,stopCost,x,zero_mul,min_eq_right p.le] at e
  exact le_antisymm (le_of_not_gt fun z =>
    (lt_min p (mul_pos y z)).ne e) (gain_nonneg ..)

end Holes
end

#print axioms Holes.winner_children
#print axioms Holes.gap_common
#print axioms Holes.base_common
#print axioms Holes.child_contract
#print axioms Holes.descent
#print axioms Holes.child_strict
#print axioms Holes.activate
#print axioms Holes.move_transfer
#print axioms Holes.observed_equal
#print axioms Holes.compile_halt
#print axioms Holes.compile_trial
#print axioms Holes.assemble_node
#print axioms Holes.assemble_leaf
#print axioms Holes.assembly
#print axioms Holes.exact_frame
#print axioms Holes.economic_equality
#print axioms Holes.root_frame
#print axioms Holes.root_iff
#print axioms Holes.independent_anchor
#print axioms Holes.node_data
#print axioms Holes.missing_branch
