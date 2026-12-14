import Exchange
/-! Complement of a two-row ladder. Vertices u and v are numbered from 0;
    the column is u/2, and rail neighbors differ by 2.
    No assumption on the size of the horizon. -/
namespace Receipt
set_option maxHeartbeats 4000000

def rail (u v : Nat) : Prop :=
  (u/2 = v/2 ∧ u ≠ v) ∨ u+2=v ∨ v+2=u

def ladder (k : Nat) : Graph (2*k) where
  e i j := i.val ≠ j.val ∧ ¬rail i.val j.val
  symm i j := by unfold rail; omega
  irr i := by omega

variable {k t n : Nat}

theorem max_pair {G : Graph n} {I : Nodes n} (h : MaxSet G 2 I)
    {i : Fin n} (hi : i ∈ I) : ∃ u ∈ I, i ≠ u ∧ ∀ y ∈ I, y=i ∨ y=u := by
  obtain ⟨⟨hnd,_⟩,hl⟩ := h
  cases I with
  | nil => simp at hl
  | cons a xs =>
    cases xs with
    | nil => simp at hl
    | cons b ys =>
      have he : ys=[] := by simpa using hl
      subst ys
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      have hn : a ≠ b := by simpa using (List.nodup_cons.mp hnd).1
      rcases hi with rfl|rfl
      · exact ⟨b,Or.inr rfl,hn,fun _ h => h⟩
      · exact ⟨a,Or.inl rfl,Ne.symm hn,fun _ h => h.symm⟩

theorem max_exists {G : Graph n} {I : Nodes n} (h : MaxSet G 2 I) : ∃ i, i ∈ I := by
  cases I with
  | nil => have := h.2; simp at this
  | cons i _ => exact ⟨i,List.mem_cons_self⟩

theorem ladd_adj {i j : Fin (2*k)} {I : Nodes (2*k)} (h : Indep (ladder k) I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : rail i.val j.val := by
  have hh := h.2 _ hi _ hj
  change ¬ (i.val ≠ j.val ∧ ¬rail i.val j.val) at hh
  exact Classical.byContradiction (fun he => hh ⟨fun hx => hne (Fin.ext hx), he⟩)

theorem ladd_pair {i j : Fin (2*k)} (h : rail i.val j.val) :
    MaxSet (ladder k) 2 [i,j] := by
  have hn : i ≠ j := by unfold rail at h; omega
  have he : ¬(ladder k).e i j := fun e => e.2 h
  have hr : ¬(ladder k).e j i := fun e => he ((ladder k).symm _ _ e)
  refine ⟨⟨by simp [hn],?_⟩,rfl⟩
  intro u hu v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (ladder k).irr _
  · exact he
  · exact hr
  · exact (ladder k).irr _

theorem ladder_upper (k : Nat) : Upper (ladder k) 2 := by
  intro I h
  match I with
  | [] => simp
  | [_] => simp
  | [_,_] => simp
  | i::j::u::xs =>
    have hi : i ∈ i::j::u::xs := by simp
    have hj : j ∈ i::j::u::xs := by simp
    have hu : u ∈ i::j::u::xs := by simp
    have hd := h.1
    simp only [List.nodup_cons,List.mem_cons,not_or] at hd
    have h1 := ladd_adj h hi hj hd.1.1
    have h2 := ladd_adj h hi hu hd.1.2.1
    have h3 := ladd_adj h hj hu hd.2.1.1
    unfold rail at h1 h2 h3
    omega

def inside (k t u : Nat) : Prop := 2*t ≤ u ∧ u + 2*t < 2*k

def partner (u : Nat) : Nat := 4*(u/2)+1-u

theorem three_options {i j u : Fin (2*k)} (hu : inside k (t+1) u.val) :
    ∃ z : Fin (2*k), rail u.val z.val ∧ inside k t z.val ∧ z≠i ∧ z≠j := by
  unfold inside at hu
  let left : Fin (2*k) := ⟨u.val-2,by omega⟩
  let right : Fin (2*k) := ⟨u.val+2,by omega⟩
  let rung : Fin (2*k) := ⟨partner u.val,by unfold partner; omega⟩
  have free : (left ≠ i ∧ left ≠ j) ∨ (right ≠ i ∧ right ≠ j) ∨
      (rung ≠ i ∧ rung ≠ j) := by
    simp only [ne_eq, Fin.ext_iff,left,right,rung,partner]
    omega
  rcases free with h|h|h
  · refine ⟨left,?_,?_,h⟩ <;> simp only [rail,inside,left] <;> omega
  · refine ⟨right,Or.inr (Or.inl rfl),?_,h⟩
    change inside k t (u.val+2)
    unfold inside
    omega
  · refine ⟨rung,?_,?_,h⟩ <;> simp only [rail,inside,rung,partner] <;> omega

theorem trim_required (hk : 2 ≤ k) {i u : Fin (2*k)}
    (hu : inside k t u.val) (hi : inside k t i.val) (hr : rail u.val i.val)
    (reply : ∀ j, (ladder k).e i j → ∃ z : Fin (2*k),
      rail u.val z.val ∧ inside k t z.val ∧ z≠i ∧ z≠j) : inside k (t+1) u.val := by
  unfold inside at hu hi ⊢
  unfold rail at hr
  constructor
  · apply Nat.le_of_not_lt
    intro h
    let v : Nat := if u.val+2=i.val then partner u.val else u.val+2
    have hv : v < 2*k := by unfold v partner; split <;> omega
    let j : Fin (2*k) := ⟨v,hv⟩
    have he : (ladder k).e i j := by
      change i.val ≠ v ∧ ¬ rail i.val v
      unfold v partner rail
      split <;> omega
    obtain ⟨z,hz,hs,hzi,hzj⟩ := reply j he
    have hnv : z.val ≠ v := fun h => hzj (Fin.ext h)
    unfold rail at hz
    unfold inside at hs
    unfold v partner at hnv
    split at hnv <;> omega
  · apply Nat.lt_of_not_le
    intro h
    let v : Nat := if i.val+2=u.val then partner u.val else u.val-2
    have hv : v < 2*k := by unfold v partner; split <;> omega
    let j : Fin (2*k) := ⟨v,hv⟩
    have he : (ladder k).e i j := by
      change i.val ≠ v ∧ ¬ rail i.val v
      unfold v partner rail
      split <;> omega
    obtain ⟨z,hz,hs,hzi,hzj⟩ := reply j he
    have hnv : z.val ≠ v := fun h => hzj (Fin.ext h)
    unfold rail at hz
    unfold inside at hs
    unfold v partner at hnv
    split at hnv <;> omega

theorem ladder_live (hk : 2 ≤ k) {I : Nodes (2*k)} (hm : MaxSet (ladder k) 2 I)
    (t : Nat) : Live (ladder k) 2 t I ↔ ∀ u ∈ I, inside k t u.val := by
  induction t generalizing I with
  | zero =>
    constructor
    · intro _ u _
      exact ⟨Nat.zero_le _,by omega⟩
    · intro _
      exact hm
  | succ t ih =>
    constructor
    · intro h u hu
      obtain ⟨i,hi,hui,_⟩ := max_pair hm hu
      have prev := (ih hm).mp h.1
      apply trim_required hk (prev u hu) (prev i hi) (ladd_adj hm.1 hu hi hui)
      intro j he
      obtain ⟨J,hmove,hj⟩ := h.2 i hi j he
      have hju := hmove.2.2 u hu hui
      have hmj := live_max hj
      obtain ⟨z,hz,huz,_⟩ := max_pair hmj hju
      exact ⟨z,ladd_adj hmj.1 hju hz huz,(ih hmj).mp hj z hz,
        fun hzi => hmove.1 (hzi ▸ hz),fun hzj => hmove.2.1 (hzj ▸ hz)⟩
    · intro h
      have prev : ∀ u ∈ I, inside k t u.val := by
        intro u hu
        have hh := h u hu
        unfold inside at hh ⊢
        omega
      refine ⟨(ih hm).mpr prev,?_⟩
      intro i hi j he
      obtain ⟨u,hu,hiu,hor⟩ := max_pair hm hi
      have hju : j ≠ u := fun hju => hm.1.2 _ hi _ (hju.symm ▸ hu) he
      obtain ⟨z,hz,hinside,hzi,hzj⟩ :=
        three_options (i:=i) (j:=j) (u:=u) (t:=t) (h u hu)
      refine ⟨[u,z],⟨by simp [hiu,Ne.symm hzi],by simp [hju,Ne.symm hzj],?_⟩,
        (ih (ladd_pair hz)).mpr ?_⟩
      · intro y hy hne
        have hyu := (hor y hy).resolve_left hne
        simp [hyu]
      · intro y hy
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl|rfl
        · exact prev _ hu
        · exact hinside

theorem ladder_depth (hk : 2 ≤ k) (t : Nat) :
    (∃ I, Live (ladder k) 2 t I) ↔ 2*t < k := by
  constructor
  · rintro ⟨I,h⟩
    obtain ⟨i,hi⟩ := max_exists (live_max h)
    have hs := (ladder_live hk (live_max h) t).mp h i hi
    unfold inside at hs
    omega
  · intro h
    let i : Fin (2*k) := ⟨2*t,by omega⟩
    let j : Fin (2*k) := ⟨2*t+1,by omega⟩
    have hr : rail i.val j.val := by simp only [i,j,rail]; omega
    refine ⟨[i,j],(ladder_live hk (ladd_pair hr) t).mpr ?_⟩
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl <;> simp only [inside,i,j] <;> omega

theorem ladder_frontier (hk : 2 ≤ k) (m t : Nat) :
    (∃ f : Word (2*k) → Word m, Can (ladder k) t f) ↔
    (2*k-2 ≤ m ∧ t+1 ≤ (k+1)/2) ∨ 2*k-1 ≤ m := by
  obtain ⟨I,h⟩ := (ladder_depth hk 0).mpr (by omega)
  rw [frontier (ladder_upper k) (live_max h),ladder_depth hk]
  omega

end Receipt
