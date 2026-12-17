import Witness

/-! A cut bound with no quantizer or suffix policy supplied in advance. -/
namespace Late
set_option maxHeartbeats 3000000

def cycle (x : XYZ) : XYZ := ⟨x.b,x.c,x.a⟩
def revCycle (x : XYZ) : XYZ := ⟨x.c,x.a,x.b⟩
def roll (x : V) : V := ⟨x.b,x.c,x.a⟩

theorem rolled (e : Bool) (x f y : V) :
    regret (alternate e) (roll x) (roll f) (roll y) =
    regret (alternate e) x f y := by
  have h : parity (roll x) = parity x := by
    rcases x with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  have hf : low (roll f) = low f := by
    rcases f with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  have hy : bill (roll x) (roll f) (roll y) = bill x f y := by
    simp only [bill,roll]; omega
  simp only [regret,floorFee,alternate,hy,h,hf]
  split <;> simp_all

theorem in_cycle {x : XYZ} {q d : Nat} (h : inner q d x) :
    inner q d (cycle x) := ⟨h.2.1,h.2.2,h.1⟩

theorem unroll {x z : XYZ} {q : Nat} {e : Bool} {A : Type}
    (h : Many (alternate e) (cycle x) (cycle z) q A) :
    Many (alternate e) x z q A := by
  obtain ⟨g,hg,hh⟩ := h
  refine ⟨fun a => revCycle (g a), ?_,?_⟩
  · intro i j he
    apply hg; exact congrArg cycle he
  intro i
  obtain ⟨ht,hf⟩ := hh i
  refine ⟨⟨ht.2.2,ht.1,ht.2.1⟩,?_⟩
  intro y
  rw [← rolled e (mask x _) (flags x _) y, ← rolled e (mask z _) (flags z _) y]
  exact hf (roll y)

theorem many_flip {x z : XYZ} {q : Nat} {s : Book} {A : Type}
    (h : Many s z x q A) : Many s x z q A := by
  obtain ⟨g,hg,hh⟩ := h
  refine ⟨g, hg,fun i => ⟨(hh i).1,?_⟩⟩
  intro y; rw [Nat.add_comm]; exact (hh i).2 y

theorem first_far {x z : XYZ} {q d : Nat} (hx : inner q d x) (hz : inner q d z)
    (e : Bool) (h : x.a+1 < z.a) : Many (alternate e) x z q (Fin d) := by
  obtain ⟨g,hg,hh⟩ := gap_hit hx hz e
  let i : Fin (z.a-x.a-1) := ⟨0,by omega⟩
  exact ⟨fun j => g (i,j), fun _ _ he => congrArg Prod.snd (hg he), fun j => hh (i,j)⟩

theorem first_two {x z : XYZ} {q d : Nat} (hx : inner q d x) (hz : inner q d z)
    (e : Bool) (ha : x.a ≠ z.a) (hb : x.b ≠ z.b) :
    Many (alternate e) x z q (Fin d) := by
  obtain ⟨g,hg,hh⟩ := pair_hit hx hz e
  let i : Fin (gap x.a z.a) := ⟨0, by unfold gap; omega⟩
  let j : Fin (gap x.b z.b) := ⟨0, by unfold gap; omega⟩
  exact ⟨fun k => g (i,j,k), fun _ _ he => congrArg (fun p => p.2.2) (hg he),
     fun k => hh (i,j,k)⟩

def salt (x : XYZ) : Fin 2 := ⟨(x.a+x.b+x.c)%2, by omega⟩

theorem same_salt {x z : XYZ} {q d : Nat} (hx : inner q d x) (hz : inner q d z)
    (e : Bool) (hs : salt x = salt z) (hne : x ≠ z) :
    Many (alternate e) x z q (Fin d) := by
  apply Classical.byContradiction
  intro h
  have ha : ¬ (x.a+1 < z.a) := fun he => h (first_far hx hz e he)
  have ha' : ¬ (z.a+1 < x.a) := fun he => h (many_flip (first_far hz hx e he))
  have hb : ¬ (x.b+1 < z.b) := fun he => h (unroll (first_far (in_cycle hx) (in_cycle hz) e he))
  have hb' : ¬ (z.b+1 < x.b) := fun he =>
    h (many_flip (unroll (first_far (in_cycle hz) (in_cycle hx) e he)))
  have hc : ¬ (x.c+1 < z.c) := fun he =>
    h (unroll (unroll (first_far (in_cycle (in_cycle hx)) (in_cycle (in_cycle hz)) e he)))
  have hc' : ¬ (z.c+1 < x.c) := fun he =>
    h (many_flip (unroll (unroll (first_far (in_cycle (in_cycle hz)) (in_cycle (in_cycle hx)) e he))))
  have hab : x.a ≠ z.a → x.b ≠ z.b → False := fun h1 h2 => h (first_two hx hz e h1 h2)
  have hbc : x.b ≠ z.b → x.c ≠ z.c → False := fun h1 h2 =>
    h (unroll (first_two (in_cycle hx) (in_cycle hz) e h1 h2))
  have hca : x.c ≠ z.c → x.a ≠ z.a → False := fun h1 h2 =>
    h (unroll (unroll (first_two (in_cycle (in_cycle hx)) (in_cycle (in_cycle hz)) e h1 h2)))
  apply hne
  have hval := congrArg Fin.val hs
  simp only [salt] at hval
  by_cases h1 : x.a = z.a <;> by_cases h2 : x.b = z.b <;> by_cases h3 : x.c = z.c <;>
    first | omega | (cases x; cases z; grind)

theorem map_distinct {A B : Type} {l : List A} (hd : l.Nodup) (f : A → B)
    (hf : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i=j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hd.2 (fun i hi j hj => hf i (by simp [hi]) j (by simp [hj]))⟩
    intro he
    obtain ⟨y,hy,hh⟩ := List.mem_map.mp he
    have hy' := hf y (by simp [hy]) x (by simp) hh
    exact hd.1 (hy' ▸ hy)

def total {A : Type} (l : List A) (w : A → Nat) := (l.map w).sum

theorem charge_count {A : Type} (l : List A) (u v : A → Nat) :
    (l.filter fun t => decide (1 ≤ u t + v t)).length ≤ total l u + total l v := by
  unfold total; induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · simp only [decide_eq_true_eq] at *
      simp only [List.length_cons]; omega
    · omega

def tableLoss (s : Book) (x : XYZ) (f : XYZ → V) (t : XYZ) :=
  regret s (mask x t) (flags x t) (f t)

theorem witness_cost {s : Book} {x z : XYZ} {q : Nat} {A : Type}
    (h : Many s x z q A) (f : XYZ → V) (l : List A) (hl : l.Nodup)
    (ts : List XYZ) (ht : ∀ t, tests q t → t ∈ ts) :
    l.length ≤ total ts (tableLoss s x f) + total ts (tableLoss s z f) := by
  obtain ⟨g,hg,hh⟩ := h
  have hr := charge_count ts (tableLoss s x f) (tableLoss s z f)
  apply Nat.le_trans _ hr
  have hs : l.map g ⊆ ts.filter (fun t =>
      decide (1 ≤ tableLoss s x f t + tableLoss s z f t)) := by
    intro t h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨ht _ (hh a).1, decide_eq_true ((hh a).2 (f (g a)))⟩
  have h' := (map_distinct hl g (fun _ _ _ _ h' => hg h')).length_le_of_subset hs
  simpa using h'

theorem threshold_count {A : Type} (xs : List A) (u : A → Nat) (d : Nat) :
    d*xs.length ≤ 2*total xs u + d*(xs.filter fun x => decide (2*u x < d)).length := by
  unfold total; induction xs with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    split
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · rename_i h; simp only [decide_eq_true_eq] at h; omega

def pairCode {K : Nat} (enc : XYZ → Fin K) (x : XYZ) : Fin (2*K) :=
  ⟨2*(enc x).val + (salt x).val, by have := (salt x).isLt; have := (enc x).isLt; omega⟩

def excess {K : Nat} (s : Book) (enc : XYZ → Fin K) (dec : Fin K → XYZ → V)
    (ts : List XYZ) (x : XYZ) := total ts (tableLoss s x (dec (enc x)))

theorem parity_cut {q d K : Nat} (xs : List XYZ) (hn : xs.Nodup)
    (hi : ∀ x ∈ xs, inner q d x) (ts : List XYZ) (ht : ∀ t, tests q t → t ∈ ts)
    (e : Bool) (enc : XYZ → Fin K) (dec : Fin K → XYZ → V) :
    d*xs.length ≤ 2*total xs (excess (alternate e) enc dec ts) + d*(2*K) := by
  let u := excess (alternate e) enc dec ts
  let good := xs.filter (fun x => decide (2*u x < d))
  have hgood : good.Nodup := hn.sublist List.filter_sublist
  have hin : ∀ x ∈ good, ∀ z ∈ good, pairCode enc x = pairCode enc z → x=z := by
    intro x hx z hz he
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
    obtain ⟨h3,h4⟩ := List.mem_filter.mp hz
    have hval := congrArg Fin.val he
    simp only [pairCode] at hval
    have hx' := (salt x).isLt; have hz' := (salt z).isLt
    have he' : enc x=enc z := Fin.ext (by omega)
    have hs : salt x=salt z := Fin.ext (by omega)
    apply Classical.byContradiction
    intro hne
    have hw := witness_cost (same_salt (hi x h1) (hi z h3) e hs hne)
                  (dec (enc x)) _ (List.nodup_finRange d) ts ht
    simp only [List.length_finRange] at hw
    simp only [decide_eq_true_eq,u,excess,← he'] at h2 h4
    omega
  have hsub : good.map (pairCode enc) ⊆ List.finRange (2*K) :=
    fun {_} _ => List.mem_finRange _
  have hcap := (map_distinct hgood _ hin).length_le_of_subset hsub
  simp only [List.length_map,List.length_finRange] at hcap
  exact Nat.le_trans (threshold_count xs u d)
    (Nat.add_le_add_left (Nat.mul_le_mul_left d hcap) _)

end Late
