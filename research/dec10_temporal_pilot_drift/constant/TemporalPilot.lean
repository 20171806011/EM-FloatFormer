import Std

namespace TemporalPilot

def fits (η e : Int) := -η ≤ e ∧ e ≤ η
def sig (a : Int) (s : Bool) := if s then a else -a
abbrev W := Bool × Bool
abbrev Out := Int × Int
def coord (i : Bool) (w : W) : Bool := if i then w.2 else w.1
def width (η a : Int) (r : Out) (w : W) : Prop :=
  ∃ b, fits η b ∧ fits η (r.1-sig a w.1-b) ∧ fits η (r.2-sig a w.2-b)

/-- A free dark reading can itself be used as the reference, without estimating a distribution
or using extra analog precision. The same bias offset then stays bounded on all later shots. -/
theorem dark_offsets (η b dark a : Int) (w : W) (r : Out)
    (base : fits η (dark-b))
    (first : fits η (r.1-sig a w.1-b) ∧ fits η (r.2-sig a w.2-b)) :
    width η a (r.1-dark,r.2-dark) w := by
  refine ⟨b-dark,?_⟩
  unfold fits at *
  dsimp
  omega

theorem three_impossible (η a : Int) (_hη : 0 ≤ η) (ha : 3*η < 2*a)
    (r : Out) (u v w : W) (hu : width η a r u) (hv : width η a r v)
    (hw : width η a r w) : u=v ∨ u=w ∨ v=w := by
  rcases hu with ⟨bu,hbu,hu1,hu2⟩
  rcases hv with ⟨bv,hbv,hv1,hv2⟩
  rcases hw with ⟨bw,hbw,hw1,hw2⟩
  rcases u with ⟨u1,u2⟩
  rcases v with ⟨v1,v2⟩
  rcases w with ⟨w1,w2⟩
  cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;>
    simp [fits,sig,Prod.mk.injEq] at * <;> omega

theorem differing_coordinate (u v : W) (ne : u ≠ v) :
    ∃ i, coord i u ≠ coord i v := by
  by_cases h : u.1=v.1
  · refine ⟨true,?_⟩
    intro e
    exact ne (Prod.ext h e)
  · exact ⟨false,h⟩

/-- The first shot determines a coordinate whose sign suffices to decode
the entire state, even if the two reports agree. -/
theorem choose_coordinate (η a : Int) (hη : 0 ≤ η) (ha : 3*η < 2*a) (r : Out) :
    ∃ i : Bool, ∀ u v : W, width η a r u → width η a r v → coord i u=coord i v → u=v := by
  classical
  by_cases hw : ∃ u v : W, width η a r u ∧ width η a r v ∧ u≠v
  · obtain ⟨u,v,hu,hv,ne⟩ := hw
    obtain ⟨i,hi⟩ := differing_coordinate u v ne
    refine ⟨i,?_⟩
    intro p q hp hq eq
    have every (s : W) (hs : width η a r s) : s=u ∨ s=v := by
      rcases three_impossible η a hη ha r u v s hu hv hs with h | h | h
      · exact False.elim (ne h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    rcases every p hp with h | h <;> rcases every q hq with he | he <;>
      subst p <;> subst q <;> first | rfl | exact False.elim (hi eq) | exact False.elim (hi eq.symm)
  · refine ⟨false,?_⟩
    intro u v hu hv _
    apply Classical.byContradiction
    intro h
    exact hw ⟨u,v,hu,hv,h⟩

/-- Reversal compares raw readings across time. The common bias is literally the
same variable in both hypotheses of this theorem, not merely the same bound. -/
theorem reverse_read (η a t r q b : Int) (s : Bool)
    (hp : 2*η < a+t) (hr : fits η (r-sig a s-b)) (hq : fits η (q-sig (-t) s-b)) :
    decide (0 < r-q) = s := by
  cases s <;> simp [fits,sig] at * <;> omega

def component (i : Bool) (r : Out) := if i then r.2 else r.1

theorem adaptive_decode (η a t : Int) (hη : 0 ≤ η) (ha : 3*η < 2*a) (ht : 2*η < a+t)
    (r : Out) (dark : Int) :
    ∃ i : Bool, ∀ u v : W, ∀ b c q : Int,
      fits η (dark-b) → fits η (dark-c) →
      (fits η (r.1-sig a u.1-b) ∧ fits η (r.2-sig a u.2-b)) →
      (fits η (r.1-sig a v.1-c) ∧ fits η (r.2-sig a v.2-c)) →
      fits η (q-sig (-t) (coord i u)-b) →
      fits η (q-sig (-t) (coord i v)-c) → u=v := by
  obtain ⟨i,hi⟩ := choose_coordinate η a hη ha (r.1-dark,r.2-dark)
  refine ⟨i,?_⟩
  intro u v b c q darku darkv firu firv finu finv
  apply hi u v (dark_offsets η b dark a u r darku firu) (dark_offsets η c dark a v r darkv firv)
  have get (w : W) (d : Int)
      (he : fits η (r.1-sig a w.1-d) ∧ fits η (r.2-sig a w.2-d)) :
      fits η (component i r-sig a (coord i w)-d) := by
    cases i
    · exact he.1
    · exact he.2
  have e1 := reverse_read η a t (component i r) q b (coord i u) ht (get u b firu) finu
  have e2 := reverse_read η a t (component i r) q c (coord i v) ht (get v c firv) finv
  exact e1.symm.trans e2

def posSum : List Int → Int
  | [] => 0
  | t::ts => max 0 t+posSum ts
def negSum : List Int → Int
  | [] => 0
  | t::ts => max 0 (-t)+negSum ts

theorem sums_nonnegative (ts : List Int) : 0 ≤ posSum ts ∧ 0 ≤ negSum ts := by
  induction ts with
  | nil => decide
  | cons a l ih =>
    simp only [posSum,negSum]
    omega

theorem signed_cost_range (ts : List Int) (t : Int) (ht : t ∈ ts) :
    -negSum ts ≤ t ∧ t ≤ posSum ts := by
  induction ts with
  | nil => simp at ht
  | cons a l ih =>
    have hnn := sums_nonnegative l
    simp only [List.mem_cons] at ht
    simp only [posSum,negSum]
    rcases ht with h|h
    · subst t; omega
    · have hh := ih h
      omega

/-- Every reading of a low-cost coordinate can share the same two immutable
bias values in the two flipped worlds, regardless of its fixed pilot polarities. -/
theorem immutable_pair_witness (η : Int) (ts : List Int) (_hη : 0 ≤ η)
    (hc : posSum ts+negSum ts ≤ 2*η) :
    ∃ u, fits η u ∧ fits η (-u) ∧ ∀ t ∈ ts, fits η (t-u) ∧ fits η (u-t) := by
  refine ⟨posSum ts-η,?_⟩
  have hh := sums_nonnegative ts
  unfold fits
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  intro t h
  have hr := signed_cost_range ts t h
  omega

def cost (seq : List Out) := posSum (seq.map Prod.fst) + negSum (seq.map Prod.fst) +
                              posSum (seq.map Prod.snd) + negSum (seq.map Prod.snd)

def agrees (η : Int) (seq : List Out) (w : W) (b : Int) (report : Out → Out) :=
  ∀ t ∈ seq, fits η ((report t).1-sig t.1 w.1-b) ∧ fits η ((report t).2-sig t.2 w.2-b)

theorem picked_pair_left (η : Int) (seq : List Out) (hη : 0 ≤ η)
    (hl : posSum (seq.map Prod.fst)+negSum (seq.map Prod.fst) ≤ 2*η) :
    ∃ b c f, agrees η seq (true,false) b f ∧ agrees η seq (false,false) c f := by
  obtain ⟨u,hu,hn,hp⟩ := immutable_pair_witness η _ hη hl
  refine ⟨-u,u,fun t => (0,-t.2),?_⟩
  constructor <;> intro t hm <;>
    have he := hp t.1 (List.mem_map.mpr ⟨t,hm,rfl⟩) <;>
    simp [fits,sig] at * <;> omega

theorem picked_pair_right (η : Int) (seq : List Out) (hη : 0 ≤ η)
    (hl : posSum (seq.map Prod.snd)+negSum (seq.map Prod.snd) ≤ 2*η) :
    ∃ b c f, agrees η seq (false,true) b f ∧ agrees η seq (false,false) c f := by
  obtain ⟨u,hu,hn,hp⟩ := immutable_pair_witness η _ hη hl
  refine ⟨-u,u,fun t => (-t.1,0),?_⟩
  constructor <;> intro t hm <;>
    have he := hp t.2 (List.mem_map.mpr ⟨t,hm,rfl⟩) <;>
    simp [fits,sig] at * <;> omega

theorem no_fixed_four (η : Int) (seq : List Out) (hη : 0 ≤ η) (hc : cost seq ≤ 4*η) :
    ∃ w v b c f, w≠v ∧ agrees η seq w b f ∧ agrees η seq v c f := by
  by_cases hl : posSum (seq.map Prod.fst)+negSum (seq.map Prod.fst) ≤ 2*η
  · obtain ⟨b,c,f,h⟩ := picked_pair_left η seq hη hl
    exact ⟨(true,false),(false,false),b,c,f,by decide,h⟩
  · unfold cost at hc
    obtain ⟨b,c,f,h⟩ := picked_pair_right η seq hη (by omega)
    exact ⟨(false,true),(false,false),b,c,f,by decide,h⟩

theorem strict_numeric (η a t : Int) (hη : 0 < η)
    (ha : 5*a = 8*η) (ht : 20*t = 9*η) :
    3*η < 2*a ∧ 2*η < a+t ∧ 2*a+t < 4*η := by omega


def coversThree (η x y z : Int) : Prop :=
  ∃ r, fits η (r-x) ∧ fits η (r-y) ∧ fits η (r-z)

theorem triple_followup_centers (η q t : Int)
    (hq : 0 ≤ q) (hqe : q ≤ η) (ht : -(η-q) ≤ t ∧ t ≤ η-q) :
    coversThree η (t-q) (-t) (-t+q) ∧ coversThree η (t-q) t (-t+q) := by
  unfold coversThree
  constructor
  · refine ⟨max (t-q) (max (-t) (-t+q))-η,?_⟩
    unfold fits
    omega
  · refine ⟨max (t-q) (max t (-t+q))-η,?_⟩
    unfold fits
    omega

theorem edge_followup_centers (η q t : Int)
    (hq : 0 ≤ q) (_hqe : q ≤ 2*η) (ht : -(2*η-q) ≤ 2*t ∧ 2*t ≤ 2*η-q) :
    ∃ r : Int, fits η (r-t) ∧ fits η (r-(-t+q)) := by
  refine ⟨max t (-t+q)-η,?_⟩
  unfold fits
  omega

def raw (η a : Int) (r : Out) (w : W) (b : Int) : Prop :=
  fits η (r.1-sig a w.1-b) ∧ fits η (r.2-sig a w.2-b)

theorem equal_rank_triple (η a : Int) (ha : η ≤ a) (hlim : 2*a ≤ 3*η) :
    let q := 2*a-2*η
    let r : Out := (η-a,a-η)
    fits η q ∧ fits η (-q) ∧
      raw η a r (true,true) (-q) ∧
      raw η a r (false,true) 0 ∧
      raw η a r (false,false) q := by
  simp [raw,fits,sig]
  omega

theorem path_budget_split (η a x y rem : Int)
    (_hη : 0 < η) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : η ≤ a) (hlim : 2*a ≤ 3*η)
    (he : 2*(2*a+x+y+rem) ≤ 7*η) (hn : 0 ≤ rem)
    (hs : 3*η-2*a < x ∨ 3*η-2*a < y) :
    (x ≤ 2*η-a ∨ y ≤ 2*η-a) ∧ rem < 2*η-a := by
  omega

end TemporalPilot

#print axioms TemporalPilot.dark_offsets
#print axioms TemporalPilot.three_impossible
#print axioms TemporalPilot.differing_coordinate
#print axioms TemporalPilot.choose_coordinate
#print axioms TemporalPilot.reverse_read
#print axioms TemporalPilot.adaptive_decode
#print axioms TemporalPilot.sums_nonnegative
#print axioms TemporalPilot.signed_cost_range
#print axioms TemporalPilot.immutable_pair_witness
#print axioms TemporalPilot.picked_pair_left
#print axioms TemporalPilot.picked_pair_right
#print axioms TemporalPilot.no_fixed_four
#print axioms TemporalPilot.strict_numeric
#print axioms TemporalPilot.triple_followup_centers
#print axioms TemporalPilot.edge_followup_centers
#print axioms TemporalPilot.equal_rank_triple
#print axioms TemporalPilot.path_budget_split
