import Route
/- The bounded-circulation cut test, including integer sufficiency. -/
namespace Interface
set_option maxHeartbeats 2400000
variable {V E : Type}

def low (G : Net V E) (l u : E → Int) (p : V → Int) (e : E) :=
  let slope := p (G.dst e) - p (G.src e)
  (if 0 ≤ slope then l e else u e) * slope

def CutsOK (G : Net V E) (l u : E → Int) : Prop :=
  ∀ p : V → Int, (∀ v, p v = 0 ∨ p v = 1) → tally G.edges (low G l u p) ≤ 0

variable [DecidableEq V]

def burden (G : Net V E) (f : E → Int) :=
  tally G.verts (fun v => max (net G f v) 0)

theorem burden_nonneg (G : Net V E) (f : E → Int) : 0 ≤ burden G f := by
  have h := tally_mono G.verts (fun _ => 0) (fun v => max (net G f v) 0)
    (by intro v;omega)
  rw [tally_zero _ (fun _ => 0) (by simp)] at h; exact h

theorem small_burden (G : Net V E) (l u : E → Int) (hl : ∀ e, l e ≤ u e) :
    ∃ f, bounds l u f ∧ ∀ g, bounds l u g → burden G f ≤ burden G g := by
  suffices hs : ∀ n : Nat, ∀ x, bounds l u x → burden G x ≤ n →
      ∃ f, bounds l u f ∧ ∀ g, bounds l u g → burden G f ≤ burden G g from
    hs (burden G l).toNat l (fun e => ⟨by omega,hl e⟩) (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx h
    exact ⟨x,hx,fun g _ => by have := burden_nonneg G g;omega⟩
  | succ n ih =>
    intro x hx h
    by_cases hs : ∃ g, bounds l u g ∧ burden G g < burden G x
    · obtain ⟨g,hg,he⟩ := hs;exact ih g hg (by omega)
    · refine ⟨x,hx,?_⟩;intro g hg
      have hn : ¬ burden G g < burden G x := fun hlt => hs ⟨g,hg,hlt⟩
      omega

theorem positive_vertex (G : Net V E) (f : E → Int) (h : ¬ balanced G f) :
    ∃ s, 0 < net G f s := by
  apply Classical.byContradiction
  intro hn
  have hn' : ∀ v, net G f v ≤ 0 := by
    intro v
    have h' : ¬ 0 < net G f v := fun hv => hn ⟨v,hv⟩
    omega
  apply h;intro v
  have hv := hn' v
  by_cases he : net G f v = 0
  · exact he
  have hc := tally_strict G.verts (net G f) (fun _ => 0) hn' v (G.vc v) (by omega)
  rw [all_zero,tally_zero _ (fun _ => 0) (by simp)] at hc
  omega

theorem decrease (G : Net V E) (f g : E → Int) (s t : V)
    (hs : 0 < net G f s) (ht : net G f t < 0)
    (h : ∀ v, net G g v = net G f v + basis t v - basis s v) :
    burden G g < burden G f := by
  have hn : t≠s := by intro he;subst t;omega
  apply tally_strict G.verts _ _ _ s (G.vc s)
  · rw [h];simp only [basis,ite_eq_right hn,ite_true];omega
  · intro v
    rw [h]
    by_cases he : t=v
    · subst v;simp only [basis,ite_true,ite_eq_right (Ne.symm hn)];omega
    · simp only [basis,ite_eq_right he];split <;> omega

theorem blocked_cut (G : Net V E) (l u f : E → Int) (hf : bounds l u f)
    (s : V) (hs : 0 < net G f s)
    (hne : ∀ t, reach G l u f s t → 0 ≤ net G f t) : ¬ CutsOK G l u := by
  classical
  let p := fun v => if reach G l u f s v then (1:Int) else 0
  have eq : ∀ e, low G l u p e = f e * (p (G.dst e) - p (G.src e)) := by
    intro e;have b := hf e
    by_cases ha : reach G l u f s (G.src e)
    · by_cases hb : reach G l u f s (G.dst e)
      · simp [low,p,ha,hb]
      · have hu : ¬ f e < u e := fun lt => hb (extend ha ⟨e,Or.inl ⟨rfl,rfl,lt⟩⟩)
        have he : u e=f e := by omega
        simp [low,p,ha,hb,he]
    · by_cases hb : reach G l u f s (G.dst e)
      · have hl : ¬ l e < f e := fun lt => ha (extend hb ⟨e,Or.inr ⟨rfl,rfl,lt⟩⟩)
        have he : l e=f e := by omega
        simp [low,p,ha,hb,he]
      · simp [low,p,ha,hb]
  have hm : ∀ v, 0 ≤ p v * net G f v := by
    intro v;unfold p;split
    · rename_i h;simpa using hne v h
    · simp
  have hp : 0 < p s * net G f s := by simpa [p,self_path] using hs
  have hc := tally_strict G.verts (fun _ => 0) (fun v => p v * net G f v)
    hm s (G.vc s) hp
  rw [tally_zero _ (fun _ => 0) (by simp),balance_dual] at hc
  intro h
  have hh := h p (by intro v;unfold p;split <;> omega)
  rw [tally_eq _ _ _ (fun e _ => eq e)] at hh;omega

theorem integer_circulation [DecidableEq E] (G : Net V E) (l u : E → Int)
    (hl : ∀ e, l e ≤ u e) (h : CutsOK G l u) :
    ∃ f, bounds l u f ∧ balanced G f := by
  obtain ⟨f,hf,hmin⟩ := small_burden G l u hl
  refine ⟨f,hf,?_⟩
  apply Classical.byContradiction; intro hn
  obtain ⟨s,hs⟩ := positive_vertex G f hn
  refine blocked_cut G l u f hf s hs ?_ h
  intro t ht
  obtain ⟨n,hp⟩ := ht
  obtain ⟨g,hg,hnet,_⟩ := path_lift G l u f hf s t n hp
  have hm := hmin g hg
  by_cases hh : net G f t < 0
  · have := decrease G f g s t hs hh hnet;omega
  · omega

theorem scaled_cuts (G : Net V E) (l u F : E → Int) (D : Int) (hd : 0 < D)
    (hb : bounds (fun e => D*l e) (fun e => D*u e) F) (hf : balanced G F) :
    CutsOK G l u := by
  intro p hp
  have hh : ∀ e, D * low G l u p e ≤ F e * (p (G.dst e) - p (G.src e)) := by
    intro e; have hlo : D*l e ≤ F e ∧ F e ≤ D*u e := hb e
    rcases hp (G.dst e) with ha|ha <;> rcases hp (G.src e) with hy|hy <;>
      simp [low,ha,hy] <;> grind
  have h := tally_mono G.edges _ _ hh
  rw [tally_mul,← balance_dual,tally_zero G.verts (fun v => p v * net G F v) (by intro v _;rw [hf v];simp)] at h
  apply Int.le_of_mul_le_mul_left _ hd; simpa using h

theorem hoffman [DecidableEq E] (G : Net V E) (l u : E → Int) (hl : ∀ e, l e ≤ u e) :
    CutsOK G l u ↔ ∃ f, bounds l u f ∧ balanced G f := by
  constructor
  · exact integer_circulation G l u hl
  · rintro ⟨f,hf,h⟩; exact scaled_cuts G l u f 1 (by decide) (by simpa using hf) h

end Interface
