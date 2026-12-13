import TwoSingleArithmetic

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TraceStop

variable {x y : ℝ} {G T : Finset ℝ} {m p t k i : ℕ} {v : Fin p → ℝ}

def closesAt (x : ℝ) (T : Finset ℝ) (t : ℕ) :=
  stripDigit x t=0 ∨ stripDigit x t∈T ∨ ∃ i<t,stripDigit x t=stripDigit x i

theorem path_taken (hg : CutsIn G) (hf : Forward G) (hx : x∈G)
    (hs : T⊆G) (h : ∀ i<t,¬closesAt x T i) : T.card+t≤G.card := by
  have hh (i : ℕ) (hi : i<t) : stripDigit x i∈G \ T := by
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp (wall_orbit hg hf hx i)).resolve_left
      (fun he => h i hi (Or.inl he)),fun he => h i hi (Or.inr (Or.inl he))⟩
  have hc : (Finset.range t).card≤(G \ T).card := by
    apply Finset.card_le_card_of_injOn (stripDigit x) (fun i hi => hh i (Finset.mem_range.mp hi))
    intro i hi j hj he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (h j (Finset.mem_range.mp hj) (Or.inr (Or.inr ⟨i,hl,he.symm⟩))).elim
    · exact hl
    exact (h i (Finset.mem_range.mp hi) (Or.inr (Or.inr ⟨j,hl,he⟩))).elim
  rw [Finset.card_range,Finset.card_sdiff_of_subset hs] at hc
  have hv := Finset.card_le_card hs
  omega

theorem path_stops (hg : CutsIn G) (hf : Forward G) (hx : x∈G)
    (hs : T⊆G) : ∃ t,T.card+t≤G.card ∧ closesAt x T t := by
  classical
  have he : ∃ t,closesAt x T t := by
    by_contra! h
    have hh := path_taken hg hf hx hs (fun i (_ : i<G.card+1) => h i)
    omega
  exact ⟨_,path_taken hg hf hx hs (fun _ hi => Nat.find_min he hi),Nat.find_spec he⟩

def pastTraces (v : Fin p → ℝ) (m : ℕ) :=
  partialOrbit (Finset.univ.image v) (m+1)

def jointTrace (v : Fin p → ℝ) (m : ℕ) :=
  ∃ G,CutsIn G ∧ Forward G ∧ G.card≤m ∧ ∀ i,v i∈G

theorem path_lift (hg : CutsIn G) (hf : Forward G) (hm : G.card≤m)
    (hv : ∀ i,v i∈G) :
    pastTraces v m⊆G ∧ Forward (pastTraces v m) ∧ ∀ i,v i∈pastTraces v m := by
  have hh : Finset.univ.image v⊆G := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hv i
  have hs : pastTraces v m⊆G := partial_bound hg hf hh
  refine ⟨hs,partial_closed (Nat.succ_le_succ ((Finset.card_le_card hs).trans hm)),fun i => ?_⟩
  exact partial_contains (fun y hy => hg y (hh hy)) _ (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,rfl⟩)

theorem peel_trace {v : Fin (p+1) → ℝ} (h : jointTrace v m) :
    ∃ t≤m,jointTrace (Fin.tail v) (m-t) ∧
      (pastTraces (Fin.tail v) m).card+t≤m ∧ v 0∈Set.Ioo (0:ℝ) 1 ∧
      closesAt (v 0) (pastTraces (Fin.tail v) m) t := by
  obtain ⟨G,hg,hf,hm,hv⟩ := h
  obtain ⟨hs,ht,he⟩ := path_lift hg hf hm (v:=Fin.tail v) (fun i => hv i.succ)
  obtain ⟨t,hc,hh⟩ := path_stops hg hf (hv 0) hs
  exact ⟨t,by omega,⟨pastTraces (Fin.tail v) m,partial_in _ _,ht,by omega,he⟩,hc.trans hm,hg _ (hv 0),hh⟩

end TraceStop

section TraceHead

variable {x y : ℝ} {G T : Finset ℝ} {m p t k i : ℕ} {v : Fin p → ℝ}

theorem path_card_union {α β : Type} [DecidableEq β] {F : Finset α} {g : α → Finset β}
    {b : ℕ} (h : ∀ i∈F,(g i).card≤b) : (F.biUnion g).card≤F.card*b := by
  refine Finset.card_biUnion_le.trans ?_
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ h

def linksTo (T : Finset ℝ) (t : ℕ) :=
  (insert 0 T : Finset ℝ).biUnion fun y => (Finset.range (2^t)).image
    (fun j : ℕ => (j+y)/(2:ℝ)^t)

def selfLinks (t : ℕ) := (Finset.range t).biUnion fun i => lattice (2^t-2^i)
def traceHeads (T : Finset ℝ) (t : ℕ) := linksTo T t ∪ selfLinks t

theorem trace_size (T : Finset ℝ) (t : ℕ) :
    (traceHeads T t).card≤(T.card+t+1)*2^t := by
  have hh : (linksTo T t).card≤(T.card+1)*2^t := by
    apply le_trans _ (Nat.mul_le_mul_right _ (Finset.card_insert_le 0 T))
    apply path_card_union
    intro i _
    exact Finset.card_image_le.trans (Finset.card_range _).le
  have hs : (selfLinks t).card≤t*2^t := by
    refine le_trans (path_card_union (F:=Finset.range t) (b:=2^t)
      (g:=fun i => lattice (2^t-2^i)) (fun i _ => (lattice_size _).trans (Nat.sub_le _ _))) ?_
    rw [Finset.card_range]
  apply le_trans (Finset.card_union_le _ _) ((Nat.add_le_add hh hs).trans _)
  exact le_of_eq (by ring)

theorem link_value (hx : x∈Set.Ioo (0:ℝ) 1)
    (hy : stripDigit x t=0 ∨ stripDigit x t∈T) : x∈linksTo T t := by
  have hh : 0≤(2:ℝ)^t*x := mul_nonneg (by positivity) hx.1.le
  have he : ⌊(2:ℝ)^t*x⌋₊<(2:ℕ)^t := (Nat.floor_lt hh).mpr (by
    push_cast;exact mul_lt_of_lt_one_right (by positivity) hx.2)
  refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert.mpr hy,
    Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr he,?_⟩⟩
  rw [←Int.floor_toNat,←Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hh)]
  unfold stripDigit
  field_simp
  ring

theorem trace_head (hx : x∈Set.Ioo (0:ℝ) 1)
    (h : closesAt x T t) : x∈traceHeads T t := by
  rcases h with he|he|⟨i,hi,he⟩
  · exact Finset.mem_union_left _ (link_value hx (Or.inl he))
  · exact Finset.mem_union_left _ (link_value hx (Or.inr he))
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩)
  have hp : (2:ℕ)^i<2^t := pow_lt_pow_right₀ (by norm_num) hi
  apply scaled_member (Nat.sub_pos_of_lt hp) hx
  refine ⟨⌊(2:ℝ)^t*x⌋-⌊(2:ℝ)^i*x⌋,?_⟩
  rw [Nat.cast_sub hp.le]
  push_cast
  unfold stripDigit at he
  linarith only [he]

end TraceHead

section TraceList

variable {x y : ℝ} {G T : Finset ℝ} {m p t k i : ℕ} {v : Fin p → ℝ}

open Classical in
def addTrace (v : Fin p → ℝ) (m t : ℕ) : Finset (Fin (p+1) → ℝ) :=
  if (pastTraces v m).card+t≤m then
    (traceHeads (pastTraces v m) t).image (fun x => Fin.cons x v)
  else ∅

theorem trace_attach (v : Fin p → ℝ) (m t : ℕ) :
    (addTrace v m t).card≤(m+1)*2^t := by
  unfold addTrace
  split
  · rename_i hh
    exact Finset.card_image_le.trans ((trace_size _ _).trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hh)))
  simp

def traceAllowance (p m : ℕ) := (m+1)^(2*p)*2^m

theorem trace_step (ht : t≤m) (p : ℕ) :
    traceAllowance p (m-t)*((m+1)*2^t)≤(m+1)^(2*p+1)*2^m := by
  have he : (m-t+1)^(2*p)≤(m+1)^(2*p) :=
    Nat.pow_le_pow_left (by omega) _
  unfold traceAllowance
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he))
  rw [pow_succ,show (2:ℕ)^m=2^(m-t)*2^t by rw [←pow_add,Nat.sub_add_cancel ht]]
  exact le_of_eq (by ring)

theorem trace_cover (p m : ℕ) :
    ∃ S : Finset (Fin p → ℝ),S.card≤traceAllowance p m ∧
      ∀ v,jointTrace v m → v∈S := by
  classical
  induction p generalizing m with
  | zero =>
    refine ⟨{fun _ => 0},?_,fun v _ => Finset.mem_singleton.mpr (funext (fun i => Fin.elim0 i))⟩
    simp [traceAllowance,Nat.one_le_pow]
  | succ p ih =>
    choose S hs hc using ih
    let H := fun t => (S (m-t)).biUnion (fun v => addTrace v m t)
    refine ⟨(Finset.range (m+1)).biUnion H,?_,fun v hv => ?_⟩
    · have hh (t : ℕ) (ht : t∈Finset.range (m+1)) :
          (H t).card≤(m+1)^(2*p+1)*2^m := by
        refine le_trans (path_card_union (F:=S (m-t)) (g:=fun v => addTrace v m t)
          (fun v _ => trace_attach v m t)) ?_
        exact (Nat.mul_le_mul_right _ (hs (m-t))).trans
          (trace_step (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) p)
      refine le_trans (path_card_union hh) ?_
      rw [Finset.card_range,traceAllowance,show 2*(p+1)=2*p+1+1 by omega,pow_succ]
      exact le_of_eq (by ring)
    obtain ⟨t,ht,ha,hb,hx,h⟩ := peel_trace hv
    refine Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (Nat.lt_succ_of_le ht),
      Finset.mem_biUnion.mpr ⟨Fin.tail v,hc _ _ ha,?_⟩⟩
    rw [addTrace,ite_eq_left hb]
    exact Finset.mem_image.mpr ⟨_,trace_head hx h,Fin.cons_self_tail v⟩

end TraceList

section WaveBins

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}

def freeCount (n : ℕ) := if n%2=0 then n/2 else 1
def bandCount (k : ℕ) := 2*2^k+1
abbrev WaveCode (n k : ℕ) := Fin (freeCount n) → Fin (bandCount k)

def bandRead (δ : ℝ) (k : ℕ) (u : Fin (bandCount k)) := u.val*(δ*pix k)-δ

theorem band_cover (hd : 0<δ) (k : ℕ) (ha : |a|≤δ) :
    ∃ u,|a-bandRead δ k u|≤δ*pix k := by
  let h := δ*pix k
  have hh : 0<h := mul_pos hd (pix_pos k)
  have hl : 0≤(a+δ)/h := div_nonneg (by linarith only [abs_le.mp ha]) hh.le
  have hv : (bandCount k:ℝ)*h=2*δ+h := by
    unfold bandCount h
    push_cast
    linarith only [congrArg (fun x => δ*x) (pix_mul k)]
  have hn : ⌊(a+δ)/h⌋₊<bandCount k :=
    (Nat.floor_lt hl).mpr ((div_lt_iff₀ hh).mpr (by linarith only [hv,hh,abs_le.mp ha]))
  let u : Fin (bandCount k) := ⟨_,hn⟩
  have hu := (Nat.floor_eq_iff hl).mp (show ⌊(a+δ)/h⌋₊=u.val from rfl)
  refine ⟨u,?_⟩
  change |a-(u.val*h-δ)|≤h
  apply abs_le.mpr
  constructor <;> linarith only [(le_div_iff₀ hh).mp hu.1,(div_lt_iff₀ hh).mp hu.2,hh]

def waveAnchor (v : WaveCode n k) (δ : ℝ) (i : ℕ) :=
  if hn : n%2=0 then
    if hk : i%2=1 ∧ i≤n then bandRead δ k (v ⟨i/2,by rw [freeCount,ite_eq_left hn];omega⟩)
    else 0
  else wallWave n (bandRead δ k (v ⟨0,by rw [freeCount,ite_eq_right hn];decide⟩)) i

theorem even_anchor (hd : 0<δ) (hn : n%2=0) (h : evenShape n e δ) (k : ℕ) :
    ∃ v : WaveCode n k,∀ i,i≤n → |e i-waveAnchor v δ i|≤δ^2+δ*pix k := by
  have hh (j : Fin (freeCount n)) : |e (2*j.val+1)|≤δ := by
    have hj : j.val<freeCount n := j.isLt
    have hz : j.val<n/2 := hj.trans_eq (show freeCount n=n/2 by rw [freeCount,ite_eq_left hn])
    exact h.1 _ (by omega)
  choose v hv using fun j => band_cover hd k (hh j)
  refine ⟨v,fun i hi => ?_⟩
  rw [waveAnchor,dite_eq_left hn]
  split
  · rename_i he
    have ha := hv ⟨i/2,by rw [freeCount,ite_eq_left hn];omega⟩
    rw [show 2*(⟨i/2,by rw [freeCount,ite_eq_left hn];omega⟩ : Fin (freeCount n)).val+1=i
      from show 2*(i/2)+1=i by omega] at ha
    exact ha.trans (le_add_of_nonneg_left (sq_nonneg δ))
  rw [sub_zero]
  exact (h.2.1 i hi (by omega)).trans (le_add_of_nonneg_right (mul_pos hd (pix_pos k)).le)

end WaveBins

section AnchorNet

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}

theorem wave_distance (hi : i≤n) (a b : ℝ) :
    |wallWave n a i-wallWave n b i|≤ |a-b| := by
  have hh : wallWave n a i-wallWave n b i=wallWave n (a-b) i := by
    unfold wallWave alternating;ring
  rw [hh]
  exact (wave_amplitude hi _).1

theorem odd_anchor (hd : 0<δ) (hn : n%2≠0) (h : oddShape n e δ) (k : ℕ) :
    ∃ v : WaveCode n k,∀ i,i≤n → |e i-waveAnchor v δ i|≤δ^2+δ*pix k := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨u,hu⟩ := band_cover hd k ha
  refine ⟨fun _ => u,fun i hi => ?_⟩
  rw [waveAnchor,dite_eq_right hn]
  exact (abs_sub_le _ (wallWave n a i) _).trans
    (add_le_add (he i hi) ((wave_distance hi _ _).trans hu))

theorem shape_anchors (hd : 0<δ) (h : wallShape n e δ) (k : ℕ) :
    ∃ v : WaveCode n k,∀ i,i≤n → |e i-waveAnchor v δ i|≤δ^2+δ*pix k := by
  unfold wallShape at h
  split at h
  · exact even_anchor hd (by assumption) h k
  exact odd_anchor hd (by assumption) h k

theorem shape_band (hd : unitPt δ) (h : wallShape n e δ) (hi : i≤n) :
    |e i|≤2*δ := by
  unfold wallShape at h
  split at h
  · exact (h.1 i hi).trans (by linarith only [hd.1])
  obtain ⟨a,ha,hh⟩ := h
  have ht := (wave_amplitude hi a).1.trans ha
  apply abs_le.mpr
  constructor <;> nlinarith only [abs_le.mp ht,abs_le.mp (hh i hi),hd.1,hd.2]

def coreCuts (z : ℕ → ℝ) (n : ℕ) : Fin (n-1) → ℝ := fun i => z (i.val+1)

theorem walls_growth (h : orderWalls G z n) (hi : i<j) (hj : j≤n) : z i<z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (show i≤j by omega).eq_or_lt with rfl|hl
    · exact h.2.2.2 _ hj
    exact (ih hl (by omega)).trans (h.2.2.2 _ hj)

theorem walls_member (h : orderWalls G z n) (i : Fin (n-1)) : coreCuts z n i∈G := by
  have hl : z 0<z (i.val+1) := walls_growth h (by omega) (by omega)
  have hu : z (i.val+1)<z n := walls_growth h (by omega) le_rfl
  rw [h.1] at hl
  rw [h.2.1] at hu
  exact ((h.2.2.1 _ (by omega : i.val+1≤n)).resolve_left hl.ne').resolve_left hu.ne

end AnchorNet

section TraceRead

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {J H I M K U : Type} [Fintype J] [Fintype H] [Fintype M] [Fintype K] [Fintype U]
variable {W : Action → Fog J H} {s : I → Bool} {g : ℝ → ℝ}

abbrev TraceCode (n k : ℕ) := (Fin (n-1) → ℝ) × WaveCode n k

def alignedTrace (n k : ℕ) (δ : ℝ) (f : ℝ → ℝ) (c : TraceCode n k) :=
  ∀ i,unitPt (c.1 i) ∧
    |ripple (f (c.1 i))-bottom true n (i.val+1)|≤2*δ ∧
    |ripple (f (c.1 i))-bottom true n (i.val+1)-waveAnchor c.2 δ (i.val+1)|≤δ^2+δ*pix k

def traceBudget (n k m : ℕ) := traceAllowance (n-1) m*(bandCount k)^(freeCount n)

theorem trace_universe (n k m : ℕ) :
    ∃ S : Finset (TraceCode n k),S.card≤traceBudget n k m ∧
      ∀ c : TraceCode n k,jointTrace c.1 m → c∈S := by
  obtain ⟨S,hs,hc⟩ := trace_cover (n-1) m
  refine ⟨S ×ˢ Finset.univ,?_,fun c h => Finset.mem_product.mpr ⟨hc _ h,Finset.mem_univ _⟩⟩
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ hs

theorem trace_read (hw : linearAxis W f) (hb : Function.Surjective s)
    (hn : 2≤n) (hk : Fintype.card K=n+1) (hd : δ∈Set.Ioc (0:ℝ) 1)
    (hs : δ≤stepSize n/25) (k : ℕ)
    (ht : fogFits true (W ∘ axisAt s) M K U
      (tubeCost f n (δ^2/(16*n*denom true n)))) :
    ∃ c : TraceCode n k,jointTrace c.1 (Fintype.card M) ∧ alignedTrace n k δ (unitLine f) c := by
  have hv := schedule_needed hw hb hn hk ⟨hd.1.le,hd.2⟩ hs ht
  obtain ⟨G,hg,hr,z,hz,h⟩ := (joint_schedule hd.1.le).mpr hv
  obtain ⟨v,hv⟩ := shape_anchors hd.1 h k
  refine ⟨(coreCuts z n,v),⟨G,hg,hr.2 rfl,(Nat.le_succ _).trans hr.1,walls_member hz⟩,fun i => ?_⟩
  have hi : i.val+1≤n := by omega
  exact ⟨listed_unit hg (hz.2.2.1 _ hi),
    shape_band ⟨hd.1.le,hd.2⟩ h hi,hv _ hi⟩

theorem trace_close {c : TraceCode n k} (hf : alignedTrace n k δ f c)
    (hg : alignedTrace n k δ g c) (i : Fin (n-1)) :
    |f (c.1 i)-g (c.1 i)|≤δ^2+δ*pix k := by
  have ha := abs_le.mp (hf i).2.2
  have hb := abs_le.mp (hg i).2.2
  unfold ripple at ha hb
  exact abs_le.mpr ⟨by linarith only [ha,hb],by linarith only [ha,hb]⟩

end TraceRead

end Feedback

#print axioms Feedback.path_taken
#print axioms Feedback.path_stops
#print axioms Feedback.path_lift
#print axioms Feedback.peel_trace
#print axioms Feedback.path_card_union
#print axioms Feedback.trace_size
#print axioms Feedback.link_value
#print axioms Feedback.trace_head
#print axioms Feedback.trace_attach
#print axioms Feedback.trace_step
#print axioms Feedback.trace_cover
#print axioms Feedback.band_cover
#print axioms Feedback.even_anchor
#print axioms Feedback.wave_distance
#print axioms Feedback.odd_anchor
#print axioms Feedback.shape_anchors
#print axioms Feedback.shape_band
#print axioms Feedback.walls_growth
#print axioms Feedback.walls_member
#print axioms Feedback.trace_universe
#print axioms Feedback.trace_read
#print axioms Feedback.trace_close
