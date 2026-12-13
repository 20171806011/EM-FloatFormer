import TwoTypicalLower

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section BudgetDepth

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

def freeFlag (n i : ℕ) : ℕ :=
  if n%2=0 then (if i%2=1 then 1 else 0) else (if i=1 then 1 else 0)

def wallDepth (n i k c : ℕ) := if freeFlag n i=1 then k+c else 2*k+c

theorem slots_even (p : ℕ) :
    (∑ i∈Finset.range p,if (i+1)%2=1 then 1 else 0 : ℕ)=(p+1)/2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,ih]
    split <;> omega

theorem slots_odd (hp : 0<p) :
    (∑ i∈Finset.range p,if i+1=1 then 1 else 0 : ℕ)=1 := by
  simpa using (show (∑ i∈Finset.range p,if i=0 then 1 else 0 : ℕ)=1 by simp [hp])

theorem free_sum (hn : 2≤n) :
    (∑ i∈Finset.range (n-1),freeFlag n (i+1))=freeCount n := by
  by_cases h : n%2=0
  · simp only [freeFlag,freeCount,ite_eq_left h]
    rw [slots_even,Nat.sub_add_cancel (by omega : 1≤n)]
  simp only [freeFlag,freeCount,ite_eq_right h]
  exact slots_odd (by omega)

theorem depth_split (n i k c : ℕ) :
    wallDepth n i k c+freeFlag n i*k=2*k+c := by
  unfold wallDepth freeFlag
  split_ifs <;> simp_all <;> omega

theorem depth_sum (hn : 2≤n) (k c : ℕ) :
    (∑ i∈Finset.range (n-1),wallDepth n (i+1) k c)=streamSlope n*k+(n-1)*c := by
  have hh := Finset.sum_congr (s₁:=Finset.range (n-1)) rfl
    (fun i _ => depth_split n (i+1) k c)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,free_sum hn,Finset.sum_const,
    Finset.card_range,smul_eq_mul] at hh
  apply Nat.add_right_cancel (m:=freeCount n*k)
  rw [hh]
  have he := congrArg (fun t => t*k) (slope_count hn).1
  rw [add_mul] at he
  calc
    _ = 2*(n-1)*k+(n-1)*c := by ring
    _ = _ := by rw [←he];ring

def depthExtra (n : ℕ) := Nat.log2 (80*n)+1

theorem depth_room (n : ℕ) : 80*(n:ℝ)*pix (depthExtra n)≤1 := by
  have hh : 80*(n:ℝ)≤2^depthExtra n := by
    unfold depthExtra
    exact_mod_cast (Nat.lt_log2_self (n:=80*n)).le
  exact (mul_le_mul_of_nonneg_right hh (pix_pos _).le).trans_eq (pix_mul _)

theorem pixel_product (k c : ℕ) : pix (k+c)=pix k*pix c := by
  unfold pix
  rw [pow_add,one_div_mul_one_div]

end BudgetDepth

section WallAccuracy

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

def cutAccuracy (n i k : ℕ) := 8*pix (wallDepth n i k (depthExtra n))

theorem single_precision (hn : 2≤n) (k : ℕ) :
    8*pix (k+depthExtra n)≤pix k/(10*n) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rw [pixel_product,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (depth_room n) (pix_pos k).le]

theorem rough_accuracy (hn : 2≤n) (i k : ℕ) :
    cutAccuracy n i k≤pix k/(10*n) := by
  refine le_trans (mul_le_mul_of_nonneg_left (pix_le ?_) (by norm_num : (0:ℝ)≤8))
    (single_precision hn k)
  unfold wallDepth
  split <;> omega

theorem exact_accuracy (hn : 2≤n) (hi : freeFlag n i=0) (k : ℕ) :
    cutAccuracy n i k≤pix k^2 := by
  have hh : 1≤10*(n:ℝ) := by linarith only [show (2:ℝ)≤n by exact_mod_cast hn]
  rw [cutAccuracy,wallDepth,hi,ite_eq_right (by decide)]
  have he : pix (2*k)=pix k^2 := by rw [two_mul,pixel_product,pow_two]
  exact (single_precision hn _).trans ((div_le_self (pix_pos _).le hh).trans_eq he)

theorem slack_accuracy (hn : 2≤n) (k : ℕ) : pix k/(10*n)≤pix k/2 :=
  div_le_div_of_nonneg_left (pix_pos _).le (by norm_num)
    (by linarith only [show (2:ℝ)≤n by exact_mod_cast hn])

def tameEdits (n k : ℕ) (w : ℕ → ℝ) :=
  w 0=0 ∧ w n=0 ∧ ∀ i,i≤n → |w i|≤pix k

def readsEdits (n k : ℕ) (w e : ℕ → ℝ) :=
  ∀ i,i≤n → |e i-w i|≤cutAccuracy n i k

theorem reads_band (hn : 2≤n) (hw : tameEdits n k w) (hr : readsEdits n k w e)
    (hi : i≤n) : |e i|≤2*pix k := by
  have hh := (hr _ hi).trans ((rough_accuracy hn i k).trans (slack_accuracy hn _))
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (hw.2.2 _ hi),pix_pos k]

end WallAccuracy

section EditedGate

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

def editedPoint (f : ℝ → ℝ) (n i : ℕ) (t : ℝ) :=
  pullMark f ((bottom true n i+t+1)/2)

def editedGate (f : ℝ → ℝ) (n k i : ℕ) (t : ℝ) :=
  roundedGate (editedPoint f n i t) (wallDepth n i k (depthExtra n))

def editedPath (f : ℝ → ℝ) (n k i : ℕ) (t : ℝ) :=
  cutOrbit (editedPoint f n i t) (wallDepth n i k (depthExtra n))

def roomFor (n k : ℕ) := 2≤n ∧ pix k≤stepSize n/100

theorem point_exists (hf : dial f) (h : roomFor n k) (hl : 0< i) (hi : i<n)
    (ht : |t|≤pix k) :
    editedPoint f n i t∈Set.Ioo (0:ℝ) 1 ∧
    ripple (f (editedPoint f n i t))=bottom true n i+t := by
  have ha := cuts_apart h.1 hl hi.le
  have hb := cuts_apart h.1 hi le_rfl
  rw [start_bottom] at ha
  rw [end_bottom (show 0<n by omega)] at hb
  have hw : (bottom true n i+t+1)/2∈Set.Ioo (0:ℝ) 1 := by
    constructor <;> linarith only [ha,hb,h.2,abs_le.mp ht,pix_pos k]
  obtain ⟨hp,he⟩ := pullMark_in hf ⟨hw.1.le,hw.2.le⟩
  unfold editedPoint
  refine ⟨⟨hp.1.lt_of_ne (fun hh => ?_),hp.2.lt_of_ne (fun hh => ?_)⟩,?_⟩
  · rw [←hh,hf.2.2.1] at he
    exact hw.1.ne he
  · rw [hh,hf.2.2.2] at he
    exact hw.2.ne he.symm
  rw [he,ripple];ring

theorem gate_listed (hf : dial f) (h : roomFor n k) (hl : 0< i) (hi : i<n)
    (ht : |t|≤pix k) :
    Listed (editedPath f n k i t) (editedGate f n k i t) := by
  have hp := (point_exists hf h hl hi ht).1
  exact (Finset.mem_insert.mp (rounded_included hp.1.le hp.2 _)).imp_right Or.inr

theorem gate_precision (hf : dial f) (hs : slopeCap f 4)
    (h : roomFor n k) (hl : 0< i) (hi : i<n) (ht : |t|≤pix k) :
    |ripple (f (editedGate f n k i t))-bottom true n i-t|≤cutAccuracy n i k := by
  obtain ⟨hp,he⟩ := point_exists hf h hl hi ht
  have hx : unitPt (editedGate f n k i t) := listed_unit (orbit_inside _ _)
    (gate_listed hf h hl hi ht)
  have hh := hs.2 ⟨_,hx⟩ ⟨_,⟨hp.1.le,hp.2.le⟩⟩
  have hv := rounded_distance (editedPoint f n i t) (wallDepth n i k (depthExtra n))
  change |f (editedGate f n k i t)-f (editedPoint f n i t)|≤
    4*|editedGate f n k i t-editedPoint f n i t| at hh
  change 0≤editedPoint f n i t-editedGate f n k i t ∧
    editedPoint f n i t-editedGate f n k i t≤pix (wallDepth n i k (depthExtra n)) at hv
  rw [abs_sub_comm (editedGate f n k i t),abs_of_nonneg hv.1] at hh
  unfold cutAccuracy
  unfold ripple at he ⊢
  apply abs_le.mpr
  constructor <;> linarith only [he,abs_le.mp hh,hv.2]

end EditedGate

section EditedWalls

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

def compiledGrid (f : ℝ → ℝ) (n k : ℕ) (w : ℕ → ℝ) :=
  (Finset.range (n-1)).biUnion fun i => editedPath f n k (i+1) (w (i+1))

def compiledWall (f : ℝ → ℝ) (n k : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  if i=0 then 0 else if i=n then 1 else editedGate f n k i (w i)

def initialNames (n k : ℕ) := streamSlope n*k+(n-1)*depthExtra n+1

theorem compiled_inside (f : ℝ → ℝ) (n k : ℕ) (w : ℕ → ℝ) : CutsIn (compiledGrid f n k w) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  exact orbit_inside _ _ _ hi

theorem compiled_forward (f : ℝ → ℝ) (n k : ℕ) (w : ℕ → ℝ) : Forward (compiledGrid f n k w) := by
  intro x hx
  obtain ⟨i,hi,hh⟩ := Finset.mem_biUnion.mp hx
  exact (orbit_forward _ _ _ hh).imp_right (fun h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩)

theorem compiled_route (hn : 2≤n) (f : ℝ → ℝ) (w : ℕ → ℝ) (hm : initialNames n k≤m) :
    routeDomain true (compiledGrid f n k w) m := by
  refine ⟨le_trans (Nat.succ_le_succ ?_) hm,fun _ => compiled_forward _ _ _ _⟩
  rw [←depth_sum hn]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => orbit_capacity _ _))

theorem compiled_middle (hl : 0< i) (hi : i<n) (f : ℝ → ℝ) (w : ℕ → ℝ) (k : ℕ) :
    compiledWall f n k w i=editedGate f n k i (w i) := by
  rw [compiledWall,ite_eq_right hl.ne',ite_eq_right hi.ne]

theorem compiled_listed (hf : dial f) (h : roomFor n k) (hw : tameEdits n k w)
    (hi : i≤n) : Listed (compiledGrid f n k w) (compiledWall f n k w i) := by
  have hn := h.1
  by_cases hl : i=0
  · exact Or.inl (by simp [compiledWall,hl])
  rcases hi.eq_or_lt with he|he
  · exact Or.inr (Or.inl (by rw [compiledWall,ite_eq_right hl,ite_eq_left he]))
  rw [compiled_middle (by omega) he]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  have hv := gate_listed hf h (by omega) he (hw.2.2 _ hi)
  exact hv.imp_right (Or.imp_right (fun hp => Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_range.mpr (by omega),hp⟩))

theorem compiled_error (hf : dial f) (hs : slopeCap f 4) (h : roomFor n k)
    (hw : tameEdits n k w) :
    readsEdits n k w (wallShift f (compiledWall f n k w) n) := by
  intro i hi
  have hn := h.1
  have hp : 0≤cutAccuracy n i k := mul_nonneg (by norm_num) (pix_pos _).le
  by_cases hl : i=0
  · simpa only [wallShift,hl,compiledWall,ite_true,hf.2.2.1,hw.1,start_bottom,ripple,
      mul_zero,zero_sub,sub_self,sub_zero,abs_zero] using hp
  rcases hi.eq_or_lt with he|he
  · subst i
    rw [wallShift,compiledWall,ite_eq_right hl,ite_eq_left rfl,hf.2.2.2,hw.2.1,
      end_bottom (by omega),show ripple 1=1 by norm_num [ripple],sub_self,sub_zero,abs_zero]
    exact hp
  rw [wallShift,compiled_middle (by omega) he]
  exact gate_precision hf hs h (by omega) he (hw.2.2 _ hi)

end EditedWalls

section EditedOrder

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

theorem compiled_order (hf : dial f) (hs : slopeCap f 4) (h : roomFor n k)
    (hw : tameEdits n k w) : orderWalls (compiledGrid f n k w) (compiledWall f n k w) n := by
  have hn := h.1
  have hh := compiled_error hf hs h hw
  have hu (i : ℕ) (hi : i≤n) : unitPt (compiledWall f n k w i) :=
    listed_unit (compiled_inside _ _ _ _) (compiled_listed hf h hw hi)
  refine ⟨by simp [compiledWall],by simp [compiledWall,show n≠0 by omega],
    fun _ hi => compiled_listed hf h hw hi,fun i hi => ?_⟩
  have hl := abs_le.mp (reads_band hn hw hh hi.le)
  have ht := abs_le.mp (reads_band hn hw hh (show i+1≤n from hi))
  by_contra! he
  have hv := hf.1.monotoneOn (hu _ hi) (hu _ hi.le) he
  unfold wallShift ripple at hl ht
  linarith only [hl,ht,hv,h.2,pix_pos k,cuts_min_step hn i]

theorem compiled_corridor (hf : dial f) (hs : slopeCap f 4) (h : roomFor n k)
    (hm : initialNames n k≤m) (hw : tameEdits n k w)
    (he : wallShape n (wallShift f (compiledWall f n k w) n) (pix k)) :
    ∃ G,CutsIn G ∧ routeDomain true G m ∧
      ∃ z,orderWalls G z n ∧ wallShape n (wallShift f z n) (pix k) :=
  ⟨_,compiled_inside _ _ _ _,compiled_route h.1 _ _ hm,_,compiled_order hf hs h hw,he⟩

def descending (n k i : ℕ) :=
  if i%2=1 then pix k*((n:ℝ)-i)/(2*n) else 0

theorem descending_band (hn : 2≤n) (k : ℕ) (hi : i≤n) :
    |descending n k i|≤pix k/2 := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hh : (i:ℝ)≤n := by exact_mod_cast hi
  have hv := pix_pos k
  unfold descending
  split
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hh))
      (by positivity)),div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) i)]
  rw [abs_zero]
  positivity

theorem descending_tame (hn : 2≤n) (he : n%2=0) (k : ℕ) :
    tameEdits n k (descending n k) := by
  refine ⟨by simp [descending],by simp [descending,he],fun _ hi => ?_⟩
  exact (descending_band hn k hi).trans (by linarith only [pix_pos k])

theorem descending_gap (i : ℕ) (hi : i%2=1) (k n : ℕ) :
    descending n k i-descending n k (i+2)=pix k/n := by
  have he : (i+2)%2=1 := by omega
  rw [descending,descending,ite_eq_left hi,ite_eq_left he]
  push_cast
  ring

end EditedOrder

section PilotRule

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

theorem descending_shape (hn : 2≤n) (he : n%2=0)
    (h : readsEdits n k (descending n k) e) : wallShape n e (pix k) := by
  rw [wallShape,ite_eq_left he]
  have hh (i : ℕ) (hi : i≤n) := (h i hi).trans (rough_accuracy hn _ _)
  refine ⟨fun i hi => ?_,fun i hi hz => ?_,fun i hi hz => ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (hh i hi),abs_le.mp (descending_band hn k hi),
      slack_accuracy hn k]
  · have hv := (h i hi).trans (exact_accuracy hn (i:=i) (by simp [freeFlag,he,hz]) k)
    simpa only [descending,hz,Nat.zero_ne_one,ite_false,sub_zero] using hv
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht : pix k/(10*n)=(pix k/n)/10 := by ring
  have hu : 0≤pix k/n := div_nonneg (pix_pos _).le hp.le
  linarith only [abs_le.mp (hh i (by omega)),abs_le.mp (hh (i+2) hi),descending_gap i hz k n,
    ht,hu,sq_nonneg (pix k)]

def pilotError (f : ℝ → ℝ) (n k : ℕ) :=
  ripple (f (editedGate f n k 1 0))-bottom true n 1

def pilot (f : ℝ → ℝ) (n k : ℕ) := n/(n-1:ℝ)*pilotError f n k

theorem pilot_size (hf : dial f) (hs : slopeCap f 4) (h : roomFor n k) :
    |pilot f n k|≤pix k := by
  have hn := h.1
  have hh := gate_precision hf hs h (i:=1) (by decide) (by omega)
    (t:=0) (by rw [abs_zero];exact (pix_pos _).le)
  rw [sub_zero] at hh
  have ht : |pilotError f n k|≤pix k/2 :=
    hh.trans ((rough_accuracy hn 1 k).trans (slack_accuracy hn k))
  have he : (2:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ)-1 := by linarith only [he]
  have hv : |(n:ℝ)/(n-1)|≤2 := by
    rw [abs_of_nonneg (by positivity : 0≤(n:ℝ)/(n-1)),div_le_iff₀ hp]
    linarith only [he]
  rw [pilot,abs_mul]
  linarith only [mul_le_mul hv ht (abs_nonneg _) (by norm_num)]

theorem pilot_wave (hn : 2≤n) (ho : n%2≠0) (f : ℝ → ℝ) (k : ℕ) :
    wallWave n (pilot f n k) 1=pilotError f n k := by
  have he : (2:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ)-1 := by linarith only [he]
  have hl : 0<(n:ℝ) := by linarith only [he]
  simp only [wallWave,alternating,pow_one,tension,ite_true,ite_eq_right ho,
    Nat.mod_eq_of_lt (by decide : 1<2),Nat.one_ne_zero,ite_false,Nat.cast_one,pilot]
  field_simp

end PilotRule

section SlopeCompiler

variable {x y a b t δ σ μ B : ℝ} {n i j k m p : ℕ} {e z : ℕ → ℝ} {G : Finset ℝ}
variable {f : ℝ → ℝ}
variable {c : ℕ} {w : ℕ → ℝ}

def corrective (n : ℕ) (a : ℝ) (i : ℕ) :=
  if i=1 then 0 else wallWave n a i

theorem corrective_tame (hn : 2≤n) (ha : |a|≤pix k) :
    tameEdits n k (corrective n a) := by
  refine ⟨by simp [corrective,wallWave,tension_start],
    by simp [corrective,show n≠1 by omega,wallWave,tension_end],fun i hi => ?_⟩
  unfold corrective
  split
  · rw [abs_zero];exact (pix_pos _).le
  exact (wave_amplitude hi a).1.trans ha

theorem corrective_shape (hf : dial f) (hs : slopeCap f 4)
    (h : roomFor n k) (ho : n%2≠0) :
    wallShape n (wallShift f (compiledWall f n k (corrective n (pilot f n k))) n) (pix k) := by
  have hn := h.1
  have ha := pilot_size hf hs h
  have he := compiled_error hf hs h (corrective_tame hn ha)
  rw [wallShape,ite_eq_right ho]
  refine ⟨_,ha,fun i hi => ?_⟩
  by_cases h₁ : i=1
  · subst i
    rw [wallShift,compiled_middle (by decide : 0<1) (by omega),
      show corrective n (pilot f n k) 1=0 by simp [corrective],
      pilot_wave hn ho,pilotError,sub_self,abs_zero]
    exact sq_nonneg _
  have hh := (he i hi).trans (exact_accuracy hn (i:=i) (by simp [freeFlag,ho,h₁]) k)
  simpa only [corrective,ite_eq_right h₁] using hh

theorem cut_synthesis (hf : dial f) (hs : slopeCap f 4)
    (h : roomFor n k) (hm : initialNames n k≤m) :
    ∃ G,CutsIn G ∧ routeDomain true G m ∧
      ∃ z,orderWalls G z n ∧ wallShape n (wallShift f z n) (pix k) := by
  by_cases he : n%2=0
  · have ht := descending_tame h.1 he k
    exact compiled_corridor hf hs h hm ht
      (descending_shape h.1 he (compiled_error hf hs h ht))
  exact compiled_corridor hf hs h hm (corrective_tame h.1 (pilot_size hf hs h))
    (corrective_shape hf hs h he)

end SlopeCompiler

end Feedback

#print axioms Feedback.slots_even
#print axioms Feedback.slots_odd
#print axioms Feedback.free_sum
#print axioms Feedback.depth_split
#print axioms Feedback.depth_sum
#print axioms Feedback.depth_room
#print axioms Feedback.pixel_product
#print axioms Feedback.single_precision
#print axioms Feedback.rough_accuracy
#print axioms Feedback.exact_accuracy
#print axioms Feedback.slack_accuracy
#print axioms Feedback.reads_band
#print axioms Feedback.point_exists
#print axioms Feedback.gate_listed
#print axioms Feedback.gate_precision
#print axioms Feedback.compiled_inside
#print axioms Feedback.compiled_forward
#print axioms Feedback.compiled_route
#print axioms Feedback.compiled_middle
#print axioms Feedback.compiled_listed
#print axioms Feedback.compiled_error
#print axioms Feedback.compiled_order
#print axioms Feedback.compiled_corridor
#print axioms Feedback.descending_band
#print axioms Feedback.descending_tame
#print axioms Feedback.descending_gap
#print axioms Feedback.descending_shape
#print axioms Feedback.pilot_size
#print axioms Feedback.pilot_wave
#print axioms Feedback.corrective_tame
#print axioms Feedback.corrective_shape
#print axioms Feedback.cut_synthesis
