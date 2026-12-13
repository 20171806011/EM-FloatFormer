import TwoVisibility

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section SignalSeparation

variable {r k l : ℕ} {s : Bool} {g w t : Action}

theorem signal_unique (hl : l=signalDepth g k) {e f : Context (live s l)} {a b : Bin l}
    (ha : |(binAim a).val-w.val|≤pix k/16)
    (hb : |(binAim b).val-t.val|≤pix k/16)
    (hd : |signalY g w e.val-signalY g t f.val|≤pix k/8) : e=f ∧ a=b := by
  by_cases hz : l=0
  · clear hl
    subst l
    have he := e.property
    have hf := f.property
    simp only [live,ite_true,Bool.false_eq_true,false_or] at he hf
    exact ⟨Subtype.ext (he.trans hf.symm),Fin.ext (by have h₁ := a.isLt;have h₂ := b.isLt;norm_num at h₁ h₂;omega)⟩
  have hr : pix k<2*g.val*pix l := by
    rw [hl]
    exact depth_away (by rwa [←hl])
  have hg : 0<g.val := by
    by_contra! hn
    linarith only [hr,pix_pos k,mul_nonpos_of_nonpos_of_nonneg hn (pix_pos l).le]
  have he : |heightAt w e.val-heightAt t f.val|≤pix l/4 := by
    rw [signalY,signalY,←mul_sub,abs_mul,abs_of_pos hg] at hd
    apply (mul_le_mul_iff_right₀ hg).mp
    linarith only [hd,hr]
  have hf : e=f := Subtype.ext
    (height_unique (he.trans (by linarith only [pix_zero l])))
  subst f
  have hu : pix k≤pix l := pix_le (hl.trans_le (depth_bound _ _))
  rw [heightAt,heightAt,←mul_sub,abs_mul,sg_abs,one_mul,add_sub_add_left_eq_sub] at he
  exact ⟨rfl,bin_unique (x:=w) (y:=t) (by linarith only [ha,hu])
    (by linarith only [hb,hu]) (by linarith only [he,pix_pos l])⟩

theorem signal_now {x y : Delay r}
    (h : dist (front (signalState g x)) (front (signalState g y))≤pix k/16) :
    |signalY g x.w x.e-signalY g y.w y.e|≤pix k/8 ∧ |x.u.val-y.u.val|≤pix k/2 ∧
    |(x.p 0).val-(y.p 0).val|≤pix k/16 := by
  have hh := (signal_lower g g (x.p 0) (y.p 0) x.u y.u x.w y.w x.e y.e).trans
    (pow_le_pow_left₀ dist_nonneg h 2)
  have hp := pix_pos k
  refine ⟨?_,?_,?_⟩
  all_goals
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [hh,sq_nonneg (pix k),sq_nonneg (x.u.val-y.u.val),
      sq_nonneg (signalY g x.w x.e-signalY g y.w y.e),
      sq_nonneg ((x.p 0).val-(y.p 0).val)]

variable {online : Bool} {x y : List (Pulse r)}

theorem signal_lag_close (h : sameTests online (observed r s g) (pix k/16) x y)
    (i : Fin (r+1)) (ho : online=true ∨ i.val=0) (hi : i.val≤k) :
    |((delayAt s x).p i).val-((delayAt s y).p i).val|≤pix (k-i.val)/16 := by
  let t := List.replicate i.val (silent r)
  have ht : online=true ∨ t=[] := by
    rcases ho with ho|ho
    · exact Or.inl ho
    exact Or.inr (by simp [t,ho])
  have he := (signal_now (x:=delayAt s (t++x)) (y:=delayAt s (t++y)) (h t ht)).2.2
  have hz : pix k=pix (k-i.val)*pix i.val := by
    unfold pix
    rw [one_div_mul_one_div,←pow_add,Nat.sub_add_cancel hi]
  rw [lag_exact s x y i,hz,mul_div_right_comm] at he
  exact (mul_le_mul_iff_left₀ (pix_pos i.val)).mp he

theorem signal_lag_unique (h : sameTests online (observed r s g) (pix k/16) x y)
    (i : Fin (r+1)) {a b : Bin (keep online k i.val)}
    (ha : |(binAim a).val-((delayAt s x).p i).val|≤pix k/16)
    (hb : |(binAim b).val-((delayAt s y).p i).val|≤pix k/16) : a=b := by
  by_cases hz : keep online k i.val=0
  · apply Fin.ext
    have he : 2^keep online k i.val=1 := by rw [hz,pow_zero]
    omega
  have ho : online=true ∨ i.val=0 := by
    by_contra he
    simp only [keep,he,ite_false,not_true_eq_false] at hz
  have ht : keep online k i.val=k-i.val := by rw [keep,ite_eq_left ho]
  have hi : i.val≤k := by omega
  have hh := pix_le (show keep online k i.val≤k by omega)
  have hp := signal_lag_close h i ho hi
  apply bin_unique (x:=(delayAt s x).p i) (y:=(delayAt s y).p i)
  · linarith only [ha,hh]
  · linarith only [hb,hh]
  rw [ht]
  linarith only [hp,pix_pos (k-i.val)]

end SignalSeparation

section SignalWitness

variable {r k l : ℕ} {s online : Bool} {g : Action} {M : Type}

def nominal (u : StartNames r s online k l) : Delay r :=
  ⟨fun i => binAim (u.2.1 i),binAim u.2.2.1,binAim u.2.2.2,u.1.val⟩

def seenWord (u : StartNames r s online k l) :=
  pointWord s (nominal u) (live_enabled u.1) k

theorem nominal_unique {u v : StartNames r s online k l} (hl : l=signalDepth g k)
    (h : sameTests online (observed r s g) (pix k/16) (seenWord u) (seenWord v)) : u=v := by
  obtain ⟨hu,hp,hq,hi⟩ := point_spec (x:=nominal u) (s:=s) (live_enabled u.1) k
  obtain ⟨hv,hr,ht,hj⟩ := point_spec (x:=nominal v) (s:=s) (live_enabled v.1) k
  obtain ⟨hd,ha,_⟩ := signal_now (x:=delayAt s (seenWord u)) (y:=delayAt s (seenWord v))
    (g:=g) (h [] (Or.inr rfl))
  have hu' : u.1.val=(delayAt s (seenWord u)).e := hu
  have hv' : v.1.val=(delayAt s (seenWord v)).e := hv
  rw [←hu',←hv'] at hd
  have hw := signal_unique (e:=u.1) (f:=v.1) (a:=u.2.2.2) (b:=v.2.2.2) hl hq ht hd
  exact Prod.ext hw.1 (Prod.ext (funext fun i => signal_lag_unique h i (hi i) (hj i))
    (Prod.ext (bin_unique hp hr ha) hw.2))

theorem nominal_bound [Fintype M] (hl : l=signalDepth g k)
    (hm : earlyNet M online (observed r s g) (2*(pix k/64))) :
    Fintype.card (StartNames r s online k l)≤Fintype.card M := by
  obtain ⟨rep,hr⟩ := hm
  choose code hc using hr
  refine Fintype.card_le_of_injective (fun u => code (seenWord u)) ?_
  intro u v huv
  change code (seenWord u)=code (seenWord v) at huv
  apply nominal_unique hl
  intro t ht
  have hu := hc (seenWord u) t ht
  have hv := hc (seenWord v) t ht
  rw [huv] at hu
  rw [dist_comm] at hv
  exact (dist_triangle _ _ _).trans ((add_le_add hu hv).trans_eq (by ring))

end SignalWitness

section SignalTargets

def signalAmp (g u w : Action) := √(horizontalAt u^2+(g.val*(2+w.val))^2)

def signalTarget (g u w : Action) (e z : Bool) : V3 :=
  !₂[8*sg z,horizontalAt u,sg z*signalY g w e]

def signedEnd (g u w : Action) (z y : Bool) : V2 :=
  !₂[8*sg z,sg y*signalAmp g u w]

variable (g p u w : Action) (e z y : Bool)

theorem signal_amp_sq : signalAmp g u w^2=horizontalAt u^2+(g.val*(2+w.val))^2 :=
  Real.sq_sqrt (by positivity)

theorem signal_amp_range : 4≤signalAmp g u w ∧ signalAmp g u w<6 := by
  have hu := horizontal_control u
  have hv : g.val*(2+w.val)≤3 := by rw [←signal_abs g w true];exact signal_bound _ _ _
  have h₀ : 0≤g.val*(2+w.val) := by have := g.property.1;have := w.property.1;positivity
  have he := signal_amp_sq g u w
  have hh : 0≤signalAmp g u w := Real.sqrt_nonneg _
  constructor <;> nlinarith only [hu,hv,h₀,hh,he,sq_nonneg (g.val*(2+w.val))]

theorem target_identity : focus (signalFrame g p u w e) z=signalTarget g u w e z := by
  apply PiLp.ext
  intro i
  rw [focus,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases i
  · change (0:ℝ)+sg z*8=8*sg z
    ring
  · change horizontalAt u+sg z*0=horizontalAt u
    ring
  change 0+sg z*signalY g w e=sg z*signalY g w e
  ring

theorem target_norm : ‖lastPair (signalTarget g u w e z)‖=signalAmp g u w := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (show 0≤signalAmp g u w from Real.sqrt_nonneg _),
    plane_energy,signal_amp_sq]
  change horizontalAt u^2+(sg z*signalY g w e)^2=_
  rw [mul_pow,sg_sq,one_mul,←sq_abs (signalY g w e),signal_abs]

theorem signed_identity : projectionAt (signalTarget g u w e z) y=signedEnd g u w z y := by
  rw [projectionAt,target_norm]
  rfl

theorem before_tip {r : ℕ} (s : Bool) (x : List (Pulse r)) (r' : Bool) :
    middleImage (observed r s g) (x,r')=signalTarget g (delayAt s x).u (delayAt s x).w
      (delayAt s x).e r' := target_identity _ _ _ _ _ _

theorem after_tip {r : ℕ} (s : Bool) (x : List (Pulse r)) (z y : Bool) :
    finalImage (observed r s g) ((x,z),y)=signedEnd g (delayAt s x).u (delayAt s x).w z y := by
  simp only [finalImage,before_tip,signed_identity]

end SignalTargets

section TiltUnique

variable {k : ℕ} {e f z t y i : Bool} {u v w q g : Action}

theorem tilt_unique (h : dist (signalTarget g u w e z) (signalTarget g v q f t)≤pix k/8) :
    z=t ∧ |u.val-v.val|≤pix k/2 ∧ |signalY g w e-signalY g q f|≤pix k/8 := by
  have hp : 0≤pix k/8 := by have := pix_pos k;positivity
  have he := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_three] at he
  change (8*sg z-8*sg t)^2+(horizontalAt u-horizontalAt v)^2+
    (sg z*signalY g w e-sg t*signalY g q f)^2≤_ at he
  have hv := pow_le_pow_left₀ hp (show pix k/8≤1 by linarith only [pix_zero k]) 2
  have ht : z=t := sign_kept (by
    linarith only [he,hv,sq_nonneg (horizontalAt u-horizontalAt v),
      sq_nonneg (sg z*signalY g w e-sg t*signalY g q f)])
  subst t
  rw [sub_self,←mul_sub,mul_pow,sg_sq,one_mul,horizontalAt,horizontalAt,
    add_sub_add_left_eq_sub] at he
  have hu := sq_nonneg (u.val-v.val)
  have hh := sq_nonneg (signalY g w e-signalY g q f)
  have hb := sq_nonneg (pix k)
  refine ⟨rfl,?_,?_⟩
  all_goals
    rw [←sq_le_sq₀ (abs_nonneg _) (by linarith only [hp]),sq_abs]
    linarith only [he,hh,hu,hb]

theorem tilt_shift (u v w q : Action) : 8*(u.val-v.val)≤
    12*|signalAmp g u w-signalAmp g v q|+6*|w.val-q.val| := by
  obtain ⟨ha,hb⟩ := signal_amp_range g u w
  obtain ⟨hc,hd⟩ := signal_amp_range g v q
  by_cases hu : u.val≤v.val
  · linarith only [hu,abs_nonneg (signalAmp g u w-signalAmp g v q),abs_nonneg (w.val-q.val)]
  have hx := mul_le_mul (le_abs_self (signalAmp g u w-signalAmp g v q))
    (show signalAmp g u w+signalAmp g v q≤12 by linarith only [hb,hd])
    (by linarith only [ha,hc]) (abs_nonneg _)
  have hy := mul_le_mul (neg_le_abs (w.val-q.val))
    (show 4+w.val+q.val≤6 by linarith only [action_range w,action_range q])
    (by linarith only [action_range w,action_range q]) (abs_nonneg _)
  have hz := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu))
    (add_nonneg (action_range u).1 (action_range v).1)
  have h₁ := signal_amp_sq g u w
  have h₂ := signal_amp_sq g v q
  unfold horizontalAt at h₁ h₂
  have hγ : g.val^2≤1 := by nlinarith only [action_range g]
  have hi := (mul_le_mul_of_nonneg_left hy (sq_nonneg g.val)).trans
    (mul_le_of_le_one_left (by positivity) hγ)
  linarith only [hx,hi,hz,h₁,h₂]

theorem signed_unique (h : dist (signedEnd g u w z y) (signedEnd g v q t i)≤3*pix k/16)
    (hw : w.val≤pix k/16) (hq : q.val≤pix k/16) :
    z=t ∧ y=i ∧ |u.val-v.val|≤pix k/2 := by
  have hp := pix_pos k
  have he := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_two] at he
  change (8*sg z-8*sg t)^2+(sg y*signalAmp g u w-sg i*signalAmp g v q)^2≤_ at he
  have hv := pow_le_pow_left₀ (by positivity : 0≤3*pix k/16)
    (show 3*pix k/16≤1 by linarith only [pix_zero k]) 2
  have hz : z=t := sign_kept (by
    linarith only [he,hv,sq_nonneg (sg y*signalAmp g u w-sg i*signalAmp g v q)])
  have ht : |sg y*signalAmp g u w-sg i*signalAmp g v q|≤3*pix k/16 := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [he,sq_nonneg (8*sg z-8*sg t)]
  have hi : y=i := by
    cases y <;> cases i <;> first | rfl | (simp only [sg,Bool.false_eq_true,ite_true,ite_false] at ht;linarith only [abs_le.mp ht,pix_zero k,signal_amp_range g u w,signal_amp_range g v q])
  subst i
  rw [←mul_sub,abs_mul,sg_abs,one_mul] at ht
  have hd : |w.val-q.val|≤pix k/16 := by
    rw [abs_le]
    constructor <;> linarith only [hw,hq,action_range w,action_range q]
  have hn := tilt_shift (g:=g) v u q w
  rw [abs_sub_comm (signalAmp g v q),abs_sub_comm q.val] at hn
  refine ⟨hz,rfl,abs_le.mpr ?_⟩
  constructor <;> linarith only [ht,hd,hn,tilt_shift (g:=g) u v w q,hp]

end TiltUnique

section TiltWitness

variable {r k n : ℕ} {s : Bool} {g : Action}

def pressSample (r : ℕ) (j : StepNames s k n) : Delay r :=
  ⟨fun _ => zeroCoordinate,binAim j.2.2.1,binAim j.2.2.2,j.1.val⟩

def pressWitness (r : ℕ) (j : StepNames s k n) :=
  (pointWord s (pressSample r j) (live_enabled j.1) k,j.2.1)

theorem press_separate {j l : StepNames s k n} (hn : n=signalDepth g k)
    (h : dist (middleImage (observed r s g) (pressWitness r j))
      (middleImage (observed r s g) (pressWitness r l))≤pix k/8) : j=l := by
  obtain ⟨hj,ha,hb,_⟩ := point_spec (s:=s) (x:=pressSample r j) (live_enabled j.1) k
  obtain ⟨hl,hc,hd,_⟩ := point_spec (s:=s) (x:=pressSample r l) (live_enabled l.1) k
  rw [pressWitness,pressWitness,before_tip,before_tip] at h
  obtain ⟨hz,hu,hw⟩ := tilt_unique h
  rw [←hj,←hl] at hw
  have he := signal_unique (e:=j.1) (f:=l.1) (a:=j.2.2.2) (b:=l.2.2.2) hn hb hd hw
  exact Prod.ext he.1 (Prod.ext hz (Prod.ext (bin_unique ha hc hu) he.2))

theorem exit_separate {j l : LastCells k}
    (h : dist (finalImage (observed r s g) (endWitness r s j))
      (finalImage (observed r s g) (endWitness r s l))≤3*pix k/16) : j=l := by
  obtain ⟨_,ha,hb,_⟩ := point_spec (s:=s) (x:=endSample r j) (Or.inr rfl) k
  obtain ⟨_,hc,hd,_⟩ := point_spec (s:=s) (x:=endSample r l) (Or.inr rfl) k
  rw [endWitness,endWitness,after_tip,after_tip] at h
  have hz {x : ℝ} (he : |zeroCoordinate.val-x|≤pix k/16) : x≤pix k/16 := by
    change |0-x|≤_ at he
    linarith only [abs_le.mp he]
  obtain ⟨ht,hy,hu⟩ := signed_unique h (hz hb) (hz hd)
  exact Prod.ext ht (Prod.ext hy (bin_unique ha hc hu))

end TiltWitness

section VisibleLower

variable {r k n : ℕ} {s online : Bool} {g : Action} {M K L : Type} {D : SDevice M K L}

theorem visibility_necessary [Fintype M] [Fintype K] [Fintype L]
    (hn : n=signalDepth g k) (h : achieves online (observed r s g) (wheelFloor k) D) :
    Fintype.card (StartNames r s online k n)≤Fintype.card M ∧
    Fintype.card (StepNames s k n)≤Fintype.card K ∧ Fintype.card (LastCells k)≤Fintype.card L := by
  have hp := pix_pos k
  obtain ⟨hm,hk,hl⟩ := three_necessary (κ:=1/8) (δ:=pix k/64) (by norm_num) (by norm_num)
    (fun w => (observed_model g s w).2) (by positivity) h
  refine ⟨nominal_bound hn hm,net_bound hk (pressWitness r) ?_,net_bound hl (endWitness r s) ?_⟩
  · intro i j ht
    rw [show 2*(4*(pix k/64))=pix k/8 by ring] at ht
    exact press_separate hn ht
  intro i j ht
  rw [show 2*(6*(pix k/64))=3*pix k/16 by ring] at ht
  exact exit_separate ht

theorem visibility_names [Fintype M] [Fintype K] [Fintype L]
    (hn : n=signalDepth g k) (h : achieves online (observed r s g) (wheelFloor k) D) :
    (if live s n then 2 else 1)*2^(depthSum r online k+k+n)≤Fintype.card M ∧
    (if live s n then 2 else 1)*2^(k+n+1)≤Fintype.card K ∧ 2^(k+2)≤Fintype.card L := by
  simpa only [start_size,step_size,last_size] using visibility_necessary hn h

end VisibleLower

section SenseWriter

variable {r k n : ℕ} {s online : Bool}

def storeMethod (n : ℕ) (s e : Bool) : Context (live s n) :=
  ⟨method (live s n) e,method_valid _ _⟩

theorem method_live {e : Bool} (hn : n≠0) :
    (storeMethod n s e).val=method s e := by
  simp only [storeMethod,live,ite_eq_right hn]

def senseWriter (r : ℕ) (s : Bool) (k n : ℕ) :
    Writer (Pulse r) (StartNames r s true k n) where
  start := (⟨true,Or.inr rfl⟩,fun _ => noBits _,noBits _,noBits _)
  move m a :=
    (storeMethod n s a.mode,
      fun i => truncateAt (index_shift i) (prepend (a.bit i) (m.2.1 (i+1))),
      slotStep m.2.2.1 a.up,slotStep m.2.2.2 a.down)

def inStorage (x : Delay r) (m : StartNames r s online k n) :=
  (n≠0 → m.1.val=x.e) ∧ (∀ i,inBin (x.p i).val (m.2.1 i)) ∧
    inBin x.u.val m.2.2.1 ∧ inBin x.w.val m.2.2.2

theorem store_exact (s : Bool) (k n : ℕ) (w : List (Pulse r)) :
    inStorage (delayAt s w) ((senseWriter r s k n).atWord w) := by
  induction w with
  | nil =>
    have hh (i : ℕ) : inBin 0 (noBits i) := by norm_num [inBin,noBits]
    exact ⟨fun _ => rfl,fun _ => hh _,hh _,hh _⟩
  | cons a w ih =>
    obtain ⟨_,hp,hu,hw⟩ := ih
    exact ⟨fun hn => method_live (s:=s) (e:=a.mode) hn,
      fun i => truncate_exact (index_shift i)
      (prepend_exact (hp (i+1)) (a.bit i)),slot_step hu a.up,slot_step hw a.down⟩

def storeEnd (s : Bool) (k n : ℕ) (w : List (Pulse r)) : StartNames r s false k n :=
  let x := delayAt s w
  let h := delay_range s w
  (storeMethod n s x.e,fun i => roundBin _ (x.p i).val ⟨(x.p i).property.1,h.1 i⟩,
    roundBin _ x.u.val ⟨x.u.property.1,h.2.1⟩,roundBin _ x.w.val ⟨x.w.property.1,h.2.2⟩)

theorem store_bins (s : Bool) (k n : ℕ) (w : List (Pulse r)) :
    inStorage (delayAt s w) (storeEnd s k n w) :=
  let h := delay_range s w
  ⟨fun hn => (method_live hn).trans (valid_method (delay_valid s w)),
    fun i => rounded _ ⟨((delayAt s w).p i).property.1,h.1 i⟩,
    rounded _ ⟨(delayAt s w).u.property.1,h.2.1⟩,
    rounded _ ⟨(delayAt s w).w.property.1,h.2.2⟩⟩

theorem sensed_history (r : ℕ) (s online : Bool) (k n : ℕ) :
    ∃ f : List (Pulse r) → StartNames r s online k n, writes online f ∧
      ∀ w, inStorage (delayAt s w) (f w) := by
  cases online
  · exact ⟨storeEnd s k n,fun he => (Bool.false_ne_true he).elim,store_bins s k n⟩
  exact ⟨(senseWriter r s k n).atWord,fun _ => ⟨_,rfl⟩,store_exact s k n⟩

end SenseWriter

section SignalPrecision

variable {r k n : ℕ} {s online e f : Bool} {g t : Action}

theorem signal_pixel {j : Bin n} (h : enough g k n)
    (he : n≠0 → e=f) (hj : inBin t.val j) :
    (signalY (proxy g n) (binAim j) e-signalY g t f)^2≤(3*pix k)^2 := by
  by_cases hz : n=0
  · rw [proxy,ite_eq_left hz,signalY,signalY]
    change (0*heightAt (binAim j) e-g.val*heightAt t f)^2≤_
    have hg : g.val≤pix k := by
      subst n
      simpa [enough,pix] using h
    have hp := pix_pos k
    rw [zero_mul,zero_sub,neg_sq,←sq_abs,abs_mul,abs_of_nonneg g.property.1,
      mul_comm (3:ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg g.property.1 (abs_nonneg _))
      (mul_le_mul hg (height_control _ _).2 (abs_nonneg _) hp.le) _
  rw [proxy,ite_eq_right hz,he hz,signalY,signalY,←mul_sub,heightAt,heightAt,←mul_sub,
    add_sub_add_left_eq_sub,mul_pow,mul_pow,sg_sq,one_mul]
  have he' := mul_le_mul_of_nonneg_left (bin_squared (j:=j) hj) (sq_nonneg g.val)
  have hn : 0≤g.val*pix n := mul_nonneg g.property.1 (pix_pos _).le
  have hc := pow_le_pow_left₀ hn (show g.val*pix n≤pix k from h) 2
  linarith only [he',hc,sq_nonneg (pix k)]

theorem nominal_precision {x : Delay r} {m : StartNames r s online k n}
    (h : enough g k n) (hb : inStorage x m) :
    dist (front (signalState g x)) (front (signalState (proxy g n) (nominal m)))≤
      9*pix k/2 := by
  obtain ⟨he,hp,hu,hw⟩ := hb
  have hh := pix_pos k
  rw [dist_comm,←sq_le_sq₀ dist_nonneg (by positivity)]
  apply (signal_upper _ _ _ _ _ _ _ _ _ _).trans
  have h₀ := bin_squared (hp 0)
  have ha : (pix (keep online k (0:Fin (r+1)).val)/2)^2=(pix k/2)^2 := by rw [Fin.val_zero,keep_now]
  have hi := h₀.trans_eq ha
  change ((binAim m.2.2.1).val-x.u.val)^2+
    (signalY (proxy g n) (binAim m.2.2.2) m.1.val-signalY g x.w x.e)^2+
    40*((binAim (m.2.1 0)).val-(x.p 0).val)^2≤_
  linarith only [hi,bin_squared hu,signal_pixel (t:=x.w) h he hw,sq_nonneg (pix k)]

end SignalPrecision

section SignalTable

variable {r k n : ℕ} {s online : Bool} {g : Action}

def goalAt (g : Action) (j : StepNames s k n) :=
  signalTarget (proxy g n) (binAim j.2.2.1) (binAim j.2.2.2) j.1.val j.2.1

def signalRead (g : Action) (u w : Action) := (signalAmp g u w-4)/2

theorem read_at_in (g : Action) (u w : Action) : 0≤signalRead g u w ∧ signalRead g u w<1 := by
  unfold signalRead
  constructor <;> linarith only [signal_amp_range g u w]

def ampAt (g : Action) (j : StepNames s k n) :=
  roundBin k (signalRead (proxy g n) (binAim j.2.2.1) (binAim j.2.2.2)) (read_at_in _ _ _)


def senseDevice (g : Action) (r : ℕ) (s online : Bool) (k n : ℕ) :
    SDevice (StartNames r s online k n) (StepNames s k n) (LastCells k) where
  first m := (signalState (proxy g n) (nominal m)).v
  write m z := (m.1,z,m.2.2)
  next j := face (goalAt g j)
  save j y := (j.2.1,y,ampAt g j)
  answer := wheelAnswer

theorem answer_sense (j : StepNames s k n) (y : Bool) :
    dist (projectionAt (goalAt g j) y)
      (asAnswer (wheelAnswer (j.2.1,y,ampAt g j)))≤pix k := by
  rw [goalAt,signed_identity,←sq_le_sq₀ dist_nonneg (pix_pos k).le,dist_two]
  let u := binAim j.2.2.1
  let w := binAim j.2.2.2
  change (8*sg j.2.1-8*sg j.2.1)^2+
    (sg y*signalAmp (proxy g n) u w-sg y*(4+2*(binAim (ampAt g j)).val))^2≤pix k^2
  rw [sub_self,←mul_sub,mul_pow,sg_sq]
  have h : ((binAim (ampAt g j)).val-signalRead (proxy g n) u w)^2≤(pix k/2)^2 :=
    bin_squared (rounded k (read_at_in (proxy g n) u w))
  unfold signalRead at h
  linarith only [h]

theorem sense_table (m : StartNames r s online k n) :
    mismatchFee (signalState (proxy g n) (nominal m)) (testRow (senseDevice g r s online k n) m)≤
      (pix k)^2 := by
  let c (z : Bool) := goalAt g (s:=s) (k:=k) (n:=n) (m.1,z,m.2.2)
  have hi (z) : dist (focus (signalState (proxy g n) (nominal m)) z) (c z)≤0 := by
    rw [signalState,target_identity]
    exact dist_self _ |>.le
  have hh : mismatchFee (signalState (proxy g n) (nominal m)) (testRow (senseDevice g r s online k n) m)≤
      (0+pix k)^2 :=
    committed_fee (pix_pos k).le rfl (fun _ => rfl) hi
      (fun z y => answer_sense (g:=g) (s:=s) (k:=k) (n:=n) (m.1,z,m.2.2) y)
  simpa using hh

end SignalTable

section RationalSense

variable {r k n : ℕ} {s online : Bool} {g : Action}

def rationalSense (g : Action) (r : ℕ) (s online : Bool) (k n : ℕ) :=
  roundProbes (senseDevice g r s online k n) (k+8)

theorem rational_sense_finite (g : Action) (r : ℕ) (s online : Bool) (k n : ℕ) :
    finiteTables (rationalSense g r s online k n) (k+8) := by
  apply round_probes_finite
  intro l
  let z : ℚ := if l.1 then 1 else -1
  let y : ℚ := if l.2.1 then 1 else -1
  let x : ℚ := (l.2.2.val+1/2:ℚ)/(2^k)
  refine ⟨8*z,y*(4+2*x),?_⟩
  have he : sg l.1=(z:ℝ) := by simp [sg,z,apply_ite Rat.cast]
  have hf : sg l.2.1=(y:ℝ) := by simp [sg,y,apply_ite Rat.cast]
  simp only [senseDevice,wheelAnswer,binAim,he,hf,x]
  push_cast
  rfl

theorem signal_d_limit (x : Delay r) : ‖(signalState g x).d‖≤9 := by
  have hd : ‖(signalState g x).d‖^2=64+(g.val*(2+x.w.val))^2 :=
    (signal_spectrum g (x.p 0) x.u x.w x.e).2.1
  rw [←signal_abs g x.w true,sq_abs] at hd
  nlinarith only [hd,abs_le.mp (signal_bound g x.w true)]

theorem goal_limit (j : StepNames s k n) : ‖lastPair (goalAt g j)‖≤6 := by
  rw [goalAt,target_norm]
  exact (signal_amp_range _ _ _).2.le

theorem sense_rational_row (m : StartNames r s online k n) :
    mismatchFee (signalState (proxy g n) (nominal m)) (testRow (rationalSense g r s online k n) m)≤
      (9*(2*pix (k+8))+(0+6*(2*pix (k+8))+pix k))^2 := by
  let c (z : Bool) := goalAt g (s:=s) (k:=k) (n:=n) (m.1,z,m.2.2)
  have hi (z) : dist (focus (signalState (proxy g n) (nominal m)) z) (c z)≤0 := by
    rw [signalState,target_identity]
    exact (dist_self _).le
  have hh : mismatchFee (signalState (proxy g n) (nominal m)) (testRow (rationalSense g r s online k n) m)≤
      (‖(signalState (proxy g n) (nominal m)).d‖*(2*pix (k+8))+(0+6*(2*pix (k+8))+pix k))^2 :=
    rounded_commit (k:=k+8) le_rfl (pix_pos k).le (by norm_num) rfl (fun _ => rfl)
      (fun z => goal_limit (g:=g) (s:=s) (k:=k) (n:=n) (m.1,z,m.2.2)) hi
      (fun z y => answer_sense (g:=g) (s:=s) (k:=k) (n:=n) (m.1,z,m.2.2) y)
  have hp := pix_pos k
  have hq := pix_pos (k+8)
  apply hh.trans
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (signal_d_limit (g:=proxy g n) _) (by positivity)) _

theorem signal_sufficient (g : Action) (r : ℕ) (s online : Bool) (k n : ℕ)
    (hn : enough g k n) :
    achieves online (observed r s g) (40*pix k^2) (rationalSense g r s online k n) := by
  obtain ⟨f,hf,hg⟩ := sensed_history r s online k n
  refine ⟨f,hf,fun w => ?_⟩
  have h₁ := nominal_precision hn (hg w)
  have hp := pix_pos k
  have hq := pix_pos (k+8)
  have h₂ := transferred_fee (by positivity) h₁ (sense_rational_row (g:=g) (f w))
  refine (two_sided (by norm_num : (0:ℝ)≤1/8) (observed_model g s w).2 _).2.trans ?_
  have h₃ : pix (k+8)=pix k/256 := by unfold pix;rw [pow_add];ring
  rw [h₃] at h₂
  unfold observed
  linarith only [h₂,sq_nonneg (pix k)]

end RationalSense

end Feedback

#print axioms Feedback.signal_unique
#print axioms Feedback.signal_now
#print axioms Feedback.signal_lag_close
#print axioms Feedback.signal_lag_unique
#print axioms Feedback.nominal_unique
#print axioms Feedback.nominal_bound
#print axioms Feedback.signal_amp_sq
#print axioms Feedback.signal_amp_range
#print axioms Feedback.target_identity
#print axioms Feedback.target_norm
#print axioms Feedback.signed_identity
#print axioms Feedback.before_tip
#print axioms Feedback.after_tip
#print axioms Feedback.tilt_unique
#print axioms Feedback.tilt_shift
#print axioms Feedback.signed_unique
#print axioms Feedback.press_separate
#print axioms Feedback.exit_separate
#print axioms Feedback.visibility_necessary
#print axioms Feedback.visibility_names
#print axioms Feedback.method_live
#print axioms Feedback.store_exact
#print axioms Feedback.store_bins
#print axioms Feedback.sensed_history
#print axioms Feedback.signal_pixel
#print axioms Feedback.nominal_precision
#print axioms Feedback.read_at_in
#print axioms Feedback.answer_sense
#print axioms Feedback.sense_table
#print axioms Feedback.rational_sense_finite
#print axioms Feedback.signal_d_limit
#print axioms Feedback.goal_limit
#print axioms Feedback.sense_rational_row
#print axioms Feedback.signal_sufficient
