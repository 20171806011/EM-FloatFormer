import TwoCube

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section WheelCards

/-- Only the newest k-i significant bits of the i-th delayed
coordinate can affect any test at scale 2^(-k). -/
def keep (online : Bool) (k i : ℕ) : ℕ := if online=true ∨ i=0 then k-i else 0

def depthSum (r : ℕ) (online : Bool) (k : ℕ) :=
  ∑ i : Fin (r+1), keep online k i.val

abbrev Bin (k : ℕ) := Fin (2^k)

abbrev Tape (r : ℕ) (online : Bool) (k : ℕ) :=
  (i : Fin (r+1)) → Bin (keep online k i.val)

abbrev FirstCells (r : ℕ) (s online : Bool) (k : ℕ) :=
  Context s × Tape r online k × Bin k × Bin k

abbrev MidCells (s : Bool) (k : ℕ) := Context s × Bool × Bin k × Bin k
abbrev LastCells (k : ℕ) := Bool × Bool × Bin k

theorem keep_now (online : Bool) (k : ℕ) : keep online k 0=k := by simp [keep]

theorem keep_later (k i : ℕ) : keep true k i=k-i := by simp [keep]

theorem depth_terminal (r k : ℕ) : depthSum r false k=k := by
  simp [depthSum,keep]

theorem depth_zero (r : ℕ) : depthSum r true 0=0 := by simp [depthSum,keep]

theorem depth_recur (r k : ℕ) :
    depthSum (r+1) true (k+1)=k+1+depthSum r true k := by
  simp only [depthSum,Fin.sum_univ_succ (n:=r+1),keep_later,Fin.val_zero,
    Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]

theorem depth_increment (r k : ℕ) :
    depthSum r true (k+1)=depthSum r true k+min (r+1) (k+1) := by
  induction r generalizing k with
  | zero => simp [depthSum,keep]
  | succ r ih =>
    cases k with
    | zero =>
      rw [depth_recur,depth_zero,depth_zero]
      omega
    | succ k =>
      rw [depth_recur,depth_recur,ih]
      omega

theorem tape_size (r : ℕ) (online : Bool) (k : ℕ) :
    Fintype.card (Tape r online k)=2^depthSum r online k := by
  rw [Fintype.card_pi,depthSum,←Finset.prod_pow_eq_pow_sum]
  simp [Bin]

theorem first_size (r : ℕ) (s online : Bool) (k : ℕ) :
    Fintype.card (FirstCells r s online k)=
      (if s then 2 else 1)*2^(depthSum r online k+2*k) := by
  simp only [FirstCells,Fintype.card_prod,context_count,tape_size,Bin,Fintype.card_fin,
    pow_add,Nat.mul_comm 2 k,pow_mul]
  ring

theorem mid_size (s : Bool) (k : ℕ) :
    Fintype.card (MidCells s k)=(if s then 2 else 1)*2^(2*k+1) := by
  simp only [MidCells,Fintype.card_prod,context_count,Fintype.card_bool,Bin,Fintype.card_fin,
    pow_add,Nat.mul_comm 2 k,pow_mul]
  ring

theorem last_size (k : ℕ) : Fintype.card (LastCells k)=2^(k+2) := by
  simp only [LastCells,Fintype.card_prod,Fintype.card_bool,Bin,Fintype.card_fin,pow_add]
  ring

end WheelCards

section BinCert

variable {k l r : ℕ} {s online e f : Bool}

def pointWord (s : Bool) (x : Delay r) (he : enabled s x.e) (k : ℕ) :=
  Classical.choose (delay_pixel he (k+4))

theorem fine_pixel (k : ℕ) : pix (k+4)=pix k/16 := by
  unfold pix
  rw [pow_add]
  ring

theorem point_spec {x : Delay r} (he : enabled s x.e) (k : ℕ) :
    nearDelay x (delayAt s (pointWord s x he k)) (pix k/16) := by
  rw [←fine_pixel]
  exact Classical.choose_spec (delay_pixel he (k+4))

theorem bin_separate {a b : Bin k} (h : a.val<b.val) :
    pix k≤(binAim b).val-(binAim a).val := by
  have he : (a.val:ℝ)+1≤b.val := by exact_mod_cast h
  simp only [binAim,pix,Nat.cast_pow,Nat.cast_ofNat,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (by positivity)

theorem bin_equal {a b : Bin k} (h : |(binAim a).val-(binAim b).val|<pix k) : a=b := by
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with he|he|he
  · linarith only [bin_separate he,abs_lt.mp h]
  · exact he
  linarith only [bin_separate he,abs_lt.mp h]

theorem bin_unique {x y : Action} {a b : Bin k}
    (ha : |(binAim a).val-x.val|≤pix k/16)
    (hb : |(binAim b).val-y.val|≤pix k/16) (hd : |x.val-y.val|≤pix k/2) : a=b := by
  apply bin_equal
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hd,pix_pos k]

theorem height_unique {x y : Action}
    (h : |heightAt x e-heightAt y f|≤1) : e=f := by
  cases e <;> cases f <;> first | rfl | (simp only [heightAt,sg,Bool.false_eq_true,ite_false,ite_true] at h;linarith only [abs_le.mp h,action_range x,action_range y])

theorem now_unique {x y : Delay r}
    (h : dist (front (exposed x)) (front (exposed y))≤pix k/16) :
    x.e=y.e ∧ |x.u.val-y.u.val|≤pix k/16 ∧ |x.w.val-y.w.val|≤pix k/16 ∧
    |(x.p 0).val-(y.p 0).val|≤pix k/16 := by
  have he := pow_le_pow_left₀ dist_nonneg h 2
  have hl := (exposed_lower x y).trans he
  have hf := (cube_lower (x.p 0) (y.p 0) x.u y.u x.w y.w x.e y.e).trans he
  have hu := sq_nonneg (x.u.val-y.u.val)
  have hw := sq_nonneg (x.w.val-y.w.val)
  have hp := sq_nonneg ((x.p 0).val-(y.p 0).val)
  have hh : 0≤pix k/16 := div_nonneg (pix_pos _).le (by norm_num)
  refine ⟨height_unique (x:=x.w) (y:=y.w) ?_,?_,?_,?_⟩
  · rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    have ht : pix k/16≤1 := by linarith only [pix_zero k]
    linarith only [hu,hp,hf,pow_le_pow_left₀ hh ht 2]
  all_goals
    rw [←sq_le_sq₀ (abs_nonneg _) hh,sq_abs]
    linarith only [hl,hu,hw,hp]

end BinCert

section LagUnique

variable {r k : ℕ} {s online : Bool} {x y : List (Pulse r)}

open scoped Fin.NatCast in
theorem lag_exact (s : Bool) (x y : List (Pulse r)) (i : Fin (r+1)) :
    let t := List.replicate i.val (silent r)
    |((delayAt s (t++x)).p 0).val-((delayAt s (t++y)).p 0).val|=
      |((delayAt s x).p i).val-((delayAt s y).p i).val| *pix i.val := by
  dsimp only
  rw [delayed_p,List.length_replicate,zero_add]
  have he : (i.val : Fin (r+1))=i :=
    Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt))
  rw [he]

theorem lag_close (h : sameTests online (wheel r s) (pix k/16) x y)
    (i : Fin (r+1)) (ho : online=true ∨ i.val=0) (hi : i.val≤k) :
    |((delayAt s x).p i).val-((delayAt s y).p i).val|≤pix (k-i.val)/16 := by
  let t := List.replicate i.val (silent r)
  have ht : online=true ∨ t=[] := by
    rcases ho with ho|ho
    · exact Or.inl ho
    exact Or.inr (by simp [t,ho])
  have he := (now_unique (x:=delayAt s (t++x)) (y:=delayAt s (t++y)) (h t ht)).2.2.2
  have hz : pix k=pix (k-i.val)*pix i.val := by
    unfold pix
    rw [one_div_mul_one_div,←pow_add,Nat.sub_add_cancel hi]
  rw [lag_exact s x y i,hz,mul_div_right_comm] at he
  exact (mul_le_mul_iff_left₀ (pix_pos i.val)).mp he

theorem lag_unique (h : sameTests online (wheel r s) (pix k/16) x y)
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
  have hp := lag_close h i ho hi
  apply bin_unique (x:=(delayAt s x).p i) (y:=(delayAt s y).p i)
  · linarith only [ha,hh]
  · linarith only [hb,hh]
  rw [ht]
  linarith only [hp,pix_pos (k-i.val)]

def sampled (u : FirstCells r s online k) : Delay r :=
  ⟨fun i => binAim (u.2.1 i),binAim u.2.2.1,binAim u.2.2.2,u.1.val⟩

def testWord (u : FirstCells r s online k) := pointWord s (sampled u) u.1.property k

theorem sampled_unique {u v : FirstCells r s online k}
    (h : sameTests online (wheel r s) (pix k/16) (testWord u) (testWord v)) : u=v := by
  obtain ⟨hu,hp,hq,hi⟩ := point_spec (x:=sampled u) (s:=s) u.1.property k
  obtain ⟨hv,hr,ht,hj⟩ := point_spec (x:=sampled v) (s:=s) v.1.property k
  obtain ⟨he,ha,hb,_⟩ := now_unique (x:=delayAt s (testWord u)) (y:=delayAt s (testWord v))
    (h [] (Or.inr rfl))
  refine Prod.ext (Subtype.ext (hu.trans (he.trans hv.symm))) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact funext fun i => lag_unique h i (hi i) (hj i)
  · exact bin_unique hp hr (ha.trans (by linarith only [pix_pos k]))
  exact bin_unique hq ht (hb.trans (by linarith only [pix_pos k]))

end LagUnique

section CubeTips

def amplitudeAt (u w : Action) := √(horizontalAt u^2+(2+w.val)^2)

def branchTarget (u w : Action) (e z : Bool) : V3 :=
  !₂[8*sg z,horizontalAt u,sg z*heightAt w e]

def finalTarget (u w : Action) (z y : Bool) : V2 :=
  !₂[8*sg z,sg y*amplitudeAt u w]

variable (p u w : Action) (e z y : Bool)

theorem amplitude_sq : amplitudeAt u w^2=horizontalAt u^2+(2+w.val)^2 :=
  Real.sq_sqrt (by positivity)

theorem amplitude_range : 4≤amplitudeAt u w ∧ amplitudeAt u w<6 := by
  have hu := horizontal_control u
  have hv := action_range w
  have he := amplitude_sq u w
  have hh : 0≤amplitudeAt u w := Real.sqrt_nonneg _
  constructor <;> nlinarith only [hu,hv,hh,he,sq_nonneg (2+w.val)]

theorem branch_identity : focus (cubeFrame p u w e) z=branchTarget u w e z := by
  apply PiLp.ext
  intro i
  rw [focus,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases i
  · change (0:ℝ)+sg z*8=8*sg z
    ring
  · change horizontalAt u+sg z*0=horizontalAt u
    ring
  change 0+sg z*heightAt w e=sg z*heightAt w e
  ring

theorem branch_norm : ‖lastPair (branchTarget u w e z)‖=amplitudeAt u w := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (show 0≤amplitudeAt u w from Real.sqrt_nonneg _),
    plane_energy,amplitude_sq]
  change horizontalAt u^2+(sg z*heightAt w e)^2=_
  rw [mul_pow,sg_sq,height_sq,one_mul]

theorem final_identity : projectionAt (branchTarget u w e z) y=finalTarget u w z y := by
  rw [projectionAt,branch_norm]
  rfl

theorem front_tip {r : ℕ} (s : Bool) (x : List (Pulse r)) (r' : Bool) :
    middleImage (wheel r s) (x,r')=branchTarget (delayAt s x).u (delayAt s x).w
      (delayAt s x).e r' := branch_identity _ _ _ _ _

theorem final_tip {r : ℕ} (s : Bool) (x : List (Pulse r)) (z y : Bool) :
    finalImage (wheel r s) ((x,z),y)=finalTarget (delayAt s x).u (delayAt s x).w z y := by
  simp only [finalImage,front_tip,final_identity]

end CubeTips

section TipUnique

variable {k r : ℕ} {e f z t y i s : Bool} {u v w q : Action}

theorem sign_kept (h : (8*sg z-8*sg t)^2≤1) : z=t := by
  cases z <;> cases t <;> first | rfl | norm_num [sg] at h

theorem tip_unique (h : dist (branchTarget u w e z) (branchTarget v q f t)≤pix k/8) :
    z=t ∧ e=f ∧ |u.val-v.val|≤pix k/2 ∧ |w.val-q.val|≤pix k/2 := by
  have hp : 0≤pix k/8 := by have := pix_pos k;positivity
  have he := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_three] at he
  change (8*sg z-8*sg t)^2+(horizontalAt u-horizontalAt v)^2+
    (sg z*heightAt w e-sg t*heightAt q f)^2≤_ at he
  have hv := pow_le_pow_left₀ hp (show pix k/8≤1 by linarith only [pix_zero k]) 2
  have ht : z=t := sign_kept (by
    linarith only [he,hv,sq_nonneg (horizontalAt u-horizontalAt v),
      sq_nonneg (sg z*heightAt w e-sg t*heightAt q f)])
  subst t
  rw [sub_self,←mul_sub,mul_pow,sg_sq,one_mul,horizontalAt,horizontalAt,
    add_sub_add_left_eq_sub] at he
  have hu := sq_nonneg (u.val-v.val)
  have hh := sq_nonneg (heightAt w e-heightAt q f)
  have hs : |heightAt w e-heightAt q f|≤1 := by
    rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [he,hv,hu]
  have hb := sq_nonneg (pix k)
  have hl : 0≤pix k/2 := by linarith only [hp]
  refine ⟨rfl,height_unique hs,?_,?_⟩
  all_goals
    rw [←sq_le_sq₀ (abs_nonneg _) hl,sq_abs]
    linarith only [he,hh,hu,hb,height_lower w q e f]

theorem amp_shift (u v w q : Action) : 8*(u.val-v.val)≤
    12*|amplitudeAt u w-amplitudeAt v q|+6*|w.val-q.val| := by
  obtain ⟨ha,hb⟩ := amplitude_range u w
  obtain ⟨hc,hd⟩ := amplitude_range v q
  by_cases hu : u.val≤v.val
  · linarith only [hu,abs_nonneg (amplitudeAt u w-amplitudeAt v q),abs_nonneg (w.val-q.val)]
  have hx := mul_le_mul (le_abs_self (amplitudeAt u w-amplitudeAt v q))
    (show amplitudeAt u w+amplitudeAt v q≤12 by linarith only [hb,hd])
    (by linarith only [ha,hc]) (abs_nonneg _)
  have hy := mul_le_mul (neg_le_abs (w.val-q.val))
    (show 4+w.val+q.val≤6 by linarith only [action_range w,action_range q])
    (by linarith only [action_range w,action_range q]) (abs_nonneg _)
  have hz := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu))
    (add_nonneg (action_range u).1 (action_range v).1)
  have h₁ := amplitude_sq u w
  have h₂ := amplitude_sq v q
  unfold horizontalAt at h₁ h₂
  linarith only [hx,hy,hz,h₁,h₂]

theorem final_unique (h : dist (finalTarget u w z y) (finalTarget v q t i)≤3*pix k/16)
    (hw : w.val≤pix k/16) (hq : q.val≤pix k/16) :
    z=t ∧ y=i ∧ |u.val-v.val|≤pix k/2 := by
  have hp := pix_pos k
  have he := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_two] at he
  change (8*sg z-8*sg t)^2+(sg y*amplitudeAt u w-sg i*amplitudeAt v q)^2≤_ at he
  have hv := pow_le_pow_left₀ (by positivity : 0≤3*pix k/16)
    (show 3*pix k/16≤1 by linarith only [pix_zero k]) 2
  have hz : z=t := sign_kept (by
    linarith only [he,hv,sq_nonneg (sg y*amplitudeAt u w-sg i*amplitudeAt v q)])
  have ht : |sg y*amplitudeAt u w-sg i*amplitudeAt v q|≤3*pix k/16 := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [he,sq_nonneg (8*sg z-8*sg t)]
  have hi : y=i := by
    cases y <;> cases i <;> first | rfl | (simp only [sg,Bool.false_eq_true,ite_true,ite_false] at ht;linarith only [abs_le.mp ht,pix_zero k,amplitude_range u w,amplitude_range v q])
  subst i
  rw [←mul_sub,abs_mul,sg_abs,one_mul] at ht
  have hd : |w.val-q.val|≤pix k/16 := by
    rw [abs_le]
    constructor <;> linarith only [hw,hq,action_range w,action_range q]
  have hn := amp_shift v u q w
  rw [abs_sub_comm (amplitudeAt v q),abs_sub_comm q.val] at hn
  refine ⟨hz,rfl,abs_le.mpr ?_⟩
  constructor <;> linarith only [ht,hd,hn,amp_shift u v w q,hp]

end TipUnique

section SizeWitness

variable {r k : ℕ} {s online : Bool} {M K L : Type}

def midSample (r : ℕ) (j : MidCells s k) : Delay r :=
  ⟨fun _ => zeroCoordinate,binAim j.2.2.1,binAim j.2.2.2,j.1.val⟩

def midWitness (r : ℕ) (j : MidCells s k) :=
  (pointWord s (midSample r j) j.1.property k,j.2.1)

def endSample (r : ℕ) (j : LastCells k) : Delay r :=
  ⟨fun _ => zeroCoordinate,binAim j.2.2,zeroCoordinate,true⟩

def endWitness (r : ℕ) (s : Bool) (j : LastCells k) :=
  ((pointWord s (endSample r j) (Or.inr rfl) k,j.1),j.2.1)

theorem mid_separate {j l : MidCells s k}
    (h : dist (middleImage (wheel r s) (midWitness r j))
      (middleImage (wheel r s) (midWitness r l))≤pix k/8) : j=l := by
  obtain ⟨hj,ha,hb,_⟩ := point_spec (s:=s) (x:=midSample r j) j.1.property k
  obtain ⟨hl,hc,hd,_⟩ := point_spec (s:=s) (x:=midSample r l) l.1.property k
  rw [midWitness,midWitness,front_tip,front_tip] at h
  obtain ⟨hz,he,hu,hw⟩ := tip_unique h
  exact Prod.ext (Subtype.ext (hj.trans (he.trans hl.symm)))
    (Prod.ext hz (Prod.ext (bin_unique ha hc hu) (bin_unique hb hd hw)))

theorem end_separate {j l : LastCells k}
    (h : dist (finalImage (wheel r s) (endWitness r s j))
      (finalImage (wheel r s) (endWitness r s l))≤3*pix k/16) : j=l := by
  obtain ⟨_,ha,hb,_⟩ := point_spec (s:=s) (x:=endSample r j) (Or.inr rfl) k
  obtain ⟨_,hc,hd,_⟩ := point_spec (s:=s) (x:=endSample r l) (Or.inr rfl) k
  rw [endWitness,endWitness,final_tip,final_tip] at h
  have hz {x : ℝ} (he : |zeroCoordinate.val-x|≤pix k/16) : x≤pix k/16 := by
    change |0-x|≤_ at he
    linarith only [abs_le.mp he]
  obtain ⟨ht,hy,hu⟩ := final_unique h (hz hb) (hz hd)
  exact Prod.ext ht (Prod.ext hy (bin_unique ha hc hu))

theorem net_bound {A X Y : Type} [Fintype A] [Fintype K] [PseudoMetricSpace Y]
    {f : X → Y} {δ : ℝ} (hn : innerNet K f δ) (w : A → X)
    (h : ∀ i j,dist (f (w i)) (f (w j))≤2*δ → i=j) :
    Fintype.card A≤Fintype.card K := by
  obtain ⟨rep,hr⟩ := hn
  choose code hc using hr
  refine Fintype.card_le_of_injective (fun i => code (w i)) ?_
  intro i j hij
  have hi := hc (w i)
  have hj := hc (w j)
  change code (w i)=code (w j) at hij
  rw [hij] at hi
  rw [dist_comm] at hj
  exact h i j ((dist_triangle _ _ _).trans ((add_le_add hi hj).trans_eq (two_mul _).symm))

theorem first_bound [Fintype M]
    (hm : earlyNet M online (wheel r s) (2*(pix k/64))) :
    Fintype.card (FirstCells r s online k)≤Fintype.card M := by
  obtain ⟨rep,hr⟩ := hm
  choose code hc using hr
  refine Fintype.card_le_of_injective (fun u => code (testWord u)) ?_
  intro u v huv
  change code (testWord u)=code (testWord v) at huv
  apply sampled_unique
  intro t ht
  have hu := hc (testWord u) t ht
  have hv := hc (testWord v) t ht
  rw [huv] at hu
  rw [dist_comm] at hv
  exact (dist_triangle _ _ _).trans ((add_le_add hu hv).trans_eq (by ring))

end SizeWitness

section WheelSize

variable {r k : ℕ} {s online : Bool} {M K L : Type} {I : Type}
    {W : List I → Frame} {D : SDevice M K L}

theorem increase_budget {C B : ℝ} (h : achieves online W C D) (hC : C≤B) :
    achieves online W B D := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨f,hf,fun x => (hh x).trans hC⟩

def wheelFloor (k : ℕ) := (1-(1:ℝ)/8)*(pix k/64)^2

def wheelRoof (k : ℕ) := 23*pix k^2

theorem wheel_necessary [Fintype M] [Fintype K] [Fintype L]
    (h : achieves online (wheel r s) (wheelFloor k) D) :
    Fintype.card (FirstCells r s online k)≤Fintype.card M ∧
    Fintype.card (MidCells s k)≤Fintype.card K ∧ Fintype.card (LastCells k)≤Fintype.card L := by
  have hp := pix_pos k
  obtain ⟨hm,hk,hl⟩ := three_necessary (κ:=1/8) (δ:=pix k/64) (by norm_num) (by norm_num)
    (fun w => (wheel_model s w).2) (by positivity) h
  refine ⟨first_bound hm,net_bound hk (midWitness r) ?_,net_bound hl (endWitness r s) ?_⟩
  · intro i j ht
    rw [show 2*(4*(pix k/64))=pix k/8 by ring] at ht
    exact mid_separate ht
  intro i j ht
  rw [show 2*(6*(pix k/64))=3*pix k/16 by ring] at ht
  exact end_separate ht

theorem wheel_names [Fintype M] [Fintype K] [Fintype L]
    (h : achieves online (wheel r s) (wheelFloor k) D) :
    (if s then 2 else 1)*2^(depthSum r online k+2*k)≤Fintype.card M ∧
    (if s then 2 else 1)*2^(2*k+1)≤Fintype.card K ∧ 2^(k+2)≤Fintype.card L := by
  simpa only [first_size,mid_size,last_size] using wheel_necessary h

end WheelSize

section BitShift

variable {k l : ℕ} {x : ℝ}

def noBits (k : ℕ) : Bin k := ⟨0,by positivity⟩

def prepend (a : Bool) (j : Bin k) : Bin (k+1) :=
  ⟨j.val+(if a then 2^k else 0),by
    have h := j.isLt
    rw [pow_succ]
    split <;> omega⟩

theorem prepend_exact {j : Bin k} (h : inBin x j) (a : Bool) :
    inBin (step x a) (prepend a j) := by
  unfold inBin prepend step at *
  cases a <;> simp only [ite_true,Bool.false_eq_true,ite_false,Nat.cast_zero,Nat.cast_add,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,pow_succ] at h ⊢ <;>
      constructor <;> linarith only [h]

def truncateAt (h : k≤l) (j : Bin l) : Bin k :=
  ⟨j.val/2^(l-k),by
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.add_sub_of_le h]
    exact j.isLt⟩

theorem truncate_exact {j : Bin l} (h : k≤l) (he : inBin x j) :
    inBin x (truncateAt h j) := by
  let d := 2^(l-k)
  have hd : 0<(d:ℝ) := by unfold d;positivity
  have ha : (↑(j.val/d):ℝ)*(d:ℝ)≤(j.val:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self j.val d
  have hb : (j.val:ℝ)<(↑(j.val/d)+1:ℝ)*(d:ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0<d by unfold d;positivity)).mp
      (Nat.lt_succ_self (j.val/d))
  have hi : (j.val:ℝ)+1≤(↑(j.val/d)+1:ℝ)*(d:ℝ) := by
    exact_mod_cast (show j.val+1≤(j.val/d+1)*d by exact_mod_cast hb)
  have hf : ((2^l:ℕ):ℝ)=((2^k:ℕ):ℝ)*d := by
    exact_mod_cast (show 2^l=(2^k:ℕ)*d by unfold d;rw [←pow_add,Nat.add_sub_of_le h])
  unfold inBin at he
  rw [hf,mul_right_comm] at he
  exact ⟨(mul_le_mul_iff_left₀ hd).mp (ha.trans he.1),
    (mul_lt_mul_iff_left₀ hd).mp (he.2.trans_le hi)⟩

def roundBin (k : ℕ) (x : ℝ) (hx : 0≤x ∧ x<1) : Bin k :=
  ⟨⌊((2^k:ℕ):ℝ)*x⌋₊,by
    rw [Nat.floor_lt (mul_nonneg (by positivity) hx.1)]
    exact mul_lt_of_lt_one_right (by positivity) hx.2⟩

theorem rounded (k : ℕ) (hx : 0≤x ∧ x<1) : inBin x (roundBin k x hx) :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) hx.1),Nat.lt_floor_add_one _⟩

theorem bin_squared {j : Bin k} (h : inBin x j) : ((binAim j).val-x)^2≤(pix k/2)^2 := by
  have he := bin_accuracy h
  simp only [quant,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [show pix k/2=1/(2*(2:ℝ)^k) by unfold pix;ring]
  exact he

end BitShift

section WheelController

variable {r k : ℕ} {s online : Bool}

theorem index_shift (i : Fin (r+1)) :
    keep true k i.val≤keep true k (i+1).val+1 := by
  simp only [keep_later]
  have hh : (i+1).val≤ i.val+1 := by
    rw [Fin.val_add]
    have he : (1 : Fin (r+1)).val≤1 := by
      exact Nat.mod_le 1 (r+1)
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left he i.val)
  omega

def wheelWriter (r : ℕ) (s : Bool) (k : ℕ) :
    Writer (Pulse r) (FirstCells r s true k) where
  start := (⟨true,Or.inr rfl⟩,fun _ => noBits _,noBits _,noBits _)
  move m a :=
    (⟨method s a.mode,method_valid s a.mode⟩,
      fun i => truncateAt (index_shift i) (prepend (a.bit i) (m.2.1 (i+1))),
      slotStep m.2.2.1 a.up,slotStep m.2.2.2 a.down)

def registered (x : Delay r) (m : FirstCells r s online k) :=
  m.1.val=x.e ∧ (∀ i,inBin (x.p i).val (m.2.1 i)) ∧
    inBin x.u.val m.2.2.1 ∧ inBin x.w.val m.2.2.2

theorem writer_exact (s : Bool) (k : ℕ) (w : List (Pulse r)) :
    registered (delayAt s w) ((wheelWriter r s k).atWord w) := by
  induction w with
  | nil =>
    have hh (n : ℕ) : inBin 0 (noBits n) := by norm_num [inBin,noBits]
    exact ⟨rfl,fun _ => hh _,hh _,hh _⟩
  | cons a w ih =>
    obtain ⟨_,hp,hu,hw⟩ := ih
    exact ⟨rfl,fun i => truncate_exact (index_shift i)
      (prepend_exact (hp (i+1)) (a.bit i)),slot_step hu a.up,slot_step hw a.down⟩

theorem delay_range (s : Bool) (w : List (Pulse r)) :
    (∀ i,((delayAt s w).p i).val<1) ∧
      (delayAt s w).u.val<1 ∧ (delayAt s w).w.val<1 := by
  have he {x : Action} (hx : x.val<1) (a : Bool) : (pushDigit x a).val<1 := by
    cases a <;> simp only [pushDigit,step,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith only [hx]
  induction w with
  | nil => exact ⟨fun _ => zero_lt_one,zero_lt_one,zero_lt_one⟩
  | cons a w ih => exact ⟨fun i => he (ih.1 (i+1)) _,he ih.2.1 _,he ih.2.2 _⟩

def wheelEnd (s : Bool) (k : ℕ) (w : List (Pulse r)) : FirstCells r s false k :=
  let x := delayAt s w
  let h := delay_range s w
  (⟨x.e,delay_valid s w⟩,fun i => roundBin _ (x.p i).val ⟨(x.p i).property.1,h.1 i⟩,
    roundBin _ x.u.val ⟨x.u.property.1,h.2.1⟩,roundBin _ x.w.val ⟨x.w.property.1,h.2.2⟩)

theorem terminal_bins (s : Bool) (k : ℕ) (w : List (Pulse r)) :
    registered (delayAt s w) (wheelEnd s k w) :=
  let h := delay_range s w
  ⟨rfl,fun i => rounded _ ⟨((delayAt s w).p i).property.1,h.1 i⟩,
    rounded _ ⟨(delayAt s w).u.property.1,h.2.1⟩,
    rounded _ ⟨(delayAt s w).w.property.1,h.2.2⟩⟩

theorem wheel_history (r : ℕ) (s online : Bool) (k : ℕ) :
    ∃ f : List (Pulse r) → FirstCells r s online k, writes online f ∧
      ∀ w, registered (delayAt s w) (f w) := by
  cases online
  · exact ⟨wheelEnd s k,fun he => (Bool.false_ne_true he).elim,terminal_bins s k⟩
  exact ⟨(wheelWriter r s k).atWord,fun _ => ⟨_,rfl⟩,writer_exact s k⟩

end WheelController

section WheelSave

variable {r k : ℕ} {s online : Bool}

theorem front_precision {x : Delay r} {m : FirstCells r s online k}
    (h : registered x m) : dist (front (exposed x)) (front (exposed (sampled m)))≤
      7*pix k/2 := by
  obtain ⟨he,hp,hu,hw⟩ := h
  have hh := pix_pos k
  rw [dist_comm,←sq_le_sq₀ dist_nonneg (by positivity)]
  apply (exposed_upper (sampled m) x he).trans
  have h₀ := bin_squared (hp 0)
  have ha : (pix (keep online k (0:Fin (r+1)).val)/2)^2=(pix k/2)^2 := by rw [Fin.val_zero,keep_now]
  have hi := h₀.trans_eq ha
  change ((binAim m.2.2.1).val-x.u.val)^2+((binAim m.2.2.2).val-x.w.val)^2+
    40*((binAim (m.2.1 0)).val-(x.p 0).val)^2≤_
  linarith only [hi,bin_squared hu,bin_squared hw,sq_nonneg (pix k)]

def aimPoint (j : MidCells s k) :=
  branchTarget (binAim j.2.2.1) (binAim j.2.2.2) j.1.val j.2.1

def ampRead (u w : Action) := (amplitudeAt u w-4)/2

theorem ampRead_in (u w : Action) : 0≤ampRead u w ∧ ampRead u w<1 := by
  unfold ampRead
  constructor <;> linarith only [amplitude_range u w]

def ampBin (j : MidCells s k) :=
  roundBin k (ampRead (binAim j.2.2.1) (binAim j.2.2.2)) (ampRead_in _ _)

def wheelAnswer (l : LastCells k) : Report :=
  (8*sg l.1,sg l.2.1*(4+2*(binAim l.2.2).val))

def wheelDevice (r : ℕ) (s online : Bool) (k : ℕ) :
    SDevice (FirstCells r s online k) (MidCells s k) (LastCells k) where
  first m := (exposed (sampled m)).v
  write m z := (m.1,z,m.2.2)
  next j := face (aimPoint j)
  save j y := (j.2.1,y,ampBin j)
  answer := wheelAnswer

theorem answer_precision (j : MidCells s k) (y : Bool) :
    dist (projectionAt (aimPoint j) y)
      (asAnswer (wheelAnswer (j.2.1,y,ampBin j)))≤pix k := by
  rw [aimPoint,final_identity,←sq_le_sq₀ dist_nonneg (pix_pos k).le,dist_two]
  let u := binAim j.2.2.1
  let w := binAim j.2.2.2
  change (8*sg j.2.1-8*sg j.2.1)^2+
    (sg y*amplitudeAt u w-sg y*(4+2*(binAim (ampBin j)).val))^2≤pix k^2
  rw [sub_self,←mul_sub,mul_pow,sg_sq]
  have h : ((binAim (ampBin j)).val-ampRead u w)^2≤(pix k/2)^2 :=
    bin_squared (rounded k (ampRead_in u w))
  unfold ampRead at h
  linarith only [h]

theorem wheel_table (m : FirstCells r s online k) :
    mismatchFee (exposed (sampled m)) (testRow (wheelDevice r s online k) m)≤
      (pix k)^2 := by
  let c (z : Bool) := aimPoint (s:=s) (k:=k) (m.1,z,m.2.2)
  have hi (z) : dist (focus (exposed (sampled m)) z) (c z)≤0 := by
    rw [exposed,branch_identity]
    exact dist_self _ |>.le
  have hh : mismatchFee (exposed (sampled m)) (testRow (wheelDevice r s online k) m)≤
      (0+pix k)^2 :=
    committed_fee (pix_pos k).le rfl (fun _ => rfl) hi
      (fun z y => answer_precision (s:=s) (k:=k) (m.1,z,m.2.2) y)
  simpa using hh

end WheelSave

section WheelRates

variable {r k : ℕ} {s online : Bool}

theorem wheel_control {w : List (Pulse r)} {m : FirstCells r s online k}
    (h : registered (delayAt s w) m) :
    frameGap (wheel r s w) (testRow (wheelDevice r s online k) m)≤wheelRoof k := by
  have h₁ := front_precision h
  have h₂ := transferred_fee (pix_pos k).le h₁ (wheel_table m)
  refine (two_sided (by norm_num : (0:ℝ)≤1/8) (wheel_model s w).2 _).2.trans ?_
  unfold wheel wheelRoof
  linarith only [h₂,sq_nonneg (pix k)]

theorem wheel_sufficient (r : ℕ) (s online : Bool) (k : ℕ) :
    achieves online (wheel r s) (wheelRoof k) (wheelDevice r s online k) := by
  obtain ⟨f,hf,hg⟩ := wheel_history r s online k
  exact ⟨f,hf,fun w => wheel_control (hg w)⟩

theorem uniform_ratio (k : ℕ) : wheelRoof k≤2^17*wheelFloor k := by
  unfold wheelRoof wheelFloor
  linarith only [sq_nonneg (pix k)]

theorem wheel_rates (r : ℕ) (s online : Bool) (k : ℕ) :
    achieves online (wheel r s) (wheelRoof k) (wheelDevice r s online k) ∧
    ∀ (M K L : Type) [Fintype M] [Fintype K] [Fintype L] (D : SDevice M K L),
    achieves online (wheel r s) (wheelFloor k) D →
    Fintype.card (FirstCells r s online k)≤Fintype.card M ∧
    Fintype.card (MidCells s k)≤Fintype.card K ∧
    Fintype.card (LastCells k)≤Fintype.card L :=
  ⟨wheel_sufficient r s online k,fun _ _ _ _ _ _ _ h => wheel_necessary h⟩

end WheelRates

end Feedback

#print axioms Feedback.keep_now
#print axioms Feedback.keep_later
#print axioms Feedback.depth_terminal
#print axioms Feedback.depth_zero
#print axioms Feedback.depth_recur
#print axioms Feedback.depth_increment
#print axioms Feedback.tape_size
#print axioms Feedback.first_size
#print axioms Feedback.mid_size
#print axioms Feedback.last_size
#print axioms Feedback.fine_pixel
#print axioms Feedback.point_spec
#print axioms Feedback.bin_separate
#print axioms Feedback.bin_equal
#print axioms Feedback.bin_unique
#print axioms Feedback.height_unique
#print axioms Feedback.now_unique
#print axioms Feedback.lag_exact
#print axioms Feedback.lag_close
#print axioms Feedback.lag_unique
#print axioms Feedback.sampled_unique
#print axioms Feedback.amplitude_sq
#print axioms Feedback.amplitude_range
#print axioms Feedback.branch_identity
#print axioms Feedback.branch_norm
#print axioms Feedback.final_identity
#print axioms Feedback.front_tip
#print axioms Feedback.final_tip
#print axioms Feedback.sign_kept
#print axioms Feedback.tip_unique
#print axioms Feedback.amp_shift
#print axioms Feedback.final_unique
#print axioms Feedback.mid_separate
#print axioms Feedback.end_separate
#print axioms Feedback.net_bound
#print axioms Feedback.first_bound
#print axioms Feedback.increase_budget
#print axioms Feedback.wheel_necessary
#print axioms Feedback.wheel_names
#print axioms Feedback.prepend_exact
#print axioms Feedback.truncate_exact
#print axioms Feedback.rounded
#print axioms Feedback.bin_squared
#print axioms Feedback.index_shift
#print axioms Feedback.writer_exact
#print axioms Feedback.delay_range
#print axioms Feedback.terminal_bins
#print axioms Feedback.wheel_history
#print axioms Feedback.front_precision
#print axioms Feedback.ampRead_in
#print axioms Feedback.answer_precision
#print axioms Feedback.wheel_table
#print axioms Feedback.wheel_control
#print axioms Feedback.wheel_sufficient
#print axioms Feedback.uniform_ratio
#print axioms Feedback.wheel_rates
