import Std

/- One reliable label before a rotated receipt, then one-lie threshold search.
   Answer transcripts are stored most-recent first. All results deterministic. -/
namespace Frontier
set_option maxHeartbeats 1000000

abbrev Plan := List Bool → Nat

def loss (x d cut : Nat) (bit : Bool) : Nat :=
  if bit then (if x < cut then 0 else 1)
  else (if x + d < cut then 1 else 0)

def cost (p : Plan) (x d : Nat) : List Bool → Nat
  | [] => 0
  | b :: h => cost p x d h + loss x d (p h) b

def Solves (q d : Nat) (hit : Nat → Prop) (p : Plan) : Prop :=
  ∀ h : List Bool, h.length = q → ∀ i j, hit i → hit j →
    cost p i d h ≤ 1 → cost p j d h ≤ 1 → i = j

def Search (q n : Nat) : Prop := ∃ p, Solves q 0 (fun i => i < n) p

def Capacity (q c : Nat) : Prop := ∀ n, Search q n ↔ n ≤ c

def truthful (p : Plan) (x : Nat) : Nat → List Bool
  | 0 => []
  | q+1 => let h := truthful p x q; decide (x < p h) :: h

theorem truth_len (p : Plan) (x q : Nat) : (truthful p x q).length = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [truthful,ih]

theorem shared_truth (p : Plan) (x y d q : Nat) (a : x ≤ y) (b : y ≤ x+d) :
    cost p x d (truthful p y q) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [truthful,cost,ih,Nat.zero_add]
    by_cases e : y < p (truthful p y q)
    · simp [e,loss,show x < p (truthful p y q) by omega]
    · simp [e,loss,show ¬ x+d < p (truthful p y q) by omega]

theorem spaced {q d i j : Nat} {s : Nat → Prop} {p : Plan}
    (g : Solves q d s p) (a : s i) (b : s j) (lt : i < j) : i+d < j := by
  apply Classical.byContradiction; intro h
  have t := g (truthful p j q) (truth_len p j q) i j a b
    (by rw [shared_truth p i j d q (by omega) (by omega)]; omega)
    (by rw [shared_truth p j j d q (by omega) (by omega)]; omega)
  omega

def bits : List Bool → Nat
  | [] => 0
  | b :: h => 2 * bits h + (if b then 1 else 0)

theorem bits_bound (h : List Bool) : bits h < 2^h.length := by
  induction h with
  | nil => simp [bits]
  | cons b h ih =>
    rw [List.length_cons,Nat.pow_succ,bits]
    split <;> omega

theorem bits_inj (h k : List Bool) (e : h.length = k.length) (m : bits h = bits k) :
    h = k := by
  induction h generalizing k with
  | nil => cases k <;> simp_all
  | cons b h ih =>
    cases k with
    | nil => simp at e
    | cons a k =>
      simp only [List.length_cons] at e
      have eq : bits h = bits k := by
        rw [bits,bits] at m
        split at m <;> split at m <;> omega
      have hk := ih k (by omega) eq
      subst k
      cases b <;> cases a <;> simp_all [bits]

theorem pigeon {N K : Nat} (f : Fin N → Nat) (b : ∀ i, f i < K)
    (inj : Function.Injective f) : N ≤ K := by
  have nd : ((List.finRange N).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange N).imp (fun ne => inj.ne ne)
  have sub : ((List.finRange N).map f) ⊆ List.range K := by
    intro t ht
    obtain ⟨i,_,e⟩ := List.mem_map.mp ht
    rw [← e]; exact List.mem_range.mpr (b i)
  simpa using nd.length_le_of_subset sub

theorem search_bound {q n : Nat} (h : Search q n) : n ≤ 2^q := by
  obtain ⟨p,g⟩ := h
  apply pigeon (fun i : Fin n => bits (truthful p i.val q))
  · intro i
    simpa only [truth_len] using bits_bound (truthful p i.val q)
  · intro i j e
    have eq := bits_inj (truthful p i.val q) (truthful p j.val q)
      (by simp only [truth_len]) e
    apply Fin.ext
    apply g _ (truth_len p i.val q) i.val j.val i.isLt j.isLt
    · rw [shared_truth p i.val i.val 0 q (by omega) (by omega)]; omega
    · rw [eq,shared_truth p j.val j.val 0 q (by omega) (by omega)]; omega

theorem search_mono {q m n : Nat} (h : Search q n) (le : m ≤ n) : Search q m := by
  obtain ⟨p,g⟩ := h
  exact ⟨p,fun a e i j hi hj => g a e i j (Nat.lt_of_lt_of_le hi le) (Nat.lt_of_lt_of_le hj le)⟩

theorem capacity_exists (q : Nat) : ∃ c, Capacity q c := by
  have h : ∀ b, ∃ c, Search q c ∧ ∀ n ≤ b, Search q n → n ≤ c := by
    intro b
    induction b with
    | zero => exact ⟨0,⟨fun _ => 0,fun _ _ i _ hi => by omega⟩,fun _ hn _ => hn⟩
    | succ b ih =>
      by_cases y : Search q (b+1)
      · exact ⟨b+1,y,fun _ hn _ => hn⟩
      · obtain ⟨c,hc,k⟩ := ih
        refine ⟨c,hc,?_⟩
        intro n hn hq
        have : n ≠ b+1 := by intro e; subst n; contradiction
        exact k n (by omega) hq
  obtain ⟨c,hc,k⟩ := h (2^q)
  exact ⟨c,fun n => ⟨fun t => k n (search_bound t) t, search_mono hc⟩⟩

theorem repeat_cost (h : List Bool) :
    cost (fun _ => 1) 0 0 h + cost (fun _ => 1) 1 0 h = h.length := by
  induction h with
  | nil => rfl
  | cons b h ih => cases b <;> simp [cost,loss] <;> omega

theorem two_possible {q c : Nat} (h : Capacity q c) (hq : 3 ≤ q) : 2 ≤ c := by
  apply (h 2).mp
  refine ⟨fun _ => 1, ?_⟩
  intro h e i j hi hj a b
  change i < 2 at hi
  change j < 2 at hj
  have r := repeat_cost h
  by_cases m : i = j
  · exact m
  · by_cases n : i = 0
    · have : j = 1 := by omega
      subst i; subst j; omega
    · have : i = 1 := by omega
      have : j = 0 := by omega
      subst i; subst j; omega

/- Generic count over half-open intervals of naturals. -/
def total (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f a k + f (a+k)

theorem split_total (f : Nat → Nat) (a b c : Nat) :
    total f a (b+c) = total f a b + total f (a+b) c := by
  induction c with
  | zero => simp [total]
  | succ c ih => simp [total,ih,Nat.add_assoc]

theorem same_total (f g : Nat → Nat) (a b n : Nat)
    (e : ∀ i < n, f (a+i) = g (b+i)) :
    total f a n = total g b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,e n (by omega),ih (fun i t => e i (by omega))]

theorem interval_slide (f : Nat → Nat) (a n : Nat) :
    total f (a+1) n + f a = total f a n + f (a+n) := by
  have h := split_total f a 1 n
  rw [Nat.add_comm 1 n,total] at h
  simpa [total,Nat.add_comm] using h.symm

theorem interval_period (f : Nat → Nat) (n a : Nat)
    (per : ∀ i, f (i+n) = f i) : total f a n = total f 0 n := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have t := interval_slide f a n
    rw [per] at t
    omega

def marks (E : Nat → Nat) (tag : Nat) (x : Nat) : Nat := if E x = tag then 1 else 0
def rank (E : Nat → Nat) (tag a i : Nat) : Nat := total (marks E tag) a i

variable {E : Nat → Nat} {q c tag a W d i j : Nat}

theorem rank_mono (E : Nat → Nat) (tag a : Nat) (h : i ≤ j) :
    rank E tag a i ≤ rank E tag a j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold rank; rw [split_total]; omega

theorem rank_lt (e : E (a+i) = tag) (h : i < j) :
    rank E tag a i < rank E tag a j := by
  have m := rank_mono E tag a (show i+1 ≤ j by omega)
  unfold rank at *
  rw [total,marks,ite_eq_left e] at m
  omega

theorem rank_surj (h : j < rank E tag a W) :
    ∃ i, i < W ∧ E (a+i) = tag ∧ rank E tag a i = j := by
  induction W with
  | zero => simp [rank,total] at h
  | succ W ih =>
    by_cases z : j < rank E tag a W
    · obtain ⟨i,b,g,t⟩ := ih z
      exact ⟨i,by omega,g,t⟩
    · unfold rank at *
      rw [total,marks] at h
      split at h
      · exact ⟨W,by omega,by assumption,by omega⟩
      · omega

def Sparse (E : Nat → Nat) (tag a W d : Nat) : Prop :=
  ∀ i j, i < j → j < W → E (a+i) = tag → E (a+j) = tag → i+d < j

def Local (E : Nat → Nat) (tag a W d q : Nat) : Prop :=
  ∃ p, Solves q d (fun i => i < W ∧ E (a+i) = tag) p

theorem rank_cost_lower (p : Plan) (b : i < W) (e : E (a+i) = tag) (h : List Bool) :
    cost p i d h ≤ cost (fun l => rank E tag a (min W (p l))) (rank E tag a i) 0 h := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons y h ih =>
    rw [cost,cost]
    apply Nat.add_le_add ih
    by_cases u : i < p h
    · have k := rank_lt e (show i < min W (p h) by omega)
      cases y <;> simp [loss,k,u] <;> split <;> omega
    · have k := rank_mono E tag a (show min W (p h) ≤ i by omega)
      cases y <;> simp [loss,u,show ¬i+d<p h by omega,Nat.not_lt.mpr k]

theorem local_necessary (sol : Local E tag a W d q) :
    Sparse E tag a W d ∧ Search q (rank E tag a W) := by
  obtain ⟨p,h⟩ := sol
  constructor
  · exact fun i j ij jw e u => spaced h ⟨by omega,e⟩ ⟨jw,u⟩ ij
  · refine ⟨fun l => rank E tag a (min W (p l)),?_⟩
    intro hist len r s hr hs v w
    obtain ⟨i,iw,ei,ri⟩ := rank_surj hr
    obtain ⟨j,jw,ej,rj⟩ := rank_surj hs
    subst r; subst s
    have eq := h hist len i j ⟨iw,ei⟩ ⟨jw,ej⟩
      (Nat.le_trans (rank_cost_lower p iw ei hist) v)
      (Nat.le_trans (rank_cost_lower p jw ej hist) w)
    rw [eq]

theorem translate_cut (z : Sparse E tag a W d) (k : Nat) :
    ∃ t, ∀ i, i < W → E (a+i) = tag →
      (rank E tag a i < k → i+d < t) ∧ (k ≤ rank E tag a i → t ≤ i) := by
  by_cases b : k < rank E tag a W
  · obtain ⟨j,jw,ej,rj⟩ := rank_surj b
    refine ⟨j,?_⟩
    intro i iw ei
    constructor
    · intro l
      by_cases m : i < j
      · exact z i j m jw ei ej
      · have := rank_mono E tag a (show j ≤ i by omega)
        omega
    · intro l
      by_cases m : i < j
      · have := rank_lt ei m; omega
      · omega
  · refine ⟨W+d,?_⟩
    intro i iw ei
    have := rank_lt ei iw
    omega

theorem local_sufficient (z : Sparse E tag a W d) (g : Search q (rank E tag a W)) :
    Local E tag a W d q := by
  obtain ⟨p,h⟩ := g
  let u (l : List Bool) := Classical.choose (translate_cut z (p l))
  have same : ∀ i, i < W → E (a+i) = tag → ∀ l, cost p (rank E tag a i) 0 l = cost u i d l := by
    intro i iw ei l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [cost,cost,ih]
      have t := Classical.choose_spec (translate_cut z (p l)) i iw ei
      change (rank E tag a i < p l → i+d < u l) ∧ (p l ≤ rank E tag a i → u l ≤ i) at t
      by_cases k : rank E tag a i < p l
      · have high := t.1 k
        cases b <;> simp [loss,k,high,show i < u l by omega]
      · have low := t.2 (by omega)
        cases b <;> simp [loss,k,show ¬i+d < u l by omega, show ¬i < u l by omega]
  refine ⟨u,?_⟩
  intro l len i j hi hj a1 a2
  obtain ⟨iw,ei⟩ := hi
  obtain ⟨jw,ej⟩ := hj
  have e := h l len _ _ (rank_lt ei iw) (rank_lt ej jw)
    (by rw [same i iw ei]; exact a1) (by rw [same j jw ej]; exact a2)
  by_cases m : i < j
  · have := rank_lt ei m; omega
  · by_cases n : j < i
    · have := rank_lt ej n; omega
    · omega

theorem local_iff (cap : Capacity q c) :
    Local E tag a W d q ↔ Sparse E tag a W d ∧ rank E tag a W ≤ c := by
  constructor
  · intro g
    obtain ⟨s,r⟩ := local_necessary g
    exact ⟨s, (cap _).mp r⟩
  · intro g
    exact local_sufficient g.1 ((cap _).mpr g.2)

/- A legal code is periodic on the design cycle; the receiver learns
   a rotation a and the emitted tag before making the fresh readings. -/
def Legal (q W : Nat) (E : Nat → Nat) : Prop :=
  (∀ i, E (i+2*W) = E i) ∧ ∀ a tag, Local E tag a W 2 q

def Autonomous (q W M K : Nat) : Prop :=
  ∃ E s step emit : Nat → Nat, Legal q W E ∧ (∀ i, E i < K) ∧
  (∀ i, s i < M) ∧ (∀ i, s (i+1) = step (s i)) ∧
  ∀ i < 2*W, E i = emit (s i)

theorem constant_total {f : Nat → Nat} {n k : Nat}
    (h : ∀ i < n, f (a+i) = k) : total f a n = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,h n (by omega),Nat.succ_mul,ih (fun i u => h i (by omega))]

theorem mass_four (h : ∀ i, E i < 4) (n : Nat) :
    rank E 0 0 n + rank E 1 0 n + rank E 2 0 n + rank E 3 0 n = n := by
  unfold rank
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := h (0+n)
    simp only [total,marks]
    split <;> split <;> split <;> split <;> omega

theorem need_four {K : Nat} (cap : Capacity q c) (cc : 2 ≤ c) (w : W+1 = 4*c)
    (leg : Legal q W E) (e : ∀ i, E i < K) : 4 ≤ K := by
  by_cases h : 4 ≤ K
  · exact h
  · have t := mass_four (E:=E) (fun i => by have := e i; omega) W
    have z : rank E 3 0 W = W*0 := by
      apply constant_total
      intro i _
      have := e (0+i)
      unfold marks; split <;> omega
    have z0 := ((local_iff cap).mp (leg.2 0 0)).2
    have z1 := ((local_iff cap).mp (leg.2 0 1)).2
    have z2 := ((local_iff cap).mp (leg.2 0 2)).2
    omega

theorem double_bound (cap : Capacity q c) (leg : Legal q W E) (k : Nat) :
    rank E k 0 (2*W) ≤ 2*c := by
  have u := ((local_iff cap).mp (leg.2 0 k)).2
  have v := ((local_iff cap).mp (leg.2 (0+W) k)).2
  unfold rank at *
  rw [show 2*W = W+W by omega,split_total]
  omega

theorem saturated (cap : Capacity q c) (w : W+1 = 4*c)
    (leg : Legal q W E) (e : ∀ i, E i < 4) :
    ∃ k, ∀ a, total (marks E k) a W = c := by
  have ex : ∃ k, rank E k 0 (2*W) = 2*c := by
    have t := mass_four e (2*W)
    have z0 := double_bound cap leg 0
    have z1 := double_bound cap leg 1
    have z2 := double_bound cap leg 2
    have z3 := double_bound cap leg 3
    apply Classical.byContradiction
    intro h
    have v (k : Nat) : rank E k 0 (2*W) ≠ 2*c := fun eq => h ⟨k,eq⟩
    have := v 0; have := v 1; have := v 2; have := v 3
    omega
  obtain ⟨k,t⟩ := ex
  refine ⟨k,?_⟩
  intro a
  have eq := interval_period (marks E k) (2*W) a (fun i => by simp [marks,leg.1])
  unfold rank at t
  rw [t] at eq
  have s := ((local_iff cap).mp (leg.2 a k)).2
  have u := ((local_iff cap).mp (leg.2 (a+W) k)).2
  unfold rank at s u
  rw [show 2*W = W+W by omega,split_total] at eq
  omega

theorem total_pair (f g : Nat → Nat) (a n : Nat) :
    total (fun i => f i + g i) a n = total f a n + total g a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,total,total]; omega

theorem exchange (f : Nat → Nat) (a p w : Nat) :
    total (fun i => total f i w) a p = total (fun i => total f i p) a w := by
  induction p with
  | zero =>
    have h := constant_total (f:=fun i => total f i 0) (a:=a) (n:=w) (k:=0) (fun _ _ => rfl)
    rw [h]; simp [total]
  | succ p ih =>
    change total (fun i => total f i w) a p + total f (a+p) w =
      total (fun i => total f i p + f (i+p)) a w
    rw [ih,total_pair]
    congr 1
    apply same_total
    intro i _
    simp [Nat.add_comm,Nat.add_left_comm]

theorem period_rigidity {f : Nat → Nat} {p : Nat}
    (w : W+1 = 4*c) (sat : ∀ i, total f i W = c)
    (pos : p > 0) (rep : ∀ i < W, f (a+i+p) = f (a+i)) : W ≤ p := by
  have const : ∀ i ≤ W, total f (a+i) p = total f a p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have e := interval_slide f (a+i) p
      rw [rep i (by omega)] at e
      have := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have identity := exchange f a p W
  rw [constant_total (k:=c) (fun i _ => sat (a+i)),
      constant_total (k:=total f a p) (fun i hh => const i (by omega))] at identity
  have hg : W ∣ p*(W+1) := by
    rw [w,show p*(4*c) = (p*c)*4 by
      rw [Nat.mul_comm 4 c,Nat.mul_assoc],identity, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  rw [Nat.mul_add,Nat.mul_one] at hg
  have d := Nat.dvd_sub hg (Nat.dvd_mul_left W p)
  rw [Nat.add_sub_cancel_left] at d
  exact Nat.le_of_dvd pos d

theorem cycle_repeat {s step : Nat → Nat} {m n : Nat}
    (tick : ∀ i, s (i+1) = step (s i)) (e : s m = s n) (i : Nat) :
    s (m+i) = s (n+i) := by
  induction i with
  | zero => exact e
  | succ i ih => rw [← Nat.add_assoc,← Nat.add_assoc,tick,tick,ih]

theorem rigid_machine {M : Nat} {s step emit : Nat → Nat}
    (cap : Capacity q c) (w : W+1 = 4*c)
    (leg : Legal q W E) (e : ∀ i, E i < 4)
    (size : ∀ i, s i < M) (tick : ∀ i, s (i+1) = step (s i))
    (out : ∀ i < 2*W, E i = emit (s i)) : W ≤ M := by
  obtain ⟨k,sat⟩ := saturated cap w leg e
  have inj : ∀ m n, m < n → n < W → s m ≠ s n := by
    intro m n mn nw eq
    have rep : ∀ i < W, marks E k (m+i+(n-m)) = marks E k (m+i) := by
      intro i iw
      have t := cycle_repeat tick eq i
      rw [show m+i+(n-m)=n+i by omega]
      unfold marks
      rw [out _ (by omega),out _ (by omega), t]
    have := period_rigidity w sat (by omega : n-m > 0) rep
    omega
  apply pigeon (N:=W) (fun i => s i.val) (fun _ => size _)
  intro i j eq
  apply Fin.ext
  by_cases h : i.val < j.val
  · exact False.elim (inj i j h j.isLt eq)
  · by_cases l : j.val < i.val
    · exact False.elim (inj j i l i.isLt eq.symm)
    · omega

theorem fold_period (leg : Legal q W E) (w : 0 < W) (i : Nat) :
    E i = E (i % (2*W)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 2*W
    · rw [Nat.mod_eq_of_lt h]
    · have hle : 2*W ≤ i := by omega
      have u := leg.1 (i-2*W)
      rw [Nat.sub_add_cancel hle] at u
      rw [u,Nat.mod_eq_sub_mod hle]
      exact ih _ (by omega)

theorem small_work_impossible {K M : Nat} (cap : Capacity q c)
    (cc : 2 ≤ c) (w : W+1 = 4*c) (g : Autonomous q W M K) : 5 ≤ M := by
  obtain ⟨E,s,step,emit,leg,_,size,tick,out⟩ := g
  by_cases h : 5 ≤ M
  · exact h
  · let Y (i : Nat) := s (i%(2*W))
    have view (i : Nat) : E i = emit (Y i) := by
      rw [fold_period leg (by omega)]
      exact out _ (Nat.mod_lt _ (by omega))
    have l : Legal q W Y := by
      constructor
      · intro i; simp [Y,Nat.add_mod_right]
      · intro a tag
        obtain ⟨p,hp⟩ := leg.2 a (emit tag)
        refine ⟨p,?_⟩
        intro l len i j hi hj
        exact hp l len i j ⟨hi.1,by rw [view,hi.2]⟩ ⟨hj.1,by rw [view,hj.2]⟩
    have e : ∀ i, Y i < 4 := fun i => Nat.lt_of_lt_of_le (size _) (by omega)
    have r := rigid_machine (s:=s) (emit:=id) cap w l e size tick
      (fun i b => by simp [Y,Nat.mod_eq_of_lt b])
    omega

theorem four_upper_necessity {M K : Nat} (cap : Capacity q c) (w : W+1 = 4*c)
    (g : Autonomous q W M K) (k : K ≤ 4) : W ≤ M := by
  obtain ⟨E,s,step,emit,l,e,b,t,r⟩ := g
  exact rigid_machine cap w l (fun i => Nat.lt_of_lt_of_le (e i) k) b t r

theorem short_count (sp : Sparse E tag a W 3) (b : W ≤ 4) :
    rank E tag a W ≤ 1 := by
  by_cases h : 1 < rank E tag a W
  · obtain ⟨i,iw,ei,ri⟩ := rank_surj (show 0 < rank E tag a W by omega)
    obtain ⟨j,jw,ej,rj⟩ := rank_surj h
    by_cases u : i < j
    · have := sp i j u jw ei ej; omega
    · have := rank_mono E tag a (show j ≤ i by omega)
      omega
  · omega

theorem sparse_count (sp : Sparse E tag a W 3) (b : W ≤ 4*c) :
    rank E tag a W ≤ c := by
  induction c generalizing W a with
  | zero =>
    have : W = 0 := by omega
    simp [rank,this,total]
  | succ c ih =>
    by_cases u : W ≤ 4
    · have := short_count sp u; omega
    · have fst : Sparse E tag a 4 3 := fun i j ij jw => sp i j ij (by omega)
      have snd : Sparse E tag (a+4) (W-4) 3 := by
        intro i j ij jw ei ej
        rw [Nat.add_assoc] at ei ej
        have := sp (4+i) (4+j) (by omega) (by omega) ei ej
        omega
      have e := short_count fst (by omega)
      have g := ih snd (by omega)
      have m := split_total (marks E tag) a 4 (W-4)
      rw [show 4+(W-4)=W by omega] at m
      unfold rank at *
      omega

theorem mod_near {n : Nat} (nn : 4 ≤ n) (u : Nat) (k : Nat) (r : k ≤ 3) :
    (u+k)%n = if u%n+k < n then u%n+k else u%n+k-n := by
  have h := Nat.mod_lt u (show n>0 by omega)
  rw [← Nat.mod_add_mod u n k]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ u%n+k)]
    exact Nat.mod_eq_of_lt (by omega)

def reset (W x : Nat) := (x%W)%4

theorem reset_sparse (cc : 2 ≤ c) (w : W+1 = 4*c) (a tag : Nat) :
    Sparse (reset W) tag a W 2 := by
  intro i j ij _ hi hj
  apply Classical.byContradiction; intro k
  unfold reset at hi hj
  rw [show a+j = a+i+(j-i) by omega,mod_near (by omega : 4 ≤ W) _ _ (by omega)] at hj
  have := Nat.mod_lt (a+i) (show 0<W by omega)
  split at hj <;> omega

theorem reset_capacity (_cc : 2 ≤ c) (w : W+1 = 4*c) (a tag : Nat) :
    rank (reset W) tag a W ≤ c := by
  have per : ∀ i, marks (reset W) tag (i+W) = marks (reset W) tag i := by
    intro i; unfold marks reset; rw [Nat.add_mod_right]
  have sp : Sparse (reset W) tag 0 W 3 := by
    intro i j ij jw hi hj
    simp only [reset,Nat.zero_add,Nat.mod_eq_of_lt jw,
      Nat.mod_eq_of_lt (show i<W by omega)] at hi hj
    omega
  unfold rank
  rw [interval_period _ _ _ per]
  exact sparse_count sp (by omega : W ≤ 4*c)

theorem reset_possible {M K : Nat} (cap : Capacity q c) (cc : 2 ≤ c)
    (w : W+1 = 4*c) (b : W ≤ M) (k : 4 ≤ K) : Autonomous q W M K := by
  let s (i : Nat) := i%W
  let t (v : Nat) := (v+1)%W
  refine ⟨reset W,s,t,(fun v => v%4),⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i
    unfold reset
    rw [show i+2*W = i+W+W by omega,Nat.add_mod_right,Nat.add_mod_right]
  · intro a tag
    exact (local_iff cap).mpr ⟨reset_sparse cc w a tag, reset_capacity cc w a tag⟩
  · intro i; unfold reset; omega
  · intro i; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) b
  · intro i; exact (Nat.mod_add_mod i W 1).symm
  · intro i _; rfl

def six (x : Nat) := if x < 2 then x else 2+(x-2)%4
def wrapSix (W x : Nat) := six (x%(2*W))

theorem six_bound (x : Nat) : six x < 6 := by
  unfold six; split <;> omega

theorem six_step (x : Nat) : six (x+1) = (if six x = 5 then 2 else six x + 1) := by
  unfold six; split <;> split <;> split <;> omega

theorem six_sparse (_cc : 2 ≤ c) (w : W+1 = 4*c) (a tag : Nat) :
    Sparse (wrapSix W) tag a W 3 := by
  intro i j ij _ hi hj
  apply Classical.byContradiction; intro k
  unfold wrapSix at hi hj
  rw [show a+j = a+i+(j-i) by omega,mod_near (by omega : 4 ≤ 2*W) _ _ (by omega)] at hj
  have := Nat.mod_lt (a+i) (show 0<2*W by omega)
  split at hj <;> unfold six at hi hj <;> split at hi <;> split at hj <;> omega

theorem six_possible {M K : Nat} (cap : Capacity q c) (cc : 2 ≤ c)
    (w : W+1 = 4*c) (b : 6 ≤ M) (k : 6 ≤ K) : Autonomous q W M K := by
  refine ⟨wrapSix W,six,(fun v => if v = 5 then 2 else v+1),id,
    ⟨?_,?_⟩,?_,?_,six_step,?_⟩
  · intro i; simp [wrapSix,Nat.add_mod_right]
  · intro a tag
    have r := six_sparse cc w a tag
    apply (local_iff cap).mpr
    refine ⟨?_,sparse_count r (by omega : W ≤ 4*c)⟩
    intro i j ij jw ei ej
    have := r i j ij jw ei ej; omega
  · intro i; exact Nat.lt_of_lt_of_le (six_bound _) k
  · intro i; exact Nat.lt_of_lt_of_le (six_bound _) b
  · intro i u; simp [wrapSix,Nat.mod_eq_of_lt u]

theorem power_two_cases (n : Nat) : 2^n ≤ 4 ∨ 8 ≤ 2^n := by
  by_cases b : n ≤ 2
  · exact Or.inl (Nat.pow_le_pow_right (n:=2) (by decide) b)
  · exact Or.inr (Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤n by omega))

/-- Exact worst-case working-state versus stored-bit tradeoff.
   W is a receipt length; the source has 2W possible stopping indices. -/
theorem binary_frontier (cap : Capacity q c) (cc : 2 ≤ c) (w : W+1 = 4*c)
    (working stored : Nat) :
    Autonomous q W (2^working) (2^stored) ↔
    ((4 ≤ 2^stored ∧ W ≤ 2^working) ∨ (8 ≤ 2^stored ∧ 8 ≤ 2^working)) := by
  constructor
  · intro g
    have lb := small_work_impossible cap cc w g
    have k : 4 ≤ 2^stored := by
      obtain ⟨E,_,_,_,l,e,_⟩ := g
      exact need_four cap cc w l e
    rcases power_two_cases stored with h | h
    · exact Or.inl ⟨k,four_upper_necessity cap w g h⟩
    · have t := power_two_cases working
      exact Or.inr ⟨h,by omega⟩
  · rintro (⟨k,b⟩ | ⟨k,b⟩)
    · exact reset_possible cap cc w b k
    · exact six_possible cap cc w (by omega) (by omega)

/- General cyclic menus. The old encoder is not told which receipt,
   rotation, comparison budget or calibration radius is coming. -/
def calendar (N A x : Nat) := ((x*A)%N) / A
def lap (N A x : Nat) := x*A / N

variable {N A K : Nat}

theorem calendar_size (hn : 0 < N) (ha : 0 < A) (room : N ≤ K*A) (x : Nat) :
    calendar N A x < K := by
  apply (Nat.div_lt_iff_lt_mul ha).mpr
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) room

theorem calendar_period (N A i : Nat) : calendar N A (i+N) = calendar N A i := by
  simp [calendar,Nat.add_mul,Nat.add_mul_mod_self_left]

theorem lap_slice (ha : 0 < A) (hi : calendar N A i = tag) :
    N*lap N A i + tag*A ≤ i*A ∧ i*A < N*lap N A i + tag*A + A := by
  have m := Nat.div_add_mod (i*A) N
  have b := Nat.div_mul_le_self (i*A%N) A
  have e := Nat.lt_div_mul_add (a:=i*A%N) ha
  unfold calendar at hi
  rw [hi] at b e
  unfold lap
  omega

theorem lap_jumps (ha : 0 < A) (hi : calendar N A i = tag)
    (hj : calendar N A j = tag) (ij : i < j) : lap N A i < lap N A j := by
  have l := lap_slice ha hi
  have u := lap_slice ha hj
  have m := Nat.mul_le_mul_right A (show i+1≤j by omega)
  rw [Nat.succ_mul] at m
  apply Classical.byContradiction; intro h
  have t := Nat.mul_le_mul_left N (show lap N A j ≤ lap N A i by omega)
  omega

theorem lap_bounded (ha : 0 < A) (hi : calendar N A i = tag)
    (hj : calendar N A j = tag) (ij : j < i+W) (b : W*A ≤ N*c) :
    lap N A j < lap N A i + c := by
  have l := lap_slice ha hi
  have u := lap_slice ha hj
  have m := Nat.mul_le_mul_right A (show j+1 ≤ i+W by omega)
  rw [Nat.succ_mul,Nat.add_mul] at m
  apply Classical.byContradiction; intro h
  have t := Nat.mul_le_mul_left N (show lap N A i+c ≤ lap N A j by omega)
  rw [Nat.mul_add] at t
  omega

theorem calendar_limit (ha : 0 < A) (b : W*A ≤ N*c) (tag a : Nat) :
    rank (calendar N A) tag a W ≤ c := by
  by_cases h : rank (calendar N A) tag a W = 0
  · omega
  · let r := rank (calendar N A) tag a W
    have ex (t : Fin r) := rank_surj (E:=calendar N A) (a:=a) (tag:=tag) t.isLt
    let idx (t : Fin r) := Classical.choose (ex t)
    have prop (t : Fin r) : idx t < W ∧ calendar N A (a+idx t) = tag ∧
        rank (calendar N A) tag a (idx t) = t.val := Classical.choose_spec (ex t)
    have ord : ∀ u v : Fin r, u.val < v.val → idx u < idx v := by
      intro u v uv
      apply Classical.byContradiction; intro y
      have m := rank_mono (calendar N A) tag a (show idx v ≤ idx u by omega)
      rw [(prop u).2.2,(prop v).2.2] at m
      omega
    let g (t : Fin r) := lap N A (a+idx t)
    have lt : ∀ u v : Fin r, u.val < v.val → g u < g v := by
      intro u v uv
      exact lap_jumps ha (prop u).2.1 (prop v).2.1 (Nat.add_lt_add_left (ord u v uv) a)
    let z : Fin r := ⟨0,by unfold r; omega⟩
    have lo (t : Fin r) : g z ≤ g t := by
      by_cases x : z.val < t.val
      · exact Nat.le_of_lt (lt _ _ x)
      · have eq : t = z := Fin.ext (by have z0 : z.val = 0 := rfl; omega)
        rw [eq]; exact Nat.le_refl _
    apply pigeon (N:=r) (fun t => g t - g z)
    · intro t
      have iw := (prop t).1
      have u : g t < g z + c := lap_bounded ha (prop z).2.1 (prop t).2.1 (by omega) b
      have := lo t
      omega
    · intro u v e
      change g u - g z = g v - g z at e
      have := lo u; have := lo v
      apply Fin.ext
      by_cases m : u.val < v.val
      · have := lt u v m; omega
      · by_cases n : v.val < u.val
        · have := lt v u n; omega
        · omega

theorem calendar_clearance (ha : 0 < A) (b : min W (d+1) * A ≤ N) (tag a : Nat) :
    Sparse (calendar N A) tag a W d := by
  intro i j ij jw ei ej
  apply Classical.byContradiction; intro y
  have l := lap_jumps ha ei ej (by omega)
  have u := lap_bounded (W:=min W (d+1)) (c:=1) ha ei ej (by omega)
    (by simpa using b)
  omega

theorem total_bound (f : Nat → Nat) (n k : Nat) (b : ∀ i, f i ≤ k) :
    total f 0 n ≤ n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.succ_mul]; exact Nat.add_le_add ih (b _)

theorem coverage (per : ∀ i, E (i+N) = E i) (h : ∀ i, rank E tag i W ≤ c) :
    W*rank E tag 0 N ≤ N*c := by
  have ex := exchange (marks E tag) 0 N W
  have e : ∀ i, marks E tag (i+N) = marks E tag i := by
    intro i; unfold marks; rw [per]
  have u := total_bound (fun i => total (marks E tag) i W) N c h
  rw [ex,constant_total (k:=total (marks E tag) 0 N)
     (fun i _ => interval_period (marks E tag) N (0+i) e)] at u
  exact u

theorem clearance_limit (sp : Sparse E tag a W d) :
    rank E tag a (min W (d+1)) ≤ 1 := by
  by_cases h : 1 < rank E tag a (min W (d+1))
  · obtain ⟨i,iw,ei,ri⟩ := rank_surj (show 0 < rank E tag a (min W (d+1)) by omega)
    obtain ⟨j,jw,ej,rj⟩ := rank_surj h
    by_cases u : i < j
    · have := sp i j u (by omega) ei ej; omega
    · have := rank_mono E tag a (show j ≤ i by omega)
      omega
  · omega

theorem packing_total (s : ∀ i, E i < K) (b : ∀ tag, rank E tag 0 N ≤ A) :
    N ≤ K*A := by
  let r (i : Fin N) := rank E (E i.val) 0 i.val
  have u (i : Fin N) : r i < A := Nat.lt_of_lt_of_le
    (rank_lt (a:=0) (E:=E) (tag:=E i.val) (by simp) i.isLt) (b _)
  apply pigeon (N:=N) (fun i => E i.val*A + r i)
  · intro i
    have h := Nat.mul_le_mul_right A (show E i.val + 1 ≤ K from s _)
    rw [Nat.succ_mul] at h
    have := u i; omega
  · intro i j e
    change E i.val*A + r i = E j.val*A + r j at e
    have := u i; have := u j
    have t : E i.val = E j.val := by
      by_cases z : E i.val < E j.val
      · have g := Nat.mul_le_mul_right A z
        rw [Nat.succ_mul] at g
        omega
      · by_cases y : E j.val < E i.val
        · have g := Nat.mul_le_mul_right A y
          rw [Nat.succ_mul] at g
          omega
        · omega
    unfold r at e
    rw [t] at e
    apply Fin.ext
    by_cases l : i.val < j.val
    · have := rank_lt (E:=E) (a:=0) (tag:=E j.val) (by simpa using t) l; omega
    · by_cases l' : j.val < i.val
      · have := rank_lt (E:=E) (a:=0) (tag:=E j.val) (by simp) l'; omega
      · omega

theorem largest_class (E : Nat → Nat) (N : Nat) :
    ∃ k, ∀ tag, rank E tag 0 N ≤ rank E k 0 N := by
  have h : ∀ B, ∃ k, ∀ tag, rank E tag 0 N ≤ B → rank E tag 0 N ≤ rank E k 0 N := by
    intro B
    induction B with
    | zero => exact ⟨0,fun _ t => Nat.le_trans t (Nat.zero_le _)⟩
    | succ B ih =>
      by_cases e : ∃ tag, rank E tag 0 N = B+1
      · obtain ⟨k,g⟩ := e
        exact ⟨k,fun _ t => Nat.le_trans t (Nat.le_of_eq g.symm)⟩
      · obtain ⟨k,t⟩ := ih
        refine ⟨k,?_⟩
        intro tag u
        have l : rank E tag 0 N ≠ B+1 := fun y => e ⟨tag,y⟩
        exact t tag (by omega)
  obtain ⟨k,t⟩ := h N
  refine ⟨k,fun tag => t tag ?_⟩
  have u := total_bound (marks E tag) N 1 (fun i => by unfold marks; split <;> omega)
  simpa [rank] using u

abbrev Menu := Nat → Nat → Nat → Prop

def Serves (N K : Nat) (menu : Menu) : Prop :=
  ∃ E : Nat → Nat, (∀ i, E i < K) ∧ (∀ i, E (i+N) = E i) ∧
    ∀ W d q, menu W d q → ∀ a tag, Local E tag a W d q

def Densities (N K : Nat) (menu : Menu) : Prop :=
  ∃ A, 0 < A ∧ N ≤ K*A ∧ ∀ W d q, menu W d q → ∀ c, Capacity q c →
    W*A ≤ N*c ∧ min W (d+1)*A ≤ N

/-- Simultaneously optimal over all decoder-only receipt modes.
    For the endpoint interpretation every allowed width is between 1 and N. -/
theorem cyclic_menu_iff (hn : 0 < N) (K : Nat) (menu : Menu) :
    Serves N K menu ↔ Densities N K menu := by
  constructor
  · rintro ⟨Y,b,per,g⟩
    obtain ⟨tag,m⟩ := largest_class Y N
    have tot := packing_total b m
    have pos : 0 < rank Y tag 0 N := by
      by_cases e : rank Y tag 0 N = 0
      · rw [e,Nat.mul_zero] at tot; omega
      · omega
    refine ⟨_,pos,tot,?_⟩
    intro W d q h c cap
    have both (a : Nat) := (local_iff cap).mp (g W d q h a tag)
    exact ⟨coverage per (fun i => (both i).2),by
      simpa using coverage (W:=min W (d+1)) (tag:=tag) (c:=1) per
        (fun i => clearance_limit (both i).1)⟩
  · rintro ⟨A,pos,room,cond⟩
    refine ⟨calendar N A,calendar_size hn pos room,calendar_period N A,?_⟩
    intro W d q h a tag
    obtain ⟨c,cap⟩ := capacity_exists q
    have b := cond W d q h c cap
    exact (local_iff cap).mpr ⟨calendar_clearance pos b.2 tag a,calendar_limit pos b.1 tag a⟩

/- A direct lower bound on comparison capacity. Repetition is only
   an existence witness, not claimed optimal. -/
def baseFor (n : Nat) (h : List Bool) :=
  if cost (fun _ => 1) 0 0 h ≤ 1 then 0 else n

def triples (n : Nat) (p : Plan) (h : List Bool) :=
  if h.length < 3 then n else
    baseFor n (h.drop (h.length-3)) + p (h.take (h.length-3))

theorem triple_prefix (n i : Nat) (p : Plan) (h : List Bool) (s : h.length ≤ 3) :
    cost (triples n p) i 0 h =
    cost (fun _ => 1) (if i<n then 0 else 1) 0 h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    rw [List.length_cons] at s
    rw [cost,cost,ih (by omega)]
    have u : triples n p h = n := by simp [triples,show h.length < 3 by omega]
    rw [u]
    by_cases l : i < n <;> cases b <;> simp [loss,l]

theorem triple_base (n i : Nat) (p : Plan) (h : List Bool) (s : h.length = 3)
    (r : i < 2*n) (b : cost (triples n p) i 0 h ≤ 1) :
    baseFor n h ≤ i ∧ i < baseFor n h + n := by
  rw [triple_prefix _ _ _ _ (by omega)] at b
  have t := repeat_cost h
  unfold baseFor
  split at b <;> split <;> omega

theorem cost_prefix (p : Plan) (i d : Nat) (pre tail : List Bool) :
    cost p i d pre ≤ cost p i d (tail ++ pre) := by
  induction tail with
  | nil => exact Nat.le_refl _
  | cons b h ih =>
    rw [List.cons_append,cost]
    omega

theorem triple_tail (n i : Nat) (p : Plan) (pre tail : List Bool) (s : pre.length = 3)
    (r : baseFor n pre ≤ i) :
    cost p (i-baseFor n pre) 0 tail ≤ cost (triples n p) i 0 (tail ++ pre) := by
  induction tail with
  | nil => simp [cost]
  | cons b h ih =>
    rw [List.cons_append,cost,cost]
    have u : triples n p (h ++ pre) = baseFor n pre + p h := by
      simp [triples,s]; omega
    rw [u]
    apply Nat.add_le_add ih
    have hiff : i - baseFor n pre < p h ↔ i < baseFor n pre + p h := by omega
    cases b <;> simp [loss,hiff]

theorem search_double {n : Nat} (g : Search q n) : Search (q+3) (2*n) := by
  obtain ⟨p,good⟩ := g
  refine ⟨triples n p,?_⟩
  intro h len i j hi hj a b
  let pre := h.drop q
  let tail := h.take q
  have decomp : tail ++ pre = h := List.take_append_drop _ _
  have s : pre.length = 3 := by simp [pre,len]
  have t : tail.length = q := by simp [tail,len]
  rw [← decomp] at a b
  have l := triple_base n i p pre s hi (Nat.le_trans (cost_prefix _ _ _ pre tail) a)
  have r := triple_base n j p pre s hj (Nat.le_trans (cost_prefix _ _ _ pre tail) b)
  have eq := good tail t (i-baseFor n pre) (j-baseFor n pre)
    (by omega) (by omega)
    (Nat.le_trans (triple_tail n i p pre tail s l.1) a)
    (Nat.le_trans (triple_tail n j p pre tail s r.1) b)
  omega

theorem repeat_search (r : Nat) : Search (3*r) (2^r) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro h _ i j hi hj
    change i < 1 at hi
    change j < 1 at hj
    omega
  | succ r ih =>
    rw [Nat.mul_succ,Nat.pow_succ,Nat.mul_comm (2^r) 2]
    exact search_double ih

theorem capacity_growth (cap : Capacity q c) : 2^(q/3) ≤ c := by
  obtain ⟨p,t⟩ := repeat_search (q/3)
  apply (cap _).mp
  refine ⟨p,?_⟩
  intro h len i j hi hj a b
  let k := q-3*(q/3)
  have L : (h.drop k).length = 3*(q/3) := by
    rw [List.length_drop,len]
    unfold k; omega
  have pre (x : Nat) : cost p x 0 (h.drop k) ≤ cost p x 0 h := by
    have u := cost_prefix p x 0 (h.drop k) (h.take k)
    rw [List.take_append_drop] at u; exact u
  exact t _ L i j hi hj (Nat.le_trans (pre i) a) (Nat.le_trans (pre j) b)

/- A uniform clockless lift for any simultaneous menu. -/
def Streams (N M K : Nat) (menu : Menu) : Prop :=
  ∃ E s step emit : Nat → Nat, (∀ i, E i < K) ∧ (∀ i, E (i+N) = E i) ∧
  (∀ i, s i < M) ∧ (∀ i, s (i+1) = step (s i)) ∧
  (∀ i < N, E i = emit (s i)) ∧ ∀ W d q, menu W d q → ∀ a tag, Local E tag a W d q

def phase (N K x : Nat) :=
  if x < N%K then x else N%K + (x-N%K)%K

def clock (N K x : Nat) := phase N K (x%N)

theorem phase_bound (k : 0 < K) (i : Nat) : phase N K i < N%K + K := by
  unfold phase
  have := Nat.mod_lt (i-N%K) k
  split <;> omega

theorem phase_next (k : 0 < K) (i : Nat) :
    phase N K (i+1) =
    if phase N K i + 1 = N%K + K then N%K else phase N K i + 1 := by
  by_cases a : i < N%K
  · rw [phase,phase,ite_eq_left a]
    by_cases u : i+1 < N%K
    · rw [ite_eq_left u,ite_eq_right (by omega)]
    · rw [show i+1 = N%K by omega]
      simp
  · have z : i+1-N%K = i-N%K+1 := by omega
    rw [phase, phase, ite_eq_right (by omega : ¬i+1<N%K), ite_eq_right a,z,
        ← Nat.mod_add_mod (i-N%K) K 1]
    have := Nat.mod_lt (i-N%K) k
    split
    · rw [show (i-N%K)%K+1=K by omega,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : (i-N%K)%K+1<K)]; omega

theorem phase_separated {x y : Nat} (_k : 0 < K) (xy : x < y) (yn : y < N)
    (eq : phase N K x = phase N K y) :
    x+K ≤ y ∧ y+K ≤ x+N := by
  unfold phase at eq
  have hx : N%K ≤ x := by split at eq <;> split at eq <;> omega
  have hy : N%K ≤ y := by omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at eq
  have u := Nat.mod_add_div (x-N%K) K
  have v := Nat.mod_add_div (y-N%K) K
  have t := Nat.mod_add_div N K
  have l : (x-N%K)/K < (y-N%K)/K := by
    apply Classical.byContradiction; intro h
    have := Nat.mul_le_mul_left K (Nat.le_of_not_lt h)
    omega
  have m : (y-N%K)/K < N/K := by
    apply Classical.byContradiction; intro h
    have := Nat.mul_le_mul_left K (Nat.le_of_not_lt h)
    omega
  have b := Nat.mul_le_mul_left K l
  have g := Nat.mul_le_mul_left K m
  rw [Nat.mul_succ] at b g
  omega

theorem clock_stride (n : 0 < N) (k : 0 < K) (w : W ≤ N) (tag a : Nat) :
    Sparse (clock N K) tag a W (K-1) := by
  intro i j ij jw hi hj
  have u := hi.trans hj.symm
  unfold clock at u
  have b := Nat.mod_lt (a+i) n
  rw [show a+j=a+i+(j-i) by omega,← Nat.mod_add_mod (a+i) N (j-i)] at u
  by_cases e : (a+i)%N + (j-i)<N
  · rw [Nat.mod_eq_of_lt e] at u
    have := phase_separated k (by omega) e u
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt e),
        Nat.mod_eq_of_lt (show (a+i)%N + (j-i)-N < N by omega)] at u
    have := phase_separated k (by omega) b u.symm
    omega

theorem stride_count (sp : Sparse E tag a W (K-1)) (k : 0<K) (b : W ≤ K*c) :
    rank E tag a W ≤ c := by
  induction c generalizing W a with
  | zero =>
    have : W = 0 := by simp at b; exact b
    simp [rank,this,total]
  | succ c ih =>
    rw [Nat.mul_succ] at b
    have e := clearance_limit sp
    rw [Nat.sub_add_cancel k] at e
    by_cases u : W ≤ K
    · rw [Nat.min_eq_left u] at e
      omega
    · rw [Nat.min_eq_right (by omega : K ≤ W)] at e
      have snd : Sparse E tag (a+K) (W-K) (K-1) := by
        intro i j ij jw ei ej
        rw [Nat.add_assoc] at ei ej
        have := sp (K+i) (K+j) (by omega) (by omega) ei ej
        omega
      have g := ih snd (by omega)
      have m := split_total (marks E tag) a K (W-K)
      rw [show K+(W-K)=W by omega] at m
      unfold rank at *
      omega

theorem local_bounds (_n : 0 < N) (pos : 0 < A) (room : N ≤ K*A)
    (b : W*A ≤ N*c) (s : min W (d+1)*A ≤ N) :
    W ≤ K*c ∧ min W (d+1) ≤ K := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    have t := Nat.le_trans b (Nat.mul_le_mul_right c room)
    rw [Nat.mul_assoc,Nat.mul_comm A c,← Nat.mul_assoc] at t
    exact t
  · exact Nat.le_of_mul_le_mul_right (Nat.le_trans s room) pos

/-- If arbitrary static encoding with K tags is possible, a clockless
    source with K + N%K states and as many tags is enough. -/
theorem clockless_lift {menu : Menu} {M B : Nat} (n : 0 < N)
    (w : ∀ W d q, menu W d q → W ≤ N) (s : Serves N K menu)
    (m : N%K+K ≤ M) (z : N%K+K ≤ B) : Streams N M B menu := by
  obtain ⟨A,pos,room,g⟩ := (cyclic_menu_iff n K menu).mp s
  have k : 0<K := by
    by_cases t : K=0
    · rw [t,Nat.zero_mul] at room; omega
    · omega
  refine ⟨clock N K,phase N K,
    (fun x => if x+1 = N%K+K then N%K else x+1),id,?_,?_,?_,phase_next k,?_,?_⟩
  · intro i; exact Nat.lt_of_lt_of_le (phase_bound k _) z
  · intro i; simp [clock,Nat.add_mod_right]
  · intro i; exact Nat.lt_of_lt_of_le (phase_bound k _) m
  · intro i h; simp [clock,Nat.mod_eq_of_lt h]
  · intro W d q req a tag
    obtain ⟨c,cap⟩ := capacity_exists q
    have t := g W d q req c cap
    have r := local_bounds n pos room t.1 t.2
    have p := clock_stride n k (w W d q req) tag a
    apply (local_iff cap).mpr
    refine ⟨?_,stride_count p k r.1⟩
    intro i j ij jw ei ej
    have := p i j ij jw ei ej
    omega

theorem one_extra_bit {menu : Menu} (n : 0 < N)
    (w : ∀ W d q, menu W d q → W ≤ N) (b : Nat) (s : Serves N (2^b) menu) :
    Streams N (2^(b+1)) (2^(b+1)) menu := by
  have h := Nat.mod_lt N (Nat.pow_pos (n:=b) (by decide : 0<2))
  rw [Nat.pow_succ]
  exact clockless_lift n w s (by omega) (by omega)

/-- Matching obstruction to lifting with no extra bit: even r
    working bits do not suffice at the optimal two stored bits. -/
theorem unbounded_gap (r : Nat) (hr : 1 ≤ r) :
    ∃ c W, Capacity (3*r) c ∧ W+1 = 4*c ∧
      Autonomous (3*r) W W 4 ∧ ¬Autonomous (3*r) W (2^r) 4 ∧
      Autonomous (3*r) W 8 8 ∧ ¬Autonomous (3*r) W 4 8 := by
  obtain ⟨c,cap⟩ := capacity_exists (3*r)
  have cc := two_possible cap (by omega)
  have wide := (cap _).mp (repeat_search r)
  let W := 4*c-1
  have eq : W+1 = 4*c := by unfold W; omega
  refine ⟨c,W,cap,eq,reset_possible cap cc eq (by omega) (by omega),?_,
    six_possible cap cc eq (by omega) (by omega),?_⟩
  · intro h; have := four_upper_necessity cap eq h (by omega); omega
  · intro h; have := small_work_impossible cap cc eq h; omega

/- Varying the number of fresh reads on the same source. -/
def foldSix (i : Nat) := if i < 2 then i+1 else i-2
def quick (W i : Nat) := foldSix (wrapSix W i)
def three (i : Nat) := if i = 0 then 3 else (i-1)%3
def wrapThree (W i : Nat) := three (i%(2*W))

theorem quick_sparse (size : W ≥ 7) (w : W+1 = 4*c) (a tag : Nat) :
    Sparse (quick W) tag a W 2 := by
  intro i j ij _ hi hj
  apply Classical.byContradiction; intro k
  unfold quick wrapSix at hi hj
  rw [show a+j = a+i+(j-i) by omega,mod_near (by omega : 4 ≤ 2*W) _ _ (by omega)] at hj
  have := Nat.mod_lt (a+i) (show 0<2*W by omega)
  have view (x : Nat) : foldSix (six x) = if x < 2 then x+1 else (x-2)%4 := by
    unfold six foldSix; split <;> (try split) <;> omega
  rw [view] at hi hj
  split at hj <;> split at hi <;> split at hj <;> omega

theorem singleton_count (size : W ≥ 7) (a t : Nat) (small : t < 2) :
    rank (wrapSix W) t a W ≤ 1 := by
  have sp : Sparse (wrapSix W) t a W W := by
    intro i j ij jw hi hj
    have view (x : Nat) (h : wrapSix W x = t) : x%(2*W) = t := by
      unfold wrapSix six at h
      split at h <;> omega
    have e := (view _ hi).trans (view _ hj).symm
    have b := Nat.mod_lt (a+i) (show 0<2*W by omega)
    rw [show a+j=a+i+(j-i) by omega,← Nat.mod_add_mod (a+i) (2*W) (j-i)] at e
    by_cases z : (a+i)%(2*W)+(j-i)<2*W
    · rw [Nat.mod_eq_of_lt z] at e; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt z),
        Nat.mod_eq_of_lt (show (a+i)%(2*W) + (j-i)-2*W < 2*W by omega)] at e
      omega
  have := clearance_limit sp
  simpa using this

theorem folded_count (W a tag n : Nat) :
    rank (quick W) tag a n ≤
    rank (wrapSix W) (tag+2) a n + rank (wrapSix W) ((tag+1)%2) a n := by
  unfold rank
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, marks, quick, foldSix]
    split <;> split <;> split <;> split <;> omega

theorem quick_possible {M B : Nat} (cap : Capacity q B) (cc : 2 ≤ c) (w : W+1 = 4*c)
    (b : 6 ≤ M) (g : c < B) : Autonomous q W M 4 := by
  refine ⟨quick W,six,(fun v => if v = 5 then 2 else v+1),foldSix,
    ⟨?_,?_⟩,?_,?_,six_step,?_⟩
  · intro i; simp [quick,wrapSix,Nat.add_mod_right]
  · intro a tag
    apply (local_iff cap).mpr
    refine ⟨quick_sparse (by omega) w a tag,?_⟩
    have l := folded_count W a tag W
    have u := sparse_count (six_sparse cc w a (tag+2)) (by omega : W≤4*c)
    have t := singleton_count (W:=W) (by omega) a ((tag+1)%2) (by omega)
    omega
  · intro i; unfold quick wrapSix foldSix
    have := six_bound (i%(2*W)); split <;> omega
  · intro i; exact Nat.lt_of_lt_of_le (six_bound _) b
  · intro i u; simp [quick,wrapSix,Nat.mod_eq_of_lt u]

theorem three_sparse (size : W ≥ 7) (z : 2*W%3 ≠ 2) (a tag : Nat) :
    Sparse (wrapThree W) tag a W 2 := by
  intro i j ij _ hi hj
  apply Classical.byContradiction; intro k
  unfold wrapThree three at hi hj
  rw [show a+j = a+i+(j-i) by omega,mod_near (by omega : 4 ≤ 2*W) _ _ (by omega)] at hj
  have := Nat.mod_lt (a+i) (show 0<2*W by omega)
  have r : (a+i)%(2*W)+(j-i)-2*W = 0 ∨ (a+i)%(2*W)+(j-i)-2*W = 1 ∧
      (a+i)%(2*W) = 2*W - 1 := by omega
  split at hj <;> split at hi <;> split at hj <;> rcases r with r|r <;> omega

theorem three_possible {M : Nat} (cap : Capacity q c) (size : W≥7)
    (z : 2*W%3 ≠ 2) (m : 4 ≤ M) (b : W≤3*c) : Autonomous q W M 4 := by
  refine ⟨wrapThree W,three,(fun i => if i=3 then 0 else (i+1)%3),id,
    ⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i; simp [wrapThree,Nat.add_mod_right]
  · intro a tag
    have r := three_sparse size z a tag
    exact (local_iff cap).mpr ⟨r,stride_count (K:=3) r (by omega) b⟩
  · intro i; unfold wrapThree three; split <;> omega
  · intro i; unfold three; split <;> omega
  · intro i; simp only [three]; split <;> split <;> (try split) <;> omega
  · intro i u; simp [wrapThree,Nat.mod_eq_of_lt u]

theorem fine_gap {M K B : Nat} (cap : Capacity q B) (size : W≥7) (w : W+1 = 4*c)
    (ok : Autonomous q W M K) (small : M ≤ 4) :
    3 ≤ M ∧ 2*W%3 ≠ 2 ∧ W ≤ 3*B := by
  obtain ⟨Y,s,step,emit,leg,_,bound,tick,out⟩ := ok
  have collision : ∃ m n, m<n ∧ n≤M ∧ s m=s n := by
    apply Classical.byContradiction; intro bad
    have lb : M+1 ≤ M := by
      apply pigeon (fun i : Fin (M+1) => s i.val) (fun _ => bound _)
      intro i j h
      apply Fin.ext
      by_cases y : i.val < j.val
      · exact False.elim (bad ⟨i.val,j.val,y,by omega,h⟩)
      · by_cases z : j.val < i.val
        · exact False.elim (bad ⟨j.val,i.val,z,by omega,h.symm⟩)
        · omega
    omega
  obtain ⟨m,n,mn,nb,eq⟩ := collision
  have sparse (u v : Nat) (e : Y u = Y v) (uv : u<v) (near : v≤u+2) : False := by
    have sp := ((local_iff cap).mp (leg.2 u (Y v))).1
    have t := sp 0 (v-u) (by omega) (by omega) (by simp [e])
      (by rw [Nat.add_sub_of_le (by omega : u ≤ v)])
    omega
  have sep : 3 ≤ n-m := by
    apply Classical.byContradiction; intro h
    exact sparse m n (by rw [out m (by omega),out n (by omega),eq]) mn (by omega)
  have rep : ∀ x ≥ m, s (x+(n-m)) = s x := by
    intro x xm
    have h := cycle_repeat tick eq (x-m)
    rw [show m+(x-m)=x by omega,show n+(x-m)=x+(n-m) by omega] at h
    exact h.symm
  have many (x k : Nat) (xm : m≤x) : s (x+(n-m)*k) = s x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,rep _ (by omega),ih]
  have period : n-m=3 := by
    by_cases p : n-m = 4
    · have h := many 0 (2*c-1) (by omega)
      rw [p,show 0+4*(2*c-1)=2*W-2 by omega] at h
      have e : Y (2*W-2) = Y (0+2*W) := by
        rw [leg.1,out _ (by omega),out 0 (by omega),h]
      exact False.elim (sparse (2*W-2) (0+2*W) e (by omega) (by omega))
    · omega
  have run (t : Nat) (ok : 1+3*t < 2*W) : Y (1+3*t) = Y 1 := by
    have h := many 1 t (by omega)
    rw [period] at h
    rw [out _ ok,out 1 (by omega),h]
  refine ⟨by omega,?_,?_⟩
  · intro h
    have e := run (2*W/3) (by omega)
    rw [show 1+3*(2*W/3)=2*W-1 by omega,← leg.1 1] at e
    exact sparse (2*W-1) (1+2*W) e (by omega) (by omega)
  · have limit := ((local_iff cap).mp (leg.2 1 (Y 1))).2
    have hit : ∀ t, 3*t<W → t ≤ rank Y (Y 1) 1 (3*t) := by
      intro t
      induction t with
      | zero => intro _; omega
      | succ t ih =>
        intro tw
        have u := rank_lt (run t (by omega)) (show 3*t<3*(t+1) by omega)
        have := ih (by omega); omega
    apply Classical.byContradiction; intro h
    have g := hit B (by omega)
    have := rank_lt (run B (by omega)) (show 3*B<W by omega)
    omega

/-- For exactly two stored bits and the same family of worlds, this is
    the full decision criterion for every fresh-read and working-bit budget. -/
theorem two_stored {B : Nat} (cap : Capacity q B) (cc : 2 ≤ c) (w : W+1 = 4*c)
    (m : Nat) :
    Autonomous q W (2^m) 4 ↔
      ((c ≤ B ∧ W ≤ 2^m) ∨ (c < B ∧ 8 ≤ 2^m) ∨
       (4 ≤ 2^m ∧ 2*W%3 ≠ 2 ∧ W ≤ 3*B)) := by
  constructor
  · intro h
    have le : c ≤ B := by
      obtain ⟨Y,_,_,_,leg,bound,_⟩ := h
      have tot := mass_four bound W
      have t (k : Nat) := ((local_iff cap).mp (leg.2 0 k)).2
      have := t 0; have := t 1; have := t 2; have := t 3
      omega
    by_cases z : c = B
    · subst B; exact Or.inl ⟨le,four_upper_necessity cap w h (by omega)⟩
    · rcases power_two_cases m with low | high
      · obtain ⟨b1,b2,b3⟩ := fine_gap cap (by omega) w h low
        have t : 4 ≤ 2^m := by
          by_cases u : 2 ≤ m
          · exact Nat.pow_le_pow_right (n:=2) (by decide) u
          · have := Nat.pow_le_pow_right (n:=2) (by decide) (show m ≤ 1 by omega)
            omega
        exact Or.inr (Or.inr ⟨t,b2,b3⟩)
      · exact Or.inr (Or.inl ⟨by omega,high⟩)
  · rintro (⟨le,wide⟩ | ⟨strict,medium⟩ | ⟨tiny,z,b⟩)
    · by_cases eq : c = B
      · subst B; exact reset_possible cap cc w wide (by omega)
      · exact quick_possible cap cc w (by omega) (by omega)
    · exact quick_possible cap cc w (by omega) strict
    · exact three_possible cap (by omega) z tiny b

/-- Three extra readings always suffice to compress the autonomous encoder
    down to at most six working states without changing the four-tag save. -/
theorem three_extra (cap : Capacity q c) (cc : 2 ≤ c) (w : W+1 = 4*c) :
    Autonomous (q+3) W 6 4 := by
  obtain ⟨B,z⟩ := capacity_exists (q+3)
  have inc := (z _).mp (search_double ((cap c).mpr (Nat.le_refl _)))
  exact quick_possible z cc w (by omega) (by omega)

end Frontier
