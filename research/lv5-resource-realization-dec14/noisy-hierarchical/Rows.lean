import Palette

namespace Noisy
set_option maxHeartbeats 3800000

def LogConcave (N : Nat) (w : Nat → Rat) :=
  (∀ i<N, 0 < w i) ∧
  (∀ i, i+2<N → w i * w (i+2) ≤ w (i+1)*w (i+1))

theorem affine_logconcave (N : Nat) (a b : Rat) (p : ∀ i<N, 0 < a + (i:Rat)*b) :
    LogConcave N (fun i => a + (i:Rat)*b) := by
  refine ⟨p,?_⟩
  intro i _
  have h : 0 ≤ b*b := by
    by_cases c : 0 ≤ b
    · exact Rat.mul_nonneg c c
    · have p := Rat.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -b by grind)
      grind
  simp only [Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem logconcave_mul (N : Nat) (f g : Nat → Rat)
    (hf : LogConcave N f) (hg : LogConcave N g) :
    LogConcave N (fun i => f i * g i) := by
  refine ⟨fun i hi => Rat.mul_pos (hf.1 i hi) (hg.1 i hi),?_⟩
  intro i hi
  have a := Rat.mul_nonneg (show 0 ≤ f (i+1)*f (i+1)-f i*f (i+2) by
    have h := hf.2 i hi; grind)
    (Rat.mul_nonneg (Rat.le_of_lt (hg.1 i (by omega))) (Rat.le_of_lt (hg.1 (i+2) hi)))
  have b := Rat.mul_nonneg (show 0 ≤ g (i+1)*g (i+1)-g i*g (i+2) by
    have h := hg.2 i hi; grind)
    (Rat.mul_nonneg (Rat.le_of_lt (hf.1 (i+1) (by omega))) (Rat.le_of_lt (hf.1 (i+1) (by omega))))
  grind

theorem fall_step (n : Nat) (w : Nat → Rat) (h : LogConcave n w) (i : Nat)
    (hi : i+2<n) (q : w (i+1) ≤ w i) : w (i+2) ≤ w (i+1) := by
  apply Classical.byContradiction
  intro bad
  have x := Rat.mul_pos (h.1 i (by omega)) (show 0 < w (i+2)-w (i+1) by grind)
  have y := Rat.mul_nonneg (show 0 ≤ w i-w (i+1) by grind)
    (Rat.le_of_lt (h.1 (i+1) (by omega)))
  have z := h.2 i hi
  grind

theorem fall_after (n : Nat) (w : Nat → Rat) (h : LogConcave n w)
    (i j : Nat) (hi : i ≤ j) (hj : j+1<n) (p : w (i+1) ≤ w i) :
    w (j+1) ≤ w j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact p
  | succ j ih =>
    by_cases e : i=j+1
    · simpa [e] using p
    · exact fall_step n w h j (by omega) (ih (by omega) (by omega))

theorem fall_suffix (n : Nat) (w : Nat → Rat) (h : LogConcave n w)
    (i b c : Nat) (hi : i≤b) (hb : b≤c) (hc : c<n) (p : w (i+1) ≤ w i) :
    w c ≤ w b := by
  induction c with
  | zero =>
    have e : b=0 := by omega
    subst b
    exact Rat.le_refl
  | succ c ih =>
    by_cases e : b=c+1
    · subst b; exact Rat.le_refl
    · apply Rat.le_trans (fall_after n w h i c (by omega) (by omega) p)
      exact ih (by omega) (by omega)

theorem strict_rise (w : Nat → Rat) (a b : Nat) (h : a<b)
    (up : ∀ i, a≤i → i<b → w i < w (i+1)) : w a < w b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a=b
    · subst a; exact up b (by omega) (by omega)
    · have p := ih (by omega) (fun i ha hb => up i ha (by omega))
      have q := up b (by omega) (by omega)
      grind

theorem logconcave_interval (n : Nat) (w : Nat → Rat) (h : LogConcave n w)
    (a b c : Nat) (hab : a≤b) (hbc : b≤c) (hc : c<n) (t : Rat)
    (p : t<w a) (q : t<w c) : t<w b := by
  apply Classical.byContradiction
  intro bad
  have ab : a<b := by
    apply Classical.byContradiction; intro e
    have v : a=b := by omega
    subst b; contradiction
  have f : ∃ i, a≤i ∧ i<b ∧ w (i+1) ≤ w i := by
    apply Classical.byContradiction
    intro nn
    have r := strict_rise w a b ab (fun i hi hb => by
      apply Classical.byContradiction
      intro k
      exact nn ⟨i,hi,hb,by grind⟩)
    grind
  obtain ⟨i,_,ib,fall⟩ := f
  have c := fall_suffix n w h i b c (by omega) hbc hc fall
  grind

theorem segment_sorted (s n : Nat) : (segment s n).Pairwise (·≤·) := by
  apply List.pairwise_map.mpr
  exact List.pairwise_le_range.imp (by intro a b h; omega)

theorem segment_nodup (s n : Nat) : (segment s n).Nodup := by
  exact map_injective_nodup _ _ List.nodup_range (by intro x _ y _ e; omega)

theorem contiguous_layer (N : Nat) (w : Nat → Nat) (t : Nat)
    (convex : ∀ a b c, a≤b → b≤c → c<N → t<w a → t<w c → t<w b) :
    ∃ s n, layer (List.range N) w t = segment s n := by
  let L := layer (List.range N) w t
  cases eq : L with
  | nil => exact ⟨0,0,by simpa [segment] using eq⟩
  | cons u us =>
    have non : L ≠ [] := by simp [eq]
    obtain ⟨mi,hm⟩ : ∃ m, L.min? = some m := by
      cases hh : L.min? with
      | none => exact False.elim (non (List.min?_eq_none_iff.mp hh))
      | some m => exact ⟨m,rfl⟩
    obtain ⟨ma,hM⟩ : ∃ m, L.max? = some m := by
      cases hh : L.max? with
      | none => exact False.elim (non (List.max?_eq_none_iff.mp hh))
      | some m => exact ⟨m,rfl⟩
    obtain ⟨hmi,hlo⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨hma,hhi⟩ := List.max?_eq_some_iff.mp hM
    have xmi := hlo ma hma
    change mi ∈ (List.range N).filter (fun i => t < w i) at hmi
    change ma ∈ (List.range N).filter (fun i => t < w i) at hma
    rw [List.mem_filter,List.mem_range,decide_eq_true_eq] at hmi hma
    refine ⟨mi,ma+1-mi,?_⟩
    have m : ∀ x, x ∈ L ↔ x ∈ segment mi (ma+1-mi) := by
      intro x
      rw [in_segment]
      constructor
      · intro hx
        have a := hlo x hx
        have b := hhi x hx
        omega
      · rintro ⟨a,b⟩
        have c : x ≤ ma := by omega
        have f := convex mi x ma a c hma.1 hmi.2 hma.2
        change x ∈ (List.range N).filter (fun i => t<w i)
        rw [List.mem_filter,List.mem_range,decide_eq_true_eq]
        exact ⟨by omega,f⟩
    have u : L.Nodup := List.nodup_range.sublist List.filter_sublist
    have perm := (List.perm_ext_iff_of_nodup u (segment_nodup mi _)).mpr m
    exact List.Perm.eq_of_pairwise (by intros; omega)
      (List.pairwise_le_range.filter _) (segment_sorted mi _) perm

theorem scaled_logconcave_exact (n k N : Nat) (w : Nat → Nat) (f : Nat → Rat)
    (hk : 0<k) (scale : Rat) (sp : 0<scale) (hf : LogConcave n f)
    (eq : ∀ i<n, f i = (w i:Rat)*scale)
    (cap : ∀ x < n, w x ≤ N) :
    rowScore (List.range n) w (paint k) k = envelope (List.range n) w k N := by
  refine cyclic_exact _ w k N hk (fun x hx => cap x (List.mem_range.mp hx)) ?_
  intro t _
  apply contiguous_layer n w t
  intro a b c hab hbc hc pa pc
  have ea := eq a (by omega)
  have eb := eq b (by omega)
  have ec := eq c hc
  have ta : (t:Rat) < (w a:Rat) := by exact_mod_cast pa
  have tc : (t:Rat) < (w c:Rat) := by exact_mod_cast pc
  have p : (t:Rat)*scale < f a := by
    have h := Rat.mul_pos (show 0 < (w a:Rat)-(t:Rat) by grind) sp
    grind
  have q : (t:Rat)*scale < f c := by
    have h := Rat.mul_pos (show 0 < (w c:Rat)-(t:Rat) by grind) sp
    grind
  have z := logconcave_interval n f hf a b c hab hbc hc ((t:Rat)*scale) p q
  apply Classical.byContradiction
  intro nb
  have h : (w b:Rat) ≤ (t:Rat) := by exact_mod_cast (show w b ≤ t by omega)
  have e := Rat.mul_nonneg (show 0 ≤ (t:Rat)-(w b:Rat) by grind) (Rat.le_of_lt sp)
  grind

end Noisy
