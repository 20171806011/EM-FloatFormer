import Sharp
import Clock

namespace SharedTape

variable {n m d t : ℕ}

def feasible (n m t : ℕ) : Prop :=
  ∃ (D : Type) (h : Fintype D) (μ : @Law D h) (v : D → Row) (s : Bool) (o : Bool → Bool),
    99/100 ≤ @prob D h μ v s o t n m

/-- Exact comparison at every integral pair of gap parameters, without
    computing fractional roots or using a numerical tolerance. -/
theorem criterion (hn : 0<n) (hd : 0<d) (mt : n+d<t) :
    feasible n (n+d) t ↔ 99^d * (n+d)^(n+d) ≤ n^n * d^d * 100^d := by
  constructor
  · rintro ⟨D,h,μ,v,s,o,ok⟩
    let _ := h
    have e := ok.trans (upper μ v s o (by omega) mt)
    obtain ⟨hr,hr'⟩ := bounds μ v
    have peak := max_score hn hd hr hr'
    have b := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) e d).trans peak
    exact le_of_not_gt (fun lt => b.not_gt ((integer_low hn hd).mpr lt))
  · intro high
    obtain ⟨r,hr,hr',eq⟩ := score_witness hn hd
    have b : (99/100:ℝ)^d ≤ score n d :=
      le_of_not_gt (fun lt => high.not_gt ((integer_low hn hd).mp lt))
    have p : 0 ≤ r^n-r^(n+d) := sub_nonneg.mpr (pow_le_pow_of_le_one hr hr' (by omega))
    refine ⟨Bool,inferInstance,coin r hr hr',action,true,id,?_⟩
    rw [bernoulli hr hr' (by omega) mt]
    exact (pow_le_pow_iff_left₀ (by norm_num) p hd.ne').mp (b.trans_eq eq.symm)

theorem no_singleton {S : Type} [Subsingleton S] (s : S) (o : S → Bool)
    (ds : List (Table S)) (h : 0<ds.length) : ¬wins n m s o ds := by
  intro win
  let p := ds.length-1
  have yes := win (zeros ds.length) true (by simp [zeros]) (.inl ⟨base_zero _,rfl⟩)
  have no := win (zeros p ++ [true]) false (by simp [zeros,p]; omega)
    (.inr ⟨zeros p,0,base_zero p,by simp [zeros],.inl ⟨Nat.zero_le _,rfl⟩⟩)
  have e := congrArg o (Subsingleton.elim (run s ds (zeros ds.length))
    (run s ds (zeros p ++ [true])))
  rw [yes,no] at e
  contradiction

theorem positive {D : Type} [Fintype D] (μ : Law D) (G : List D → Prop)
    (h : 0 < mass μ t G) : ∃ ds, ds.length=t ∧ G ds := by
  induction t generalizing G with
  | zero =>
    refine ⟨[],rfl,?_⟩
    by_contra bad
    simp [mass,bit,bad] at h
  | succ t ih =>
    rw [mass] at h
    have pos : ∃ i, 0 < mass μ t (fun ds => G (i::ds)) := by
      by_contra! no
      exact h.not_ge (Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (μ.ok i) (no i))
    obtain ⟨i,g⟩ := pos
    obtain ⟨ds,len,win⟩ := ih _ g
    exact ⟨i::ds,by simp [len],win⟩

theorem clocked (nm : n<m) (mt : m<t) :
    ∃ ds : List Row, ds.length=t ∧ wins n m true id ds := by
  let μ := coin (1/2) (by norm_num) (by norm_num)
  have p : 0 < prob μ action true id t n m := by
    unfold μ
    rw [bernoulli _ _ nm.le mt]
    have half := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show n+1 ≤ m from nm)
    rw [pow_succ] at half
    linarith [show (0:ℝ)<(1/2:ℝ)^n by positivity]
  obtain ⟨ds,len,h⟩ := positive μ (fun ds => wins n m true id (ds.map action)) p
  exact ⟨_,by rw [List.length_map,len],h⟩

theorem unique_answer (nm : n<m) {x : List Bool} (mt : m<x.length)
    {b c : Bool} (ok : test n m x b) (ok' : test n m x c) : b=c := by
  obtain ⟨ds,len,h⟩ := clocked nm mt
  exact (h x b len.symm ok).symm.trans (h x c len.symm ok')

theorem separation (hn : 0<n) (high : 761*n≤m) (size : m+(n+1)^2+n+1≤t) :
    feasible n m t ∧
    wins n m (SharedTape.high n) (fun z => decide (z=SharedTape.high n))
      (List.replicate t (count n)) ∧
    ∀ (S : Type) [Fintype S] (s : S) (o : S → Bool) (u : Table S),
      wins n m s o (List.replicate t u) → n+2≤Fintype.card S := by
  have nm : n<m := by omega
  obtain ⟨r,hr,hr',good⟩ := yes99 hn (by omega : m<t) high
  exact ⟨⟨Bool,inferInstance,coin r hr hr',action,true,id,good.le⟩,
    autonomous_upper nm t,fun _ _ s o u => autonomous_lower nm size s o u⟩

#print axioms criterion
#print axioms no_singleton
#print axioms positive
#print axioms clocked
#print axioms unique_answer
#print axioms separation

end SharedTape
