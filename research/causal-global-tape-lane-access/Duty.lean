import Examples
namespace Weave
open TapeGap Letter Name Dimension
noncomputable section
variable {U : Type} {m j n d L : ℕ} {F : Word → Bool}

/-- A marked early word, and a later accepting word with the same flag. -/
structure Witness (e : Core U m F) (j : ℕ) : Prop where
  early : ∃ x : Word, x.length=m ∧ walk e.D e.s x=e.A
  late : ∃ x : Word, x.length=j ∧ walk e.D e.s x=e.A ∧ F x=true
  on : e.out e.A=true

theorem later (e : Core U m F) (x y : Word) (l : m≤x.length) (q : F x=true)
    (a : walk e.D e.s x=e.A) : F (x++y)=true := by
  obtain ⟨u,v,lu,rfl⟩ := factor l
  rw [e.spec _ _ lu,a] at q
  rw [List.append_assoc,e.spec _ _ lu,←List.append_assoc,walk_join,a,hold e.stable]
  exact q

theorem no_late (e : Core U m F) (z : Witness e j) (p : 0<d) (u : m≤j)
    (a b : List Bool) (la : a.length=j*d) (lb : b.length=n*d)
    (q : event e d (j+n) (a++b)) : true∉b := by
  intro bad
  obtain ⟨x,lx,mark,yes⟩ := z.late
  obtain ⟨xs,s,g⟩ := all_cols (d:=d) (fun _ => x) (fun _ => lx)
  let ys : Rows d := List.replicate n (fun _ => C)
  have t : ys.length=n := List.length_replicate ..
  have wake : awake e.A (pop (d:=d) e (serial xs)) :=
    ⟨⟨0,p⟩,by rw [profile,g,mark]⟩
  have hit : goal F (xs++ys)=true := by
    rw [goal_yes];intro i
    rw [col_cat,g]; exact later e _ _ (by omega) yes mark
  have all := q (xs++ys) (by simp [s,t])
  have ea : (serial xs).length=a.length := by rw [serial_len,s,la]
  have eb : (serial ys).length=b.length := by rw [serial_len,t,lb]
  change test e.out (run e (some (seed (d:=d) e)) (a++b) (serial (xs++ys)))=_ at all
  rw [hit,serial_cat,concatenate _ _ _ _ _ _ ea] at all
  rcases possible e (seed (d:=d) e) ea with f|f
  · rw [f,sink] at all;cases all
  · have w : awake e.A (walk (rotateOne e.D) (seed (d:=d) e) (serial xs)) := wake
    rw [f,killed e eb bad w] at all;cases all

theorem no_quiet (e : Core U m F) (z : Witness e j) (p : 0<d) (u : m≤j)
    (a : List Bool) (la : a.length=(j+n)*d)
    (q : event e d (j+n) a) : true∈a := by
  by_contra miss
  obtain ⟨x,lx,mark⟩ := z.early
  let y := List.replicate (j+n-m) C
  have l : (x++y).length=j+n := by simp [y,lx];omega
  obtain ⟨v,t,g⟩ := all_cols (d:=d) (fun _ => x++y) (fun _ => l)
  have ok := q v t
  change test e.out (run e (some (seed (d:=d) e)) a (serial v))=goal F v at ok
  rw [clean e (by rw [serial_len,t,la]) (Or.inl miss)] at ok
  have hit : test e.out (some (pop (d:=d) e (serial v)))=true := by
    rw [test_yes]
    intro i
    rw [profile,g,walk_join,mark,hold e.stable,z.on]
  have wrong := goal_yes _ _ |>.mp (ok.symm.trans hit)
  have o := wrong ⟨0,p⟩
  rw [g,e.spec _ _ lx] at o
  exact o.1 mark

theorem duty (e : Core U m F) (z : Witness e j) (p : 0<d) (u : m≤j)
    (n : ℕ) (μ : Law Bool) :
    mass μ ((j+n)*d) (event e d (j+n)) ≤ (1-μ.p false^(j*d))*μ.p false^(n*d) := by
  unfold mass
  rw [Nat.add_mul,combine,←any_seen,←none_seen,←prod]
  apply Dimension.mono
  intro a la
  apply Dimension.mono
  intro b lb
  by_cases q : event e d (j+n) (a++b)
  · have no := no_late e z p u a b la lb q
    have saw := no_quiet e z p u (a++b) (by rw [List.length_append,la,lb,Nat.add_mul]) q
    rw [List.mem_append] at saw
    rw [yes q,yes (And.intro (saw.resolve_right no) no)]
  · rw [Dimension.no q];unfold bit;split <;> norm_num

theorem on_ring (h : Layout m L) (f : Colors m L) : Witness (ring h f) (m+L) := by
  have p := h.count
  have v := h.room
  let a := zero h
  refine ⟨⟨route a++[S],by simp [length_route];omega,?_⟩,
    ⟨route a++C::revisit L,by simp [length_route,revisit_length h];omega,?_,?_⟩,rfl⟩
  · apply (is_flag h _).mpr
    rw [walk_join,access,walk,at_S,walk]
  · apply (is_flag h _).mpr
    rw [walk_join,access,walk,at_C,revisit_A]
  · rw [target,go,revisit_A];rfl

theorem miss_power {p : ℝ} (lo : 0≤p) (hi : p≤1) (k : ℕ) :
    1-(1-p)^k≤k*p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have up : (1-p)^k≤1 := pow_le_one₀ (by linarith : 0≤1-p) (by linarith : 1-p≤1)
    linarith [mul_le_mul_of_nonneg_right up lo]

theorem tuning (h : Layout m L) (f : Colors m L) (p : ℝ) (lo : 0≤p) (hi : p≤1)
    (pos : 0<d)
    (won : 99/100 < mass (law p lo hi) ((m+L+n)*d) (event (ring h f) d (m+L+n))) :
    (99/100:ℝ) < ((m:ℝ)+L)*(d:ℝ)*p ∧ (99:ℝ)*n*d*p<1 := by
  have e := lt_of_lt_of_le won (duty _ (on_ring h f) pos (by omega) n (law p lo hi))
  change (99/100:ℝ)<(1-(1-p)^((m+L)*d))*(1-p)^(n*d) at e
  have a : (1-p)^(n*d)≤1 := pow_le_one₀ (by linarith : 0≤1-p) (by linarith : 1-p≤1)
  have b : (1-p)^((m+L)*d)≤1 := pow_le_one₀ (by linarith : 0≤1-p) (by linarith : 1-p≤1)
  have c := pow_nonneg (by linarith : 0≤1-p) (n*d)
  have v := pow_nonneg (by linarith : 0≤1-p) ((m+L)*d)
  constructor
  · have t := miss_power lo hi ((m+L)*d)
    push_cast at t
    linarith [mul_le_mul_of_nonneg_left a (by linarith : 0≤1-(1-p)^((m+L)*d))]
  · have q : (99/100:ℝ)<(1-p)^(n*d) := by linarith [mul_nonneg v c]
    have r := small_power hi (n*d)
    have k := mul_lt_mul_of_pos_right q (by positivity : 0<1+((n*d:ℕ):ℝ)*p)
    have s := lt_of_lt_of_le k r
    push_cast at s
    linarith

#print axioms later
#print axioms no_late
#print axioms no_quiet
#print axioms duty
#print axioms on_ring
#print axioms miss_power
#print axioms tuning
end
end Weave
