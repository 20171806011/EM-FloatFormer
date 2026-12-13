import IID
namespace Dimension
noncomputable section
open Finset

variable {D : Type} [Fintype D] {μ : Law D} {G : List D → Prop}
  {T n N : ℕ} {e c : ℝ} {u v : List D}

def loss (μ : Law D) (G : List D → Prop) (T : ℕ) (u : List D) :=
  mass μ (T-u.length) (fun v => ¬G (u++v))

theorem mean_pick {f : List D → ℝ} (le : E μ n f ≤ e) :
    ∃ u, u.length=n ∧ f u≤e := by
  have h : (univ : Finset D).Nonempty := by
    by_contra! none
    have s := μ.total
    rw [none,sum_empty] at s
    norm_num at s
  induction n generalizing f with
  | zero => exact ⟨[],rfl,le⟩
  | succ n ih =>
    let g (x : D) := E μ n (fun w => f (x::w))
    obtain ⟨x,_,small⟩ := exists_min_image univ g h
    have k : g x ≤ E μ (n+1) f := by
      have b := sum_le_sum (s:=univ) fun y hy =>
        mul_le_mul_of_nonneg_left (small y hy) (μ.ok y)
      rwa [←sum_mul,μ.total,one_mul] at b
    obtain ⟨u,l,a⟩ := ih (f:=fun w => f (x::w)) (k.trans le)
    exact ⟨x::u,by simp [l],a⟩

theorem error_mass (μ : Law D) (n : ℕ) (G : List D → Prop) :
    mass μ n (fun u => ¬G u) = 1-mass μ n G := by
  unfold mass
  rw [←constant μ n 1,←minus]
  apply same
  intro a _
  by_cases p : G a <;> simp [bit,p]

theorem conditional (μ : Law D) (T n : ℕ) (G : List D → Prop) (le : n≤T) :
    E μ n (loss μ G T) = mass μ T (fun u => ¬G u) := by
  have split := combine μ n (T-n) (fun u => bit (¬G u))
  rw [Nat.add_sub_of_le le] at split
  unfold mass
  rw [split]
  apply same
  intro u l
  unfold loss
  rw [l]
  rfl

theorem one_more (l : u.length<T) :
    E μ 1 (fun v => loss μ G T (u++v)) = loss μ G T u := by
  unfold loss mass
  have split := combine μ 1 (T-(u.length+1)) (fun v => bit (¬G (u++v)))
  rw [show 1+(T-(u.length+1))=T-u.length by omega] at split
  rw [split]
  apply same
  intro v lv
  simp only [List.length_append,lv,List.append_assoc]

def survives (P : List D → Prop) (u : List D) :=
  ∀ i, i≤u.length → P (u.take i)

variable {P : List D → Prop}

omit [Fintype D] in
theorem safe_last (h : survives P u) : P u := by simpa using h u.length le_rfl

omit [Fintype D] in
theorem survives_next (l : v.length=1) :
    survives P (u++v) ↔ survives P u ∧ P (u++v) := by
  constructor
  · intro h
    refine ⟨fun i le => ?_,safe_last h⟩
    have a := h i (by simp; omega)
    rwa [List.take_append_of_le_length le] at a
  · rintro ⟨a,b⟩ i le
    rcases le_or_gt i u.length with h|h
    · rw [List.take_append_of_le_length h]
      exact a _ h
    · rwa [List.take_of_length_le (by simp [l]; omega : (u++v).length ≤ i)]

def stopped (μ : Law D) (G P : List D → Prop) (T : ℕ) (c : ℝ) (u : List D) : ℝ :=
  by classical exact if survives P u then loss μ G T u else c

def exposed (μ : Law D) (G P : List D → Prop) (T N : ℕ) (c : ℝ) :=
  ∀ u, u.length≤N → ¬P u → c ≤ loss μ G T u

theorem supermartingale (l : n<N) (len : N≤T) (charge : exposed μ G P T N c) :
    E μ (n+1) (stopped μ G P T c) ≤ E μ n (stopped μ G P T c) := by
  rw [combine μ n 1]
  apply mono
  intro u lu
  by_cases ok : survives P u
  · rw [show stopped μ G P T c u = loss μ G T u by simp [stopped,ok]]
    rw [←one_more (by omega : u.length<T)]
    apply mono
    intro v lv
    by_cases next : P (u++v)
    · simp [stopped,survives_next lv,ok,next]
    · have pay := charge (u++v) (by simp [lu,lv]; omega) next
      simpa [stopped,survives_next lv,ok,next] using pay
  · rw [show stopped μ G P T c u = c by simp [stopped,ok]]
    rw [←constant μ 1 c]
    exact mono fun v lv => by simp [stopped,survives_next lv,ok,constant]

/-- A first departure costs c of conditional failure. This charges all dates once. -/
theorem stop (len : N≤T) (charge : exposed μ G P T N c) (start : P [])
    (risk : mass μ T (fun u => ¬G u) ≤ e) :
    c*(1-mass μ N (survives P)) ≤ e := by
  have bound (n : ℕ) (l : n≤N) : E μ n (stopped μ G P T c) ≤ e := by
    induction n with
    | zero =>
      have z : survives P [] := by simp [survives,start]
      simpa [E,stopped,z,loss] using risk
    | succ n ih => exact (supermartingale l len charge).trans (ih (by omega))
  refine le_trans ?_ (bound N le_rfl)
  rw [←error_mass]
  unfold mass
  rw [←scale]
  apply mono
  intro u _
  by_cases ok : survives P u
  · simpa [bit,ok,stopped,loss] using
      (bounds μ (T-u.length) (fun v => ¬G (u++v))).1
  · simp [bit,ok,stopped]

#print axioms mean_pick
#print axioms error_mass
#print axioms conditional
#print axioms one_more
#print axioms safe_last
#print axioms survives_next
#print axioms supermartingale
#print axioms stop
end
end Dimension
