import Installation
namespace Reveal
open Finset
variable {k T : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def sector (k : ℕ) (i : Fin 4) : Finset (Main k) :=
  univ.image (fun j => (i,j))

theorem sector_size (i : Fin 4) : (sector k i).card=k := by
  have h : Function.Injective (fun j : Fin k => (i,j)) :=
    fun _ _ eq => congrArg Prod.snd eq
  rw [sector,card_image_of_injective _ h,card_univ,Fintype.card_fin]

def alternative (k : ℕ) (s : Bool) (i : Fin 4) : Case k :=
  ⟨s,if i=0 then !s else s,sector k i,(sector_size _).le⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem row_mix (j : Rows k) (s : Bool) (x : K) :
    loss x (direction (alternative k s 0) j)+loss x (direction (alternative k s 1) j)+
    loss x (direction (alternative k s 2) j)+loss x (direction (alternative k s 3) j)=
    2+2*loss x (direction (cleanCase k s) j) := by
  cases j with
  | inl j =>
    obtain ⟨i,v⟩ := j
    have all : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases all with rfl|rfl|rfl|rfl <;> cases s <;>
      norm_num [loss,direction,alternative,sector,cleanCase,signBit] <;> ring
  | inr j =>
    cases s <;> norm_num [loss,direction,alternative,cleanCase,signBit] <;> ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem four_mix (x : Rows k → K) (s : Bool) :
    cost x (direction (alternative k s 0))+cost x (direction (alternative k s 1))+
    cost x (direction (alternative k s 2))+cost x (direction (alternative k s 3))=
    2*((8*k+1 : ℕ) : K)+2*cost x (direction (cleanCase k s)) := by
  unfold cost
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  simp only [row_mix,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,row_size]
  ring

theorem soft_adverse (x : Rows k → K) :
    ∃ s, ((8*k+1 : ℕ) : K)≤cost x (direction (cleanCase k s)) := by
  have h : cost x (direction (cleanCase k true))+cost x (direction (cleanCase k false))=
      2*((8*k+1 : ℕ) : K) := by
    have each (j : Rows k) : loss (x j) (direction (cleanCase k true) j)+
        loss (x j) (direction (cleanCase k false) j)=2 := by
      cases j <;> simp [loss,direction,cleanCase,signBit] <;> ring
    unfold cost
    rw [←sum_add_distrib]
    simp only [each,sum_const,nsmul_eq_mul,card_univ,row_size]
    ring
  by_cases hi : ((8*k+1 : ℕ) : K)≤cost x (direction (cleanCase k true))
  · exact ⟨true,hi⟩
  exact ⟨false,by linarith⟩

theorem soft_floor {q : Case k → ℕ → Rows k → K} (ok : SoftEnd (stream k) 1 T q) :
    10*k+1≤T := by
  have full := soft_travel ok (cleanCase k true) 0 (by omega)
  rw [ok.init,Nat.one_mul,Nat.sub_zero] at full
  simp only [cost,loss,Pi.zero_apply,zero_mul,sub_zero,sum_const,nsmul_eq_mul,mul_one,
    card_univ,row_size,Nat.cast_le] at full
  obtain ⟨s,a⟩ := soft_adverse (q (cleanCase k true) k)
  let u := cleanCase k s
  rw [ok.causal _ _ u (same_start _ _)] at a
  have path (i : ℕ) (start : k≤i) (stop : i≤T) :
      gap (q u k) (q u i)≤((i-k : ℕ) : K) := by
    induction i,start using Nat.le_induction with
    | base => simp [gap]
    | succ i low ih =>
      rw [show i+1-k=i-k+1 by omega,Nat.cast_add]
      exact (gap_triangle _ _ _).trans (add_le_add (ih (by omega)) (ok.speed u i stop))
  have move := path (3*k) (by omega) (by omega)
  rw [show 3*k-k=2*k by omega] at move
  have via := gap_triangle (q u k) (q u (3*k)) (target (direction u))
  rw [target_gap (ok.within u _ (by omega)),target_gap (ok.within u _ (by omega))] at via
  change ((8*k+1 : ℕ) : K)≤cost (q u k) (direction u) at a
  have upper (i : Fin 4) : cost (q u (3*k)) (direction (alternative k s i))
      ≤((T-3*k : ℕ) : K) := by
    have z := soft_travel ok (alternative k s i) (3*k) (by omega)
    rw [ok.causal _ (alternative k s i) u (same_group rfl),Nat.one_mul] at z
    exact z
  have eq := four_mix (q u (3*k)) s
  have result : ((7*k+1 : ℕ) : K)≤((T-3*k : ℕ) : K) := by
    change _=2*((8*k+1 : ℕ) : K)+2*cost (q u (3*k)) (direction u) at eq
    push_cast at a move eq ⊢
    linarith [upper 0,upper 1,upper 2,upper 3]
  rw [Nat.cast_le] at result
  omega

theorem exact_soft (pos : 0<k) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∃ q : Case k → ℕ → Rows k → F, SoftEnd (stream k) 1 (10*k+1) q) ∧
    ∀ T (q : Case k → ℕ → Rows k → F), SoftEnd (stream k) 1 T q → 10*k+1≤T :=
  ⟨soft_on_time pos F,fun _ _ ok => soft_floor ok⟩

#print axioms sector_size
#print axioms row_mix
#print axioms four_mix
#print axioms soft_adverse
#print axioms soft_floor
#print axioms exact_soft
end Reveal
