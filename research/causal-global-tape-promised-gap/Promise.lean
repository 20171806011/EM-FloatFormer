import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

namespace SharedTape
abbrev Table (S : Type) := S → Bool → S
abbrev Row := Table Bool
abbrev zeros (a : ℕ) := List.replicate a false
abbrev ones (a : ℕ) := List.replicate a true

inductive Base : List Bool → Prop
  | nil : Base []
  | zero {x} : Base x → Base (false::x)
  | pair {x} : Base x → Base (true::true::x)

/-- A legal pair consists of a word and its required exact answer. -/
def test (n m : ℕ) (x : List Bool) (v : Bool) : Prop :=
  (Base x ∧ v=true) ∨ ∃ u k, Base u ∧ x=(u++[true])++zeros k ∧
    ((k≤n ∧ v=false) ∨ (m≤k ∧ v=true))

variable {S : Type} {n m : ℕ}
def run (s : S) : List (Table S) → List Bool → S
  | d::ds, x::xs => run (d s x) ds xs
  | _, _ => s

def wins (n m : ℕ) (s : S) (o : S → Bool) (ds : List (Table S)) :=
  ∀ x v, x.length=ds.length → test n m x v → o (run s ds x) = v

theorem split (s : S) (u : List (Table S)) (x : List Bool)
    (hx : x.length = u.length) (v : List (Table S)) (y : List Bool) :
    run s (u++v) (x++y) = run (run s u x) v y := by
  induction u generalizing x s with
  | nil => simp at hx; subst x; rfl
  | cons d ds ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp at hx
      exact ih (d s a) x hx

theorem base_zero (k : ℕ) : Base (zeros k) := by
  induction k with
  | zero => exact .nil
  | succ k ih => rw [zeros,List.replicate_succ]; exact .zero ih

theorem cat {x y} (u : Base x) (v : Base y) : Base (x++y) := by
  induction u with
  | nil => exact v
  | zero _ h => exact .zero h
  | pair _ h => exact .pair h

theorem ones_pair (k : ℕ) :
    Base (ones k) ∨ Base (ones (k+1)) := by
  induction k with
  | zero => exact .inl .nil
  | succ k ih =>
    rcases ih with h|h
    · right
      rw [ones,List.replicate_succ,List.replicate_succ]
      exact .pair h
    · exact .inl h

theorem ones_test (p k : ℕ) :
    ∃ v, test n m (zeros (p+1) ++ ones k) v ∧
      test n m ((zeros p ++ [true]) ++ ones k) (!v) := by
  have odd (u : List Bool) (hu : Base u) : test n m (u++[true]) false :=
    Or.inr ⟨u,0,hu,by simp [zeros],Or.inl ⟨Nat.zero_le _,rfl⟩⟩
  have e : (zeros p ++ [true]) ++ ones k = zeros p ++ ones (k+1) := by
    rw [List.append_assoc,ones,ones,List.replicate_succ]; rfl
  rw [e]
  rcases ones_pair k with h|h
  · refine ⟨true, Or.inl ⟨cat (base_zero _) h,rfl⟩, ?_⟩
    rw [ones,List.replicate_succ',← List.append_assoc]
    exact odd _ (cat (base_zero _) h)
  · cases k with
    | zero => cases h
    | succ j =>
      have h' : Base (ones j) := by
        rw [ones,List.replicate_succ,List.replicate_succ] at h
        cases h with | pair a => exact a
      refine ⟨false,?_,Or.inl ⟨cat (base_zero _) h,rfl⟩⟩
      rw [ones,List.replicate_succ',← List.append_assoc]
      exact odd _ (cat (base_zero _) h')

def safe (d : Row) := d true false ≠ d false false

def clean (ds : List Row) := ∀ d ∈ ds, safe d

def clear (k : ℕ) (ds : List Row) := clean (ds.drop (ds.length-k))

def window (n m : ℕ) (ds : List Row) := clear n ds ∧ ¬clear m ds

theorem clean_cons (d : Row) (ds : List Row) :
    clean (d::ds) ↔ safe d ∧ clean ds := by simp [clean]

theorem clear_le {ds : List Row} (h : n ≤ m) (good : clear m ds) : clear n ds := by
  intro d hd
  have e : ds.length-n=ds.length-m+(ds.length-n-(ds.length-m)) := by omega
  rw [e,← List.drop_drop] at hd
  exact good d (List.mem_of_mem_drop hd)

theorem clean_iff (ds : List Row) (a b : Bool) :
    run a ds (zeros ds.length) ≠ run b ds (zeros ds.length) ↔
    a ≠ b ∧ clean ds := by
  induction ds generalizing a b with
  | nil => simp [run,clean]
  | cons d ds ih =>
    rw [List.length_cons,zeros,List.replicate_succ,run,run,
      ih (d a false) (d b false),clean_cons]
    cases a <;> cases b <;> simp [safe,ne_comm]

theorem only_two (o : Bool → Bool) {a b : Bool} (h : o a ≠ o b) :
    Function.Injective o := by
  intro x y xy
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [ne_comm]

theorem short_long {s : Bool} {o : Bool → Bool}
    {pre ds : List Row} (hp : 0 < pre.length)
    (good : wins n m s o (pre++ds)) :
    (ds.length ≤ n → clean ds) ∧ (m ≤ ds.length → ¬ clean ds) := by
  obtain ⟨p,hp⟩ : ∃ p,pre.length=p+1 := ⟨pre.length-1,by omega⟩
  let a := zeros (p+1)
  let b := zeros p ++ [true]
  have la : a.length = pre.length := by simp [a,zeros,hp]
  have lb : b.length = pre.length := by simp [b,zeros,hp]
  have tail (x y : List Bool) (v : Bool) (hx : x.length=pre.length)
      (hy : y.length=ds.length) (ok : test n m (x++y) v) :
      o (run (run s pre x) ds y) = v := by
    rw [← split s pre x hx]
    exact good _ _ (by simp [hx,hy]) ok
  have z := tail a (zeros ds.length) true la (by simp [zeros])
    (.inl ⟨cat (base_zero _) (base_zero _),rfl⟩)
  constructor
  · intro small
    have u := tail b (zeros ds.length) false lb (by simp [zeros])
      (.inr ⟨_,_,base_zero p,rfl,.inl ⟨small,rfl⟩⟩)
    exact ((clean_iff ds _ _).mp (fun eq => by rw [eq,u] at z; contradiction)).2
  · intro large cl
    obtain ⟨v,f,g⟩ := ones_test (n:=n) (m:=m) p ds.length
    have one := tail a (ones ds.length) v la (by simp [ones]) f
    have two := tail b (ones ds.length) (!v) lb (by simp [ones]) g
    have diff : o (run (run s pre a) ds (ones ds.length)) ≠
        o (run (run s pre b) ds (ones ds.length)) := by rw [one,two]; simp
    have live : run s pre a ≠ run s pre b := fun eq => diff (by rw [eq])
    have u := tail b (zeros ds.length) true lb (by simp [zeros])
      (.inr ⟨_,_,base_zero p,rfl,.inr ⟨large,rfl⟩⟩)
    exact (clean_iff ds _ _).mpr ⟨live,cl⟩ ((only_two o diff) (z.trans u.symm))

theorem necessary {s : Bool} {o : Bool → Bool} {ds : List Row}
    (hm : n≤m) (ht : m<ds.length) (good : wins n m s o ds) :
    window n m ds := by
  have cut (k : ℕ) (h : k≤m) :
      (k≤n → clear k ds) ∧ (m≤k → ¬clear k ds) := by
    have e : (ds.take (ds.length-k) ++ ds.drop (ds.length-k))=ds := List.take_append_drop ..
    have g := short_long (pre:=ds.take (ds.length-k)) (ds:=ds.drop (ds.length-k))
      (s:=s) (o:=o) (n:=n) (m:=m) (by rw [List.length_take]; omega) (by rwa [e])
    rwa [List.length_drop,show ds.length-(ds.length-k)=k by omega] at g
  exact ⟨(cut n hm).1 le_rfl,(cut m le_rfl).2 le_rfl⟩

#print axioms split
#print axioms base_zero
#print axioms cat
#print axioms ones_pair
#print axioms ones_test
#print axioms clean_cons
#print axioms clear_le
#print axioms clean_iff
#print axioms only_two
#print axioms short_long
#print axioms necessary

end SharedTape
