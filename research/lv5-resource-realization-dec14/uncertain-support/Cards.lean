import Phases
/- Uniform orientation cylinders and a finite portfolio union bound. -/
namespace RobustRevision
set_option maxHeartbeats 1600000

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (fun w => true::w) ++ (words n).map (fun w => false::w)

def agrees : List (Option Bool) → List Bool → Bool
  | [], [] => true
  | none::r, _::w => agrees r w
  | some a::r, b::w => (a==b) && agrees r w
  | _,_ => false

def blanks (req : List (Option Bool)) := req.countP Option.isNone

theorem cylinder (r : List (Option Bool)) :
    (words r.length).countP (agrees r)=2^blanks r := by
  induction r with
  | nil => simp [words,agrees,blanks]
  | cons a r ih =>
    cases a with
    | none =>
      simp only [List.length_cons,words,List.countP_append,List.countP_map,
        Function.comp_def,agrees,ih,blanks] at *
      simp [Nat.pow_succ]
      omega
    | some a =>
      cases a <;>
        simp [words,agrees,blanks,List.countP_append,List.countP_map,
          Function.comp_def,ih]

theorem count_or_le {X : Type} (s : List X) (p q : X → Bool) :
    s.countP (fun x => p x || q x) ≤ s.countP p + s.countP q := by
  induction s with
  | nil => simp
  | cons x s ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] at * <;> omega

theorem count_any_le {X A : Type} (s : List X) (L : List A)
    (satisfy : A → X → Bool) (N : Nat)
    (h : ∀ a ∈ L, s.countP (satisfy a)≤N) :
    s.countP (fun x => L.any (fun a => satisfy a x)) ≤ L.length*N := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hc := count_or_le s (satisfy a) (fun x => L.any (fun z => satisfy z x))
    have h1 := h a (by simp)
    have h2 := ih (fun u hu => h u (by simp [hu]))
    simp only [List.any_cons] at *
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem label_coverage (m d : Nat) (reqs : List (List (Option Bool)))
    (hn : ∀ r ∈ reqs, r.length=m ∧ blanks r≤m-d) :
    (words m).countP (fun x => reqs.any (fun r => agrees r x)) ≤
      reqs.length*2^(m-d) := by
  apply count_any_le
  intro r hr
  rw [←(hn r hr).1,cylinder]
  exact Nat.pow_le_pow_right (by decide) (by simpa [(hn r hr).1] using (hn r hr).2)

theorem words_size (m : Nat) : (words m).length=2^m := by
  induction m with
  | zero => simp [words]
  | succ m ih => simp [words,ih,Nat.pow_succ]; omega

theorem label_cap (m d : Nat) (reqs : List (List (Option Bool)))
    (hn : ∀ r ∈ reqs, r.length=m ∧ blanks r≤m-d) :
    (words m).countP (fun x => reqs.any (fun r => agrees r x)) ≤
       min (2^m) (reqs.length*2^(m-d)) := by
  have h := label_coverage m d reqs hn
  have hh := List.length_filter_le (fun x => reqs.any (fun r => agrees r x)) (words m)
  rw [←List.countP_eq_length_filter,words_size] at hh
  omega

end RobustRevision
