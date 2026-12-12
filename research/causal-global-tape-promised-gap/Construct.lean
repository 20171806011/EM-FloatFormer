import Promise

namespace SharedTape
variable {n m : ℕ} {ds : List Row}

/-- Each draw can be either a hold or a set on zero, always flip on one. -/
def action (hold : Bool) : Row :=
  fun z x => if x then !z else if hold then z else true

def normalize (d : Row) : Row :=
  action (decide (d true false ≠ d false false))

theorem normalize_one (d : Row) (z : Bool) : normalize d z true = !z := by
  simp [normalize,action]

theorem normalize_zero (d : Row) (z : Bool) :
    normalize d z false = if d true false ≠ d false false then z else true := by
  simp [normalize,action]

theorem same_safety (d : Row) : safe (normalize d) ↔ safe d := by
  rw [safe, normalize_zero,normalize_zero]
  unfold safe
  split <;> simp [*]

theorem preserve {x} (flat : Base x) (len : x.length=ds.length) :
    run true (ds.map normalize) x = true := by
  induction flat generalizing ds with
  | nil => cases ds <;> simp_all [run]
  | zero _ ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      rw [List.map_cons,run,normalize_zero,ite_self]
      exact ih (by simpa using len)
  | pair _ ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      cases ds with
      | nil => simp at len
      | cons e ds =>
        rw [List.map_cons,List.map_cons,run,normalize_one,run,normalize_one,Bool.not_not]
        exact ih (by simpa using len)

theorem suffix_value (ds : List Row) (z : Bool) :
    run z (ds.map normalize) (zeros ds.length) = true ↔ z=true ∨ ¬clean ds := by
  induction ds generalizing z with
  | nil => simp [run,clean]
  | cons d ds ih =>
    rw [List.length_cons,zeros,List.replicate_succ,List.map_cons,run,normalize_zero,
      ih,clean_cons]
    by_cases h : d true false ≠ d false false
    · simp [safe,h]
    · simp [safe,h]

theorem marked (u : List Bool) (flat : Base u) (k : ℕ)
    (len : ((u++[true])++zeros k).length=ds.length) :
    run true (ds.map normalize) ((u++[true])++zeros k) = true ↔ ¬clear k ds := by
  have size : ds.length = u.length+1+k := by simp [zeros] at len; omega
  let pre := ds.take (u.length+1)
  let tail := ds.drop (u.length+1)
  have lp : pre.length=u.length+1 := by simp [pre,size]
  have lt : tail.length=k := by simp [tail,size]
  have together : pre++tail=ds := List.take_append_drop ..
  have init : run true (pre.map normalize) (u++[true]) = false := by
    have ex : ∃ as d, pre=as++[d] := by
      cases h : pre.reverse with
      | nil => simp at h; rw [h] at lp; simp at lp
      | cons d as =>
        refine ⟨as.reverse,d,?_⟩
        simpa using congrArg List.reverse h
    obtain ⟨as,d,eq⟩ := ex
    rw [eq,List.map_append,split true _ u (by rw [eq] at lp; simp at lp; simp [lp]),
      preserve flat (by rw [eq] at lp; simp at lp; exact lp.symm)]
    simp [run,normalize_one]
  have mapped : ds.map normalize=pre.map normalize++tail.map normalize := by
    rw [← List.map_append,together]
  rw [mapped,split true _ (u++[true]) (by simp [lp]),init,clear,
      show ds.length-k=u.length+1 by omega]
  change run false (tail.map normalize) (zeros k)=true ↔ ¬clean tail
  rw [← lt,suffix_value]
  simp

theorem sufficient (ok : window n m ds) : wins n m true id (ds.map normalize) := by
  intro x v len h
  rw [List.length_map] at len
  rcases h with ⟨base,rfl⟩|⟨u,k,hu,rfl,small|large⟩
  · exact preserve base len
  · obtain ⟨hk,rfl⟩ := small
    have b := clear_le hk ok.1
    have f := (marked u hu k len).not.mpr (not_not.mpr b)
    exact Bool.eq_false_iff.mpr f
  · obtain ⟨hk,rfl⟩ := large
    exact (marked u hu k len).mpr (fun h => ok.2 (clear_le hk h))

theorem preserved (k : ℕ) (ds : List Row) : clear k (ds.map normalize) ↔ clear k ds := by
  simp [clear,← List.map_drop,clean,same_safety]

theorem exact_window (hm : n≤m) (ht : m<ds.length) :
    wins n m true id (ds.map normalize) ↔ window n m ds := by
  refine ⟨fun ok => ?_,sufficient⟩
  have h := necessary hm (by simpa) ok
  simpa [window,preserved] using h

#print axioms normalize_one
#print axioms normalize_zero
#print axioms same_safety
#print axioms preserve
#print axioms suffix_value
#print axioms marked
#print axioms sufficient
#print axioms preserved
#print axioms exact_window
end SharedTape
