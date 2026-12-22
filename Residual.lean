import Traversal

namespace IntervalBound.Traversal
variable {α : Type} (next : List α → List α) (s : α → Int)

/-- When skip is C, leave breaches to the child scan.
    With none, fail immediately above G (the arm scan). -/
def cap (G : Int) (skip : Option Int) : Nat → List α → Int → Bool
  | 0, _, _ => true
  | n+1, p, z => (next p).all fun x =>
    let v := z + s x
    if v ≤ 0 ∨ skip.any (fun c => decide (c < v)) then true
    else decide (v ≤ G) && cap G skip n (p ++ [x]) v

theorem cap_ok {G : Int} {skip : Option Int} {n : Nat} {p t : List α} {z : Int}
    (run : cap next s G skip n p z = true)
    (route : Route next p t) (budget : t.length ≤ n) (start : z ≤ G)
    (hpre : ∀ a b, t = a ++ b → a ≠ [] →
      0 < z + val s a ∧ ∀ c, skip = some c → z + val s a ≤ c) :
    z + val s t ≤ G := by
  induction n generalizing p t z with
  | zero =>
    have e : t = [] := by simpa using budget
    simpa [e,val]
  | succ n ih =>
    cases t with
    | nil => simpa [val]
    | cons x xs =>
      have mem : x ∈ next p := by simpa using route [] x xs rfl
      rw [cap,List.all_eq_true] at run
      have step := run x mem
      have h := hpre [x] xs rfl (by simp)
      simp only [val,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,Int.add_zero] at h
      have keep : ¬ (z + s x ≤ 0 ∨ skip.any (fun c => decide (c < z + s x)) = true) := by
        cases skip with
        | none => simp; omega
        | some c =>
          have := h.2 c rfl
          simp; omega
      simp only [if_neg keep, Bool.and_eq_true, decide_eq_true_eq] at step
      have bound := ih (t := xs) step.2 (by
        intro l y r eq
        simpa using route (x :: l) y r (by simp [eq])) (by simpa using budget) step.1
        (by
          intro a b e _
          have hh := hpre (x :: a) b (by simp [e]) (by simp)
          simpa [val,Int.add_assoc] using hh)
      simpa [val,Int.add_assoc] using bound

theorem arm_ok {U G : Int} {n : Nat} {t : List α}
    (hu : 0 ≤ U)
    (run : cap next s G none n [] (G-U) = true)
    (route : Route next [] t) (budget : t.length ≤ n)
    (tails : ∀ a b, t = a ++ b → val s b ≤ G) :
    val s t ≤ U := by
  apply tested_ok tails
  intro pre
  apply cap_ok next s run route budget (by omega)
  exact fun a b e h => ⟨pre a b e h,by simp⟩

theorem gap_ok {G C : Int} {n : Nat} {t : List α}
    (hg : 0 ≤ G)
    (run : cap next s G (some C) n [] 0 = true)
    (route : Route next [] t) (budget : t.length ≤ n)
    (hpre : ∀ a b, t = a ++ b → val s a ≤ C)
    (pos : Positive (t.map s)) : val s t ≤ G := by
  rw [← Int.zero_add (val s t)]
  apply cap_ok next s run route budget hg
  intro a b e ha
  have h := pos (a.map s) (b.map s) (by simp [e]) (by simp [ha])
  simp [val,h]
  exact hpre a b e

theorem child_ok {T A : Int} {n : Nat} {t : List α} (accept : List α → Bool)
    (ht : 0 < T) (max : ∀ x ∈ t, s x ≤ A)
    (run : visit next s T accept n [] 0 A = true)
    (route : Route next [] t) (budget : t.length ≤ n)
    (hit : FirstHit T (t.map s)) : accept t = true := by
  have lo : T ≤ val s t := hit.1
  have ne : t ≠ [] := by intro e; simp [e,val] at lo; omega
  have proper : ∀ a b, t = a ++ b → a ≠ [] → b ≠ [] →
      0 < 0 + val s a ∧ 0 + val s a < T ∧ val s b < T := by
    intro a b e ha hb
    have h := hit.2 (a.map s) (b.map s) (by simp [e]) (by simp [ha]) (by simp [hb])
    rw [e,List.map_append,List.sum_append] at h
    unfold val
    omega
  apply follow next s T accept run route budget ne ht (by omega) _ proper
  cases t with
  | nil => contradiction
  | cons x xs =>
    have hx := max x (by simp)
    have hxs : val s xs < T := by
      by_cases b : xs = []
      · simpa [b,val]
      exact (proper [x] xs rfl (by simp) b).2.2
    simp only [val,List.map_cons,List.sum_cons] at hxs ⊢
    omega

#print axioms arm_ok
#print axioms gap_ok
#print axioms child_ok
end IntervalBound.Traversal
