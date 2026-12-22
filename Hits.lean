import Accounting

namespace IntervalBound

def interiorScores (T total : Int) : Int → List Int → Bool
  | _, [] | _, [_] => true
  | z, x :: y :: t => decide (0 < z+x ∧ z+x < T ∧ total-(z+x) < T) &&
    interiorScores T total (z+x) (y :: t)

theorem interior_ok {T total : Int} {l r : List Int} {z : Int}
    (h : interiorScores T total z (l ++ r) = true) (hl : l ≠ []) (hr : r ≠ []) :
    0 < z+l.sum ∧ z+l.sum < T ∧ total - (z+l.sum) < T := by
  induction l generalizing z with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => contradiction
      | cons y t =>
        simp only [List.cons_append,List.nil_append,interiorScores,Bool.and_eq_true,
          decide_eq_true_eq] at h
        simpa using h.1
    | cons y t =>
      rw [List.cons_append,List.cons_append,interiorScores,Bool.and_eq_true] at h
      rw [List.sum_cons,← Int.add_assoc]
      exact ih h.2 (by simp)

def hitOK (T : Int) (p : List Int) :=
  decide (T ≤ p.sum) && interiorScores T p.sum 0 p

theorem hit_sound {T : Int} {p : List Int} (h : hitOK T p = true) :
    FirstHit T p := by
  rw [hitOK,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  intro l r e hl hr
  subst p
  simpa only [Int.zero_add] using interior_ok h.2 hl hr

theorem minimal_sound {T : Int} {p : List Int} (pos : 0 < T) (h : hitOK T p = true) :
    Minimal T p := (first_hit_iff pos).mpr (hit_sound h)

#print axioms hit_sound
#print axioms minimal_sound
end IntervalBound
