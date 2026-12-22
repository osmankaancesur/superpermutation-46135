import RunEnds
import Suspend

/-! Split the executable test in exactly the way used for the audit.
    Only successes are used, never the numerical diagnostics.
    No assumption about an external program or a hash is introduced. -/
namespace CoverToChains.Concrete.Indexed
open SuperpermLowerBounds Hunter IntervalBound

theorem fold_ok {A B : Type} {f : A → B → Option A} {xs : List B}
    {s t : A} (h : xs.foldlM f s = some t) {x : B} (mem : x ∈ xs) :
    ∃ u v, f u x = some v := by
  induction xs generalizing s with
  | nil => simp at mem
  | cons y ys ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,ok⟩ := h
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,_,hz⟩
    · exact ih ok m

/-- Only the combined positive gap and exceptional-hit traversals. -/
def gapsOnly : ℕ → Marks → Tree → Bool
  | 0,_,_ => false
  | k+1,M,.node d kids =>
    (gapSweep d M (kids.map Prod.fst)).isSome &&
      kids.all fun e => gapsOnly k (e.1::M) e.2

/-- The very same recursive 'ends' as in the streaming executable. -/
theorem join_runs {n : ℕ} {M : Marks} {t : Tree} {counts : ℕ × ℕ}
    (eh : ends n M t = some counts) (gh : gapsOnly n M t = true) :
    allTrees n M t = true := by
  induction n generalizing M t counts with
  | zero => simp [ends] at eh
  | succ n ih =>
    cases t with
    | node d kids =>
      simp only [gapsOnly,Bool.and_eq_true,List.all_eq_true] at gh
      simp only [ends,guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at eh
      split at eh
      · rename_i legal
        split at eh
        · rename_i small
          obtain ⟨_,_,_,_,k,ek,hf⟩ := eh
          simp only [allTrees,feesOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
          refine ⟨⟨⟨⟨legal,small⟩,by simp [ek]⟩,gh.1⟩,?_⟩
          intro e he
          obtain ⟨u,v,hv⟩ := fold_ok hf he
          simp only [Option.bind_eq_some_iff] at hv
          obtain ⟨_,ok,_⟩ := hv
          exact ih ok (gh.2 e he)
        · simp at eh
      · simp at eh

def endsOK (f : Forest) :=
  f.all fun e => (ends 3 [e.1] e.2).isSome

def gapsOK (f : Forest) :=
  f.all fun e => gapsOnly 3 [e.1] e.2

theorem trees_join {f : Forest} (eh : endsOK f = true) (gh : gapsOK f = true) :
    TreeRuns (f.map Prod.fst) := by
  apply trees_ok (n := 3)
  rw [trees,List.all_eq_true]
  intro e he
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp eh e he)
  exact join_runs ok (List.all_eq_true.mp gh e he)

def frontierOK (f : Forest) : Bool :=
  match jobs40 with
  | none => false
  | some js => js.all fun j => (resumeAt (f.map Prod.fst) 729 j).isSome

theorem roots_join {f : Forest} (ok : frontierOK f = true) :
    RootRun (f.map Prod.fst) := by
  unfold frontierOK at ok
  split at ok
  · contradiction
  · rename_i js splitOK
    exact root_of_frontier splitOK fun j hj =>
      Option.isSome_iff_exists.mp (List.all_eq_true.mp ok j hj)

def completed (f : Forest) : Bool := frontierOK f && endsOK f && gapsOK f

theorem finite_join {f : Forest} (success : completed f = true) : FiniteCheck := by
  simp only [completed,Bool.and_eq_true] at success
  exact finite_of_runs (roots_join success.1.1) (trees_join success.1.2 success.2)

def fromLines (rows : List String) : Bool :=
  match rows.mapM readLine with
  | none => false
  | some f => completed f

theorem bound8 {rows : List String} (success : fromLines rows = true) :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length := by
  unfold fromLines at success
  split at success
  · contradiction
  · exact lower (finite_join success)

#print axioms join_runs
#print axioms trees_join
#print axioms roots_join
#print axioms finite_join
#print axioms bound8
end CoverToChains.Concrete.Indexed

