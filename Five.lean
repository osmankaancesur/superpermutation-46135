import Normalize
import Shards
namespace CoverToChains
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

/-- Exact code order of the five completions in a root file. -/
def completions : List ℕ → List (List ℕ)
  | a :: b :: c :: w =>
    [w ++ [a,c,b], w ++ [b,a,c], w ++ [b,c,a], w ++ [c,a,b], w ++ [c,b,a]]
  | _ => []

theorem five_nodup (u : Vtx 8) :
    (completions u.val).length = 5 ∧ (completions u.val).Nodup := by
  have len := u.property.length
  have nd := u.property.1
  generalize u.val = xs at *
  match xs with
  | [] | [_] | [_,_] => simp at len
  | a :: b :: c :: w =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    simp [completions,nd.1.1,nd.1.2.1,nd.2.1.1,Ne.symm nd.1.1,
      Ne.symm nd.1.2.1,Ne.symm nd.2.1.1]

theorem five_complete {x y : R}
    (w : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    y.entry.val ∈ completions x.exit.val := by
  obtain ⟨a,b,c,t,e,h⟩ := ew_three_cases (by decide : 3 ≤ 8) w
  have diff : y.entry.val ≠ t ++ [a,b,c] := by
    intro bad
    apply dis
    have link : x.lastEntry.val ~r x.exit.val := ⟨7,rfl⟩
    apply link.trans
    rw [e,bad]
    exact ⟨3,List.rotate_append_length_eq [a,b,c] t⟩
  rw [e,completions]
  simpa using h.resolve_left diff

noncomputable def allowed (p : List R) (y : R) : Bool :=
  match p.getLast? with
  | none => true
  | some x => decide (y.entry.val ∈ completions x.exit.val)

theorem allowed_ok {p : List R} {y : R}
    (cl : Clean NRow.len edge NRow.entries apart (p ++ [y])) :
    allowed p y = true := by
  unfold allowed
  cases e : p.getLast? with
  | none => rfl
  | some x =>
    obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp e
    simp only [List.append_assoc,List.cons_append,List.nil_append] at cl
    have a : Clean NRow.len edge NRow.entries apart [x,y] := by
      apply clean_interval _ _ _ _ (a := l) (b := [])
      simpa using cl
    have w := a.links (edge x y) (by simp [seams])
    have d := a.disjoint
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.pairwise_append] at d
    have dis := d.2.2 _ (x.lastEntry_mem (a.lengths _ (by simp)).1) _
      (y.entry_mem (a.lengths _ (by simp)).1)
    exact decide_eq_true (five_complete w dis)

theorem five_filter (p : List R) : (choices p).filter (allowed p) = choices p := by
  classical
  apply List.filter_eq_self.mpr
  intro y hy
  unfold choices at hy
  exact allowed_ok (of_decide_eq_true (List.mem_filter.mp hy).2).1

#print axioms five_nodup
#print axioms five_filter

noncomputable def fiveChoices (p : List R) := (choices p).filter (allowed p)

def ShardRuns (roots : List (List R)) : Prop :=
  ∀ i : Fin 97, visit (subNext NRow.len fiveChoices i) (rowScore NRow.len) 72
    (output (listed roots) i) 769 [] 0 72 = true

theorem root_of_shards {roots : List (List R)} (shards : ShardRuns roots) :
    RootRun roots := by
  have f : fiveChoices = choices := funext five_filter
  unfold RootRun
  rw [← f]
  apply Traversal.merge NRow.len
  exact fun i _ => shards i

theorem lower_shards {roots : List (List R)}
    (shards : ShardRuns roots) (trees : TreeRuns roots)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length :=
  lower_normalized (root_of_shards shards) trees word covers

#print axioms lower_shards
end CoverToChains
