import ProjectionWords
import EntryList

/-! The code-only checks imply exactly the original tests, provided
    that the corresponding sheet alignment proofs are supplied. -/
namespace CoverToChains.Concrete.Replay
open S8Blue S8Blue.Words Replay8

theorem word_codes : words = Projection.codes := by
  unfold words vertices
  rw [List.map_map]
  exact List.attach_map_val (l:=(List.range' 1 8).permutations) (f:=Cut40.digits)

theorem from_roots {xs : List Spec} {ys : List Sheet} {m : Menu} {qs : List Nat}
    (h : aligned xs ys = true) (p : Projection.roots Projection.codes m xs qs = true) :
    rootPart words m xs ys qs = true := by
  rw [word_codes,Projection.root_eq h,p]

theorem from_gaps {xs : List Spec} {ys : List Sheet}
    (h : aligned xs ys = true) (p : Projection.forest Projection.codes xs = true) :
    forestPart words xs ys = true := by
  rw [word_codes,Projection.forest_eq h,p]

#print axioms word_codes
#print axioms from_roots
#print axioms from_gaps
end CoverToChains.Concrete.Replay
