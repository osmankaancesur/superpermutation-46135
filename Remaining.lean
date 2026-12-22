import Scoped
import AllTails

/-! The point of the small tail certificates is an unconditional
    restriction on the location of any first hit, not just a count. -/
namespace CoverToChains.Concrete.One
open SuperpermLowerBounds Hunter IntervalBound IntervalBound.Traversal Cut40.Tail

theorem remaining : residual.length = 675 ∧
    ∀ p : Path, Route choices [] p → FirstHit 72 (p.map (rowScore NRow.len)) →
      40 < p.length ∧ Cut.Begins residual p :=
  ⟨count,fun _ route hit =>
    ⟨Cut.no_short route hit,Cut.located pruned route hit⟩⟩

theorem input_of_run (h : residual.all (Cut.runOne Fixed.roots) = true) :
    RootRun Fixed.roots :=
  Cut.trimmed Cut40.Data.complete pruned h

#print axioms Cut40.Tail.pruned
#print axioms Cut40.Tail.count
#print axioms remaining
#print axioms input_of_run
end CoverToChains.Concrete.One
