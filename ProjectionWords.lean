import EntryProjection
import Mathlib.Data.List.Defs

/-! The same order as in EntryList. ProjectionLink transports the
    result to the original definitions without evaluating permutations. -/
namespace Replay8.Projection
def codes := (List.range' 1 8).permutations.map Cut40.digits
#print axioms codes
end Replay8.Projection
