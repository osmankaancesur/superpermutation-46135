import Remaining
import LightReduction
import AllArms

/-! The coverage statements are expressed directly in terms of clean
    paths, not the return values of a particular checker. -/
namespace CoverToChains.Concrete.One
open Cut40.Tail

theorem paid : PaidEnds :=
  endpoints S8Blue.Data.passed S8Blue.Data.covered S8Blue.Data.built

theorem bound (r : Roots residual) (g : CoverGaps) :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length :=
  Light.lower70 (all_roots pruned paid r g)

#print axioms paid
#print axioms bound
end CoverToChains.Concrete.One
