import RootLaw
import GapLaw
import LightReduction

/-! No plug-in or native evaluation is imported here. The same
    numerical statements passed to the evaluator imply coverage. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue S8Blue.Words Cut40.Tail

theorem coverage {g : Guide.Catalog} {ys : List Sheet}
    (policy : Guide.verified g = true) (al : aligned Data.forest ys = true)
    (r : rootPart words (Guide.menu g) Data.forest ys residual = true)
    (s : forestPart words Data.forest ys = true) :
    One.Roots residual ∧ One.CoverGaps :=
  ⟨root_coverage policy al r, gap_coverage Data.prices.1 Data.passed al s⟩

theorem finish {g : Guide.Catalog} {ys : List Sheet}
    (policy : Guide.verified g = true) (al : aligned Data.forest ys = true)
    (pay : One.PaidEnds)
    (r : rootPart words (Guide.menu g) Data.forest ys residual = true)
    (s : forestPart words Data.forest ys = true) :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length := by
  obtain ⟨roots,gaps⟩ := coverage policy al r s
  exact Light.lower70 (One.all_roots pruned pay roots gaps)

#print axioms coverage
#print axioms finish
end CoverToChains.Concrete.Replay
