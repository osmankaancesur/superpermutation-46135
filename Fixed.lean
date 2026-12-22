import FirstForty
import BlueprintSound
import BlueprintData

/-! A single closed data set is used throughout. The two imported
    data theorems have no hypotheses. The three geometric tests are
    explicit and no program result is assumed as an axiom. -/
namespace CoverToChains.Concrete.Fixed
open S8Blue CoverToChains.Concrete.Blue

def roots := S8Blue.Data.forest.map path

def suffixes := Cut40.Data.depth40.all (Cut.runOne roots)
def endpoints := S8Blue.Data.forest.all (geometry true 3 [])
def gaps := S8Blue.Data.forest.all (geometry false 3 [])

theorem trees (e : endpoints = true) (g : gaps = true) : TreeRuns roots :=
  all_ok S8Blue.Data.prices.1 e g

theorem finite (s : suffixes = true) (e : endpoints = true)
    (g : gaps = true) : FiniteCheck :=
  finite_of_runs (Cut.certified s) (trees e g)

theorem bound (s : suffixes = true) (e : endpoints = true) (g : gaps = true) :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length :=
  lower (finite s e g)

#print axioms Cut40.Data.complete
#print axioms Cut40.Data.count
#print axioms S8Blue.Data.prices
#print axioms trees
#print axioms finite
#print axioms bound
end CoverToChains.Concrete.Fixed
