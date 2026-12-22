import Engine
import GuideProof
import ScopedBound

/-! The last theorem before compiler-assisted evaluation. Both
    premises are closed Boolean tests. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue.Data Replay8.Guide.Data Cut40.Tail

theorem bound
    (r : rootPart words program forest sheets residual = true)
    (s : forestPart words forest sheets = true) :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length :=
  finish checked built One.paid r s

#print axioms bound
end CoverToChains.Concrete.Replay
