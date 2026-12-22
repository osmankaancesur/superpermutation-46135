import EngineBound
import NativeGaps
import NativeRoots

/-! Compiler-assisted result. The audit log enumerates all additional
    axioms. For the pure reduction import EngineBound instead. -/
namespace CoverToChains.Concrete.Replay

theorem lower_46135 :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length :=
  bound root_results gap_results

#print axioms lower_46135
end CoverToChains.Concrete.Replay
