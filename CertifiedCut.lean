import LayerTail
import LayerData

/-! The initial 40 levels here have no formal verification hypothesis.
    The remaining 729 steps of each job and the forest still do. -/
namespace CoverToChains.Concrete.Cut
open Cut40 CoverToChains.Concrete.Indexed

theorem certified {roots : Marks}
    (tails : Data.depth40.all (runOne roots) = true) : RootRun roots :=
  root_after Data.complete tails

def remaining (f : Forest) :=
  Data.depth40.all (runOne (f.map Prod.fst)) && endsOK f && gapsOK f

theorem final_check {f : Forest} (ok : remaining f = true) : FiniteCheck := by
  simp only [remaining,Bool.and_eq_true] at ok
  exact finite_of_runs (certified ok.1.1) (trees_join ok.1.2 ok.2)

def testLines (rows : List String) :=
  match rows.mapM readLine with
  | none => false
  | some f => remaining f

theorem lower8 {rows : List String} (ok : testLines rows = true) :
    ∀ w : List (Fin 8), (∀ p : List (Fin 8), p.length = 8 → p.Nodup →
       ∃ u v : List (Fin 8), w = u ++ p ++ v) → 46135 ≤ w.length := by
  unfold testLines at ok
  split at ok
  · contradiction
  · exact lower (final_check ok)

#print axioms certified
#print axioms final_check
#print axioms lower8
end CoverToChains.Concrete.Cut
