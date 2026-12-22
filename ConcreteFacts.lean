import Position
import ThresholdData
import SeparateData
import Fixed

/-! These claims are unconditional. They cover the actual decoded
    forest, as opposed to numerical witnesses supplied separately.
    The three geometric premises of Fixed.bound are unaffected. -/
namespace CoverToChains.Concrete.Fixed
open S8Blue CoverToChains.Concrete.Blue
open SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem distinct_roots : roots.length = 27745 ∧ roots.Nodup := by
  refine ⟨?_,no_duplicates S8Blue.Data.splitOK S8Blue.Data.passed⟩
  rw [roots,List.length_map]
  exact S8Blue.Data.prices.2.1

theorem every_node (p : Spec) (mem : p ∈ S8Blue.Data.forest) :
    Recorded 3 5 11 72 343 p :=
  (root_local (List.all_eq_true.mp S8Blue.Data.passed p mem)).1

theorem every_root (p : Path) (mem : p ∈ roots) :
    40 < p.length ∧ (∃ x r, p = x::r ∧ x.entry = idVtx 8) ∧
    (∀ x ∈ p, 1 ≤ x.len ∧ x.len ≤ 7) ∧
    (∀ j ∈ seams edge p, j = 3) ∧ holes NRow.len p ≤ 343 ∧
    Minimal 72 (p.map (rowScore NRow.len)) := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,good,len,start⟩ := root_local (List.all_eq_true.mp S8Blue.Data.passed t ht)
  exact ⟨len,start,good.sizes,good.links,good.spare,good.minimal⟩

#print axioms distinct_roots
#print axioms every_node
#print axioms every_root
end CoverToChains.Concrete.Fixed
