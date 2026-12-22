import LightTrees
import ConcreteFacts

/-! Variant of Normalize.finite_of_runs using the full multiplier 70
    in the admissibility inequality. This uses no equality-case lemma. -/
namespace CoverToChains.Concrete.Light
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal CoverToChains.Concrete.W

def Finite70 : Prop :=
  ∀ F : List (List R), (rowsEntries F.flatten).Pairwise apart →
    Simple edge F → (∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 7) →
    holes NRow.len F.flatten ≤ 343 → AllRoots NRow.len F 70

theorem finite_of_runs70 {roots : List (List R)}
    (scan : RootRun roots) (trees : Trees70 roots) : Finite70 := by
  intro F d good lengths spare L hL l y r e hit
  have a : Legal NRow.len edge F := ⟨good,lengths,spare⟩
  subst L
  have cl := clean_interval _ _ _ _ (clean_member _ _ _ _ d a hL)
  obtain ⟨_,_,_,x,t,rfl,w⟩ := root_data _ (fun z hz => (cl.lengths z hz).2) cl.spare hit
  let g := normRelabelling x.entry
  let K := F.map (List.map (renameRow g))
  let Y := (x :: t).map (renameRow g)
  obtain ⟨dk,ak⟩ := move_family g d a
  have hk : l.map (renameRow g) ++ Y ++ r.map (renameRow g) ∈ K := by
    simpa only [List.map_append] using List.mem_map_of_mem (f := List.map (renameRow g)) hL
  have ck := clean_interval _ _ _ _ (clean_member _ _ _ _ dk ak hk)
  have hy : FirstHit 72 (Y.map (rowScore NRow.len)) := by
    rw [show Y.map (rowScore NRow.len) = (x::t).map (rowScore NRow.len) by
      unfold Y; rw [List.map_map]; rfl]
    exact hit
  have anchor : Anchor (renameRow g x) := relabelV_normRelabelling x.entry
  have route : Route choices [] Y :=
    root_route _ _ _ _ choices_cover anchor w ck
  have yes := covers_root _ _ _ (fun z hz => (ck.lengths z hz).2) ck.spare hy route scan
  classical
  unfold listed at yes
  simp only [decide_eq_true_eq] at yes
  have mem : Y ∈ roots := yes
  have cert : Certified NRow.len K 70 [Y] :=
    tree_sound _ _ _ _ _ _ _ pool_ok (domain_of dk ak) (trees Y mem)
  obtain ⟨undo,fg,gf⟩ := undo_rename g
  have original := Transport.back (renameRow g) undo fg gf NRow.len (fun _ => rfl) (F := F) cert
  simpa only [List.map_cons,List.map_nil,show Y.map undo = x::t from
    Transport.undo (renameRow g) undo gf (x::t)] using original

theorem lower70 (tests : Finite70) (word : List (Fin 8))
    (covers : SuperpermutationBounds.Covers word) : 46135 ≤ word.length := by
  apply covers_conditional _ word covers
  intro F h
  obtain ⟨d,a,_⟩ := h
  exact exclusion_of_certificates NRow.len a (by decide)
    (tests F d a.good a.lengths a.spare)

theorem reduction {ys : List Sheet}
    (paid : Each (Has 3 []) S8Blue.Data.forest ys)
    (tables : aligned S8Blue.Data.forest ys = true)
    (s : Fixed.suffixes = true) (g : Fixed.gaps = true) : Finite70 :=
  finite_of_runs70 (Cut.certified s)
    (trees70 S8Blue.Data.prices.1 S8Blue.Data.passed paid tables g)

#print axioms finite_of_runs70
#print axioms lower70
#print axioms reduction
end CoverToChains.Concrete.Light
