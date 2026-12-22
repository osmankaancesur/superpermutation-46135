import Located
import GapOnly
import Fixed
import NodeData

/-! Two mathematical coverage propositions for a literal list of jobs
    and a literal forest. Neither mentions evaluation of a program. -/
namespace CoverToChains.Concrete.One
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal
open S8Blue CoverToChains.Concrete.Blue Cut40.Tail

def Roots (jobs : List Nat) : Prop :=
  ∀ (x : R) (t : Path), Anchor x → x.len = 7 →
    Clean NRow.len edge NRow.entries apart (x::t) →
    FirstHit 72 ((x::t).map (rowScore NRow.len)) →
    Cut.Begins jobs (x::t) → x::t ∈ Fixed.roots

def CoverGaps : Prop := ∀ t ∈ S8Blue.Data.forest, Gaps 3 [] t

def PaidEnds : Prop := ∀ t ∈ S8Blue.Data.forest, AllEnds 3 [] t

theorem from_roots {jobs : List Nat} (sub : Thin Cut40.Data.depth40 jobs)
    (scan : Roots jobs) {x : R} {t : Path} (first : Anchor x) (full : x.len = 7)
    (cl : Clean NRow.len edge NRow.entries apart (x::t))
    (hit : FirstHit 72 ((x::t).map (rowScore NRow.len))) : x::t ∈ Fixed.roots := by
  have route := root_route _ _ _ _ choices_cover first full cl
  exact scan x t first full cl hit (Cut.located sub route hit)

theorem from_tree (pay : PaidEnds) (gaps : CoverGaps)
    {F : Marks} (d : (rowsEntries F.flatten).Pairwise apart) (a : Legal NRow.len edge F)
    {y : Path} (mem : y ∈ Fixed.roots) : Certified NRow.len F 70 [y] := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  have dom := domain_of d a
  rw [Hunter.ProofsRecursion.card_Vtx,show Nat.factorial 8 = 40320 by decide] at dom
  exact tree dom (List.all_eq_true.mp S8Blue.Data.prices.1 _ ht)
    (List.all_eq_true.mp S8Blue.Data.shaped _ ht) (gaps t ht) (pay t ht)

/-- Normalization, use of a covered gap tree, and transport back to the
    original family. This is the quota-70 version of the finite check. -/
theorem all_roots {jobs : List Nat} (sub : Thin Cut40.Data.depth40 jobs)
    (pay : PaidEnds) (scan : Roots jobs) (gaps : CoverGaps)
    (F : Marks) (d : (rowsEntries F.flatten).Pairwise apart)
    (good : Simple edge F) (lengths : ∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 7)
    (spare : holes NRow.len F.flatten ≤ 343) : AllRoots NRow.len F 70 := by
  intro L hL l y r e hit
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
  have mem : Y ∈ Fixed.roots := from_roots sub scan anchor w ck hy
  have cert := from_tree pay gaps dk ak mem
  obtain ⟨undo,fg,gf⟩ := undo_rename g
  have original := Transport.back (renameRow g) undo fg gf NRow.len (fun _ => rfl) (F := F) cert
  simpa only [List.map_cons,List.map_nil,show Y.map undo = x::t from
    Transport.undo (renameRow g) undo gf (x::t)] using original

#print axioms from_roots
#print axioms from_tree
#print axioms all_roots
end CoverToChains.Concrete.One
