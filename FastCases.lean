import FastTable
import Sheets

/-! Pure numerical inputs to the two large checks. The proof relating
    the supplied entries to the paths is independent of these tests. -/
namespace Replay8
open S8Blue S8Blue.Words

def rowTags (c t : Nat) :=
  (List.range (rowCount c)).map fun j =>
    tag (atRow t j) (7 - ((instructions c >>> (6*j)) % 8))

def pathTags : Spec → Sheet → List Nat
  | .node c _,.node t _ => rowTags c t

def initialPaths (xs : List Spec) (ys : List Sheet) : Allowed :=
  List.zipWith pathTags xs ys

def tree : Nat → Board → Allowed → Spec → Sheet → Bool
  | 0,_,_,_,_ => false
  | n+1,b,M,.node c kids,.node t sheets =>
    let L := rowTags c t :: M
    gaps b (scale c) (coef c) (capG c) L (initialPaths kids sheets) &&
      both (tree n b L) kids sheets

def forestPart (ws : List Nat) (xs : List Spec) (ys : List Sheet) : Bool :=
  let b := board ws
  both (tree 3 b []) xs ys

def rootPart (ws : List Nat) (m : Menu) (xs : List Spec) (ys : List Sheet)
    (qs : List Nat) : Bool :=
  let b := board ws
  let u := initialPaths xs ys
  qs.all (job b m u)

#print axioms initialPaths
#print axioms forestPart
#print axioms rootPart
end Replay8
