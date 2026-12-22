import EntryList
import EngineLaw
import Clearance

/-! The dictionary may use hashing, but its stored indices are exact.
    For occupancy it suffices to show that equal in-range numbers refer
    to the same circular order. Omitting a collision can only add work. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound
open W (vertexCode)

theorem nodup : words.Nodup := by
  apply List.Nodup.map (fun _ _ h => W.inject h)
  unfold vertices
  apply List.Nodup.map
  · intro a b h
    exact Subtype.ext (congrArg (fun v : Vtx 8 => v.val) h)
  · exact (List.nodup_permutations _ (idWord_isPermWord 8).1).attach

private theorem fstZip (ws : List Nat) (i : Nat) :
    (ws.zipIdx i).map Prod.fst = ws := by
  induction ws generalizing i <;> simp_all

theorem named {ws : List Nat} {w : Nat} (d : ws.Nodup) (mem : w ∈ ws) :
    (book ws).words[index (book ws) w]? = some w := by
  have e : (ws.zipIdx.map Prod.fst).Nodup := by rw [fstZip]; exact d
  unfold List.Nodup at e
  rw [List.pairwise_map] at e
  have dis : ws.zipIdx.Pairwise (fun a b => (a.1 == b.1) = false) :=
    e.imp (fun ne => by simpa using ne)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have hm : (w,i) ∈ ws.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  have eq : (Std.HashMap.ofList ws.zipIdx)[w]? = some i := Std.HashMap.getElem?_ofList_of_mem (k':=w) (by simp) dis hm
  simp only [book,index,eq,Option.getD_some,List.getElem?_toArray,hi]

theorem numbered {c : Book} {w : Nat} (lt : number c w < 5040) :
    c.words[number c w]? = some (canonical w) := by
  simp only [number] at lt ⊢
  split
  · next h => exact eq_of_beq h
  · next h => rw [if_neg h] at lt; omega

theorem different {c : Book} {v w : Vtx 8} (dis : apart v w)
    (lt : number c (vertexCode v) < 5040) :
    number c (vertexCode v) ≠ number c (vertexCode w) := by
  intro eq
  have x := numbered lt
  rw [eq] at x lt
  have same := Option.some.inj (x.symm.trans (numbered lt))
  let i := pivot (vertexCode v)
  let j := pivot (vertexCode w)
  have hi : i ≤ 8 := Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))
  have hj : j ≤ 8 := Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))
  change rotate _ i = rotate _ j at same
  rw [W.rotate_ok v hi, W.rotate_ok w hj] at same
  have r : (⟨v.val.rotate i,isPermWord_rotate v.property i⟩ : Vtx 8) =
      ⟨w.val.rotate j,isPermWord_rotate w.property j⟩ := W.inject same
  apply dis
  have a : v.val ~r v.val.rotate i := ⟨i,rfl⟩
  have b : w.val ~r w.val.rotate j := ⟨j,rfl⟩
  have e : v.val.rotate i = w.val.rotate j := congrArg Subtype.val r
  rw [e] at a
  exact a.trans b.symm

def encode (x : R) := tag (vertexCode x.entry) x.len
def cell (b : Board) (x : R) := make b.d b.c (vertexCode x.entry) x.len
noncomputable def location (b : Board) (y : R) := index b.d (vertexCode y.lastEntry)

theorem dest_eq {x : R} {b : Board} (size : x.len ≤ 7) :
    (cell b x).dest = location b x := by
  change index b.d (turn (vertexCode x.entry) (x.len-1)) = _
  rw [W.turn_ok x.entry (by omega : x.len-1 ≤ 7)]
  rfl

theorem full {x : R} {ws : List Nat} (mem : vertexCode x.entry ∈ ws) (len : x.len = 7) :
    cell (board ws) x ∈ (board ws).full := by
  unfold cell
  rw [len]
  exact List.mem_map_of_mem (f:=fun w => make (board ws).d (board ws).c w 7) mem

theorem at_cell {x y : R} {k : Nat} (hk : k < 5) (size : 1 ≤ x.len ∧ x.len ≤ 7)
    (step : forward (vertexCode y.lastEntry) k = vertexCode x.entry) :
    (board words).table[35*location (board words) y + (7*k+(7-x.len))]? =
      some (cell (board words) x) := by
  let b := board words
  let i := location b y
  let j := 35*i+(7*k+(7-x.len))
  have name : b.d.words[i]? = some (vertexCode y.lastEntry) :=
    named nodup (vocab y.lastEntry)
  have hi : i < b.d.words.size := (Array.getElem?_eq_some_iff.mp name).1
  have hj : j < 35*b.d.words.size := by dsimp only [j]; omega
  change ((Array.range (35*b.d.words.size)).map (assemble b.d b.c))[j]? = some (cell b x)
  rw [Array.getElem?_map,Array.getElem?_eq_getElem (by simpa using hj),Array.getElem_range]
  have slot : j / 35 = i := by dsimp only [j]; omega
  have port : j % 35 / 7 = k := by dsimp only [j]; omega
  have width : 7-j%7 = x.len := by dsimp only [j]; omega
  simp only [Option.map_some,assemble,slot,name,Option.getD_some,port,width,step,cell]

theorem point_mem {b : Board} {x : R} {i : Nat} (sz : x.len ≤ 7)
    (mem : i ∈ points (cell b x)) (lt : i < 5040) :
    ∃ v ∈ x.entries, i = number b.c (vertexCode v) := by
  have ok : ∀ j, i = blockAt b.c (vertexCode x.entry) x.len j →
      ∃ v ∈ x.entries, i = number b.c (vertexCode v) := by
    intro j eq
    unfold blockAt at eq
    split at eq
    · next h =>
      rw [W.turn_ok x.entry (show j ≤ 7 by omega)] at eq
      exact ⟨_,W.blocks h,eq⟩
    · omega
  simp only [points, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h
  · exact ok 0 h
  · exact ok 1 h
  · exact ok 2 h
  · exact ok 3 h
  · exact ok 4 h
  · exact ok 5 h
  · exact ok 6 h

#print axioms named
#print axioms at_cell
#print axioms different
#print axioms point_mem
end CoverToChains.Concrete.Replay
