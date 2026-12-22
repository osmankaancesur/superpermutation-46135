import WalkSound
import LayerTail
import TailCut

/-! Refine the cover of the depth-40 jobs. A closed positive-score
    subtree proves the relevant visit for arbitrary fuel and output list.
    This implication never trusts a bounded preliminary traversal. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal

theorem step_right {M : Stack} {p : Path} {x y : R} {a b G z : Nat}
    (read : Read M) (sz : Cut.Sizes p) (prev : p.getLast? = some y)
    (fr : Free NRow.len edge NRow.entries apart (listOf M) (p++[x]))
    (pos : 0 < z + a - b*(7-x.len)) (hint : Nat) :
    ready false (p++[x]) x (z+a-b*(7-x.len)) ∈
      moves ⟨a,b,G,false,M⟩ (ready false p y z) hint := by
  have size := fr.clean.lengths x (by simp)
  have av : Avoids M p x := unused (b:=false) fr
  have ym := List.mem_of_mem_getLast? prev
  have link : edge y x = 3 := edge_at (b:=false) (p:=p) (m:=[]) (x:=x) (y:=y)
    (by simpa [Join,orient] using fr.clean.links)
    (by simpa [border] using prev)
  have apart' : apart y.lastEntry x.entry := by
    intro bad
    exact av y (.inl ym) _ (x.entry_mem size.1) _ (y.lastEntry_mem (sz _ ym).1)
      (List.IsRotated.symm bad)
  obtain ⟨k,le,eq⟩ := forward_mem (x:=y) (y:=x) link apart'
  refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr le,?_⟩
  have eq' : port false (vertexCode (far false y)) k = vertexCode (close false x) := eq
  dsimp only [ready]
  rw [eq']
  have n := room_ok (e:=⟨a,b,G,false,M⟩) read sz size.2 av (hint >>> (24*k))
  dsimp only at n
  refine List.mem_filterMap.mpr ⟨x.len-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel size.1]
  simp only [Nat.ne_of_gt pos,if_false,make_eq _ _ _ size]
  rfl
end CoverToChains.Concrete.W

namespace CoverToChains.Concrete.Cut
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal Cut40 Cut40.Tail
open W (vertexCode)

theorem restart {p : Path} {y : R} {z m : Nat} (prev : p.getLast? = some y)
    (sz : Sizes p) (hz : z ≤ 71) (hm : m ≤ 71) :
    Tail.initial (state (store p) z m) = W.ready false p y z := by
  obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp prev
  have size := sz y (by simp)
  obtain ⟨a,b,_⟩ := unpack_state (store (l++[y])) (by omega : z < 256) (by omega : m < 256)
  obtain ⟨w,r,_⟩ := read_snoc (p:=l) size.2
  have id : store (l++[y]) / 16 % wbase = vertexCode y.entry := by
    rw [vertexCode,← r,Cut40.word,W.truncated]
    rfl
  unfold Tail.initial W.ready
  rw [a,b]
  dsimp only
  rw [w,id]
  exact congrArg (fun v => State.mk v (store (l++[y])) z) (W.shift_ok false y size)

theorem closed {p : Path} {y : R} {z : Nat} {roots : Marks} (k : Nat) (m : Int)
    (prev : p.getLast? = some y) (sz : Sizes p) (safe : Safe env (W.ready false p y z)) :
    visit choices (rowScore NRow.len) 72 (listed roots) k p z m = true := by
  induction k generalizing p y z m with
  | zero => rfl
  | succ k ih =>
    rw [visit,List.all_eq_true]
    intro x hx
    dsimp only
    by_cases skip : (z:Int) + rowScore NRow.len x ≤ 0
    · simp [skip]
    classical
    have cl := (of_decide_eq_true (List.mem_filter.mp hx).2).1
    have fr : Free NRow.len edge NRow.entries apart (W.listOf []) (p++[x]) :=
      ⟨cl,by simpa [W.listOf] using cl.disjoint,by simpa [W.listOf] using cl.spare⟩
    let v := z + 5 - 11 * (7 - x.len)
    have e : (v : Int) = (z : Int) + rowScore NRow.len x := by
      dsimp [v,rowScore] at *
      omega
    cases safe with
    | step _ hint _ kids =>
      have next : Safe env (W.ready false (p++[x]) x v) :=
        kids _ (W.step_right (a:=5) (b:=11) (G:=71) (z:=z) (M:=[])
          (by simp [W.Read]) sz prev fr (show 0 < v by omega) hint)
      have limit : v ≤ 71 := W.bounded next
      rw [if_neg skip,if_pos (show (z:Int)+rowScore NRow.len x < 72 by omega),← e]
      exact ih _ (by simp) cl.lengths next

theorem trimmed {roots : Marks} {src dst : List Nat}
    (l : Levels 39 [beginState] src) (h : Thin src dst)
    (runs : dst.all (runOne roots) = true) : RootRun roots := by
  apply start
  apply reduce (d:=1) (k:=729) (by decide) l
  intro p plen sz z m hz hm mem
  rcases h.cover _ mem with kept|safe
  · exact ready_of_runs runs p plen sz z m hz hm kept
  have ne : p ≠ [] := by intro e; simp [e] at plen
  have prev : p.getLast? = some (p.getLast ne) :=
    List.getLast?_eq_some_iff.mpr ⟨p.dropLast,(List.dropLast_append_getLast ne).symm⟩
  rw [restart prev sz hz hm] at safe
  exact closed _ _ prev sz safe

#print axioms W.step_right
#print axioms restart
#print axioms closed
#print axioms trimmed
end CoverToChains.Concrete.Cut
