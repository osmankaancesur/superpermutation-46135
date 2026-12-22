import GuideLaw

/-! Positive-prefix induction. The premise concerning the fast scan
    is needed only at the current credit floor. A hit is above every
    destination floor, which starts the implication back up the path. -/
namespace CoverToChains.Concrete.Replay
open Replay8 SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

abbrev grid := board words
def Recognizes (kids : Marks) (p : Path) (u : Allowed) : Prop :=
  ∀ t : Path, Cut.Sizes t → t.map encode ∈ u → p++t ∈ kids

theorem accepted {kids : Marks} {p : Path} {u : Allowed}
    (h : Recognizes kids p u) (mem : [] ∈ u) : listed kids p = true := by
  have k := h [] (by simp [Cut.Sizes]) mem
  simpa [listed] using k

theorem Recognizes.more {kids : Marks} {p : Path} {u : Allowed} {x : R}
    (h : Recognizes kids p u) (sz : 1 ≤ x.len ∧ x.len ≤ 7) :
    Recognizes kids (p++[x]) (nextAllowed u (encode x)) := by
  intro t s m
  rw [List.append_assoc,List.singleton_append]
  apply h (x::t) _ (mem_next.mp m)
  intro y hy
  rcases List.mem_cons.mp hy with rfl|a
  · exact sz
  · exact s y a

def LegalOptions (M : S8Blue.Walk.Stack) (opts : Path → List R) : Prop :=
  ∀ p, ∀ x ∈ opts p, Free NRow.len edge NRow.entries apart (W.listOf M) (p++[x])

theorem simulate {a b G : Nat} (d : Policy a b G) {M : S8Blue.Walk.Stack}
    {opts : Path → List R} (legal : LegalOptions M opts) {kids : Marks}
    (n : Nat) {p : Path} {y : R} {z low q : Nat} {u : Allowed} {s : ByteArray}
    (sizes : Cut.Sizes p) (last : p.getLast? = some y) (pos : 0 < z)
    (fits : d.fits p q) (track : Occupied grid s ((W.listOf M).flatten++p))
    (accept : Recognizes kids p u)
    (run : d.floor q ≤ z → pass (dfs grid.table d.arcs a b G n
      (location grid y) q u z low s) = true) :
    visit opts (scoreAt NRow.len a b) ((G:Int)+1) (listed kids) n p z low = true := by
  induction n generalizing p y z low q u s with
  | zero => rfl
  | succ n ih =>
    rw [visit,List.all_eq_true]
    intro x hx
    dsimp only
    by_cases skip : (z:Int) + scoreAt NRow.len a b x ≤ 0
    · rw [if_pos skip]
    rw [if_neg skip]
    let v := z+a-b*(7-x.len)
    have eq : (v:Int) = (z:Int)+scoreAt NRow.len a b x := by
      unfold scoreAt at *
      rw [← Int.natCast_mul] at skip ⊢
      dsimp only [v]
      omega
    have live : 0 < v := by omega
    have good := legal p x hx
    have sx := good.clean.lengths x (by simp)
    have no := W.unused (M:=M) (b:=false) (p:=p) (x:=x) good
    obtain ⟨k,move⟩ := link last good
    obtain ⟨e,slot,fit,next⟩ := d.advance fits sizes last move sx no pos live
    have at_x : grid.table[35*location grid y+e.slot]? = some (cell grid x) := by
      rw [slot]
      exact at_cell move.lt sx move.code
    have step (credit : d.floor e.q ≤ v) :=
      dfs_use (run (next credit).1) (next credit).2 at_x (no_collision sx.2 track no)
        (v:=v) rfl live
    have recok := accept.more sx
    rw [← eq]
    split
    · next small =>
      have tr : Occupied grid (write s (cell grid x) 1)
          ((W.listOf M).flatten++(p++[x])) := by
        rw [← List.append_assoc]
        exact add_cell track sx.2
      rw [show min (low:Int) (v:Int) = ((min v low:Nat):Int) by omega]
      apply ih (y:=x) good.clean.lengths (by simp) live fit tr recok
      intro credit
      have sub := (step credit).2 (by omega)
      rw [dest_eq sx.2] at sub
      exact sub
    · next above =>
      split
      · next suffix =>
        have credit := Nat.le_trans (d.ceiling fit) (show G+1 ≤ v by omega)
        exact accepted recok ((step credit).1 (by omega) (by omega))
      · rfl

#print axioms simulate
end CoverToChains.Concrete.Replay
