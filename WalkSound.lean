import WalkMoves

/-! A successful endpoint ledger entails the actual bound on every
    positive-credit arm, for arbitrary fuel. No search result is assumed. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain IntervalBound
open IntervalBound.Traversal

variable {e : Context} {s : Source} {u : Nat} {m p : Path} {y : R} {z : Nat}

theorem bounded {t : State} (h : Safe e t) : t.z ≤ e.G := by
  cases h with | step _ _ b _ => exact b

theorem walk_ok (read : Read e.marks) (mem : m ∈ listOf e.marks) (n : Nat)
    (sz : Cut.Sizes p) (prev : border e.back m p = some y) (last : 1 ≤ y.len)
    (safe : Safe e (ready e.back p y z)) :
    cap (arms NRow.len edge NRow.entries apart pool (listOf e.marks) m e.back)
      (scoreAt NRow.len e.a e.b) e.G none n p z = true := by
  induction n generalizing p y z with
  | zero => rfl
  | succ n ih =>
    rw [cap,List.all_eq_true]
    intro x hx
    dsimp only
    simp only [Option.any_none,Bool.false_eq_true,or_false]
    split
    · rfl
    · rename_i pos
      cases safe with
      | step _ hint _ kids =>
        obtain ⟨lo,hi,mem'⟩ := moves_cover read sz mem prev last hx
          (z:=z) (by omega) hint
        have next := kids _ mem'
        have le := bounded next
        dsimp only [ready] at le
        have eq : (z:Int) + scoreAt NRow.len e.a e.b x =
            ((z+e.a-e.b*(7-x.len) : Nat) : Int) := by
          unfold scoreAt at pos ⊢
          rw [← Int.natCast_mul] at pos ⊢
          omega
        rw [eq,Bool.and_eq_true]
        refine ⟨decide_eq_true (by omega),ih ?_ (Indexed.boundary _ _ _ _) lo next⟩
        intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact sz v h
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨lo,hi⟩

theorem initial (read : Read e.marks) (good : Proper e.marks) (mem : s ∈ e.marks) (u : Nat) :
    ∃ y, border e.back (decode s) [] = some y ∧ 1 ≤ y.len ∧
      origin e s u = ready e.back [] y (e.G-u) := by
  obtain ⟨len,rows⟩ := read _ mem
  obtain ⟨ne,sz⟩ := good _ mem
  have nonzero := List.length_pos_iff.mpr ne
  unfold origin ready
  cases h : e.back with
  | true =>
    refine ⟨(decode s)[0],?_,(sz _ (List.getElem_mem nonzero)).1,?_⟩
    · simp [border,List.head?_eq_getElem?,List.getElem?_eq_getElem nonzero]
    · simp only [if_true,(rows 0 nonzero).1]; rfl
  | false =>
    have i : (decode s).length-1 < (decode s).length := by omega
    let v := (decode s)[(decode s).length-1]
    have bounds : 1 ≤ v.len ∧ v.len ≤ 7 := sz _ (List.getElem_mem i)
    refine ⟨v,?_,bounds.1,?_⟩
    · simp [border,List.getLast?_eq_getElem?,List.getElem?_eq_getElem i,v]
    · obtain ⟨code,width⟩ := rows _ i
      change v.len = lengthAt s.code ((decode s).length-1) at width
      simp only [Bool.false_eq_true,if_false,← len,code,← width]
      rw [turn_ok _ (show v.len-1 ≤ 7 by omega)]
      rfl

def Claim (e : Context) (m : Path) (f : Int) : Prop :=
  0 ≤ f ∧ (f = (e.G:Int) ∨
    cap (arms NRow.len edge NRow.entries apart pool (listOf e.marks) m e.back)
    (scoreAt NRow.len e.a e.b) e.G none 40320 [] (e.G-f) = true)

theorem side_ok (read : Read e.marks) (good : Proper e.marks)
    (mem : s ∈ e.marks) (h : Side e s u) : Claim e (decode s) u := by
  refine ⟨by omega,?_⟩
  obtain ⟨le,eq|safe⟩ := h
  · left; omega
  right
  obtain ⟨y,prev,last,eq⟩ := initial read good mem u
  rw [eq] at safe
  rw [← Int.natCast_sub le]
  exact walk_ok read (List.mem_map_of_mem (f:=decode) mem) _ (by simp [Cut.Sizes]) prev last safe

#print axioms walk_ok
#print axioms initial
#print axioms side_ok
end CoverToChains.Concrete.W
