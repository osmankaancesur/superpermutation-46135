import Clearance

/-! The sparse hint traversal includes every real, positive-credit
    extension, in original word orientation even on the left. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain IntervalBound
open IntervalBound.Traversal

variable {M : Stack} {p m : Path} {x y : R} {b : Bool}

theorem unused (ok : Free NRow.len edge NRow.entries apart (listOf M)
    (orient b (p ++ [x]))) : Avoids M p x := by
  have d := ok.avoid
  rw [List.flatMap_append,List.pairwise_append] at d
  have fromx (a : Vtx 8) (ha : a ∈ x.entries) :
      a ∈ (orient b (p ++ [x])).flatMap NRow.entries :=
    List.mem_flatMap.mpr ⟨x,by cases b <;> simp [orient],ha⟩
  intro y hy a ha v hv
  rcases hy with hp|hM
  · have u := d.1
    cases b with
    | false =>
      simp only [orient,Bool.false_eq_true,if_false,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.pairwise_append] at u
      intro bad
      exact u.2.2 v (List.mem_flatMap.mpr ⟨y,hp,hv⟩) a ha (List.IsRotated.symm bad)
    | true =>
      simp only [orient,if_true,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.flatMap_cons,List.pairwise_append] at u
      exact u.2.2 a ha v (List.mem_flatMap.mpr ⟨y,List.mem_reverse.mpr hp,hv⟩)
  exact d.2.2 a (fromx a ha) v (List.mem_flatMap.mpr ⟨y,hM,hv⟩)

theorem edge_at (join : Join edge b m (orient b (p ++ [x]))) (prev : border b m p = some y) :
    (if b then edge x y else edge y x) = 3 := by
  cases b with
  | false =>
    change ∀ j ∈ seams edge (m ++ (p ++ [x])), j = 3 at join
    change (m++p).getLast? = some y at prev
    obtain ⟨l,h⟩ := List.getLast?_eq_some_iff.mp prev
    rw [← List.append_assoc,h,List.append_assoc] at join
    exact drop_links edge (l:=l) (r:=[y,x]) join _ (by simp [seams])
  | true =>
    simp only [Join,orient,if_true,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.append_assoc] at join
    change (p.reverse++m).head? = some y at prev
    obtain ⟨l,h⟩ := List.head?_eq_some_iff.mp prev
    rw [h] at join
    exact links_init edge (l:=[x,y]) (r:=l) join _ (by simp [seams])

theorem previous (mem : m ∈ listOf M) (prev : border b m p = some y) :
    y ∈ p ∨ y ∈ (listOf M).flatten := by
  have localmem : y ∈ p ∨ y ∈ m := by
    cases b with
    | false =>
      change (m++p).getLast? = some y at prev
      exact Or.symm (List.mem_append.mp (List.mem_of_mem_getLast? prev))
    | true =>
      change (p.reverse++m).head? = some y at prev
      have h := List.mem_append.mp (List.mem_of_mem_head? prev)
      exact h.imp_left List.mem_reverse.mp
  exact localmem.imp_right fun h => List.mem_flatten.mpr ⟨m,mem,h⟩

theorem port_ok (mem : m ∈ listOf M) (prev : border b m p = some y)
    (link : Join edge b m (orient b (p ++ [x]))) (free : Avoids M p x)
    (pos : 1 ≤ x.len) (last : 1 ≤ y.len) :
    ∃ k < 5, port b (vertexCode (far b y)) k = vertexCode (close b x) := by
  have no := free y (previous mem prev)
  have w := edge_at link prev
  cases b with
  | true =>
    exact backward_mem (x:=x) (y:=y) w (no _ (x.lastEntry_mem pos) _ (y.entry_mem last))
  | false =>
    apply forward_mem (x:=y) (y:=x) w
    intro bad
    exact no _ (x.entry_mem pos) _ (y.lastEntry_mem last) (List.IsRotated.symm bad)

noncomputable def ready (b : Bool) (p : Path) (x : R) (z : Nat) : State :=
  ⟨vertexCode (far b x),Cut.store p,z⟩

theorem make_eq (b : Bool) (p : Path) (x : R) (size : 1 ≤ x.len ∧ x.len ≤ 7) (z : Nat) :
    make b (Cut.store p) (vertexCode (close b x)) x.len z = ready b (p++[x]) x z := by
  unfold make ready
  rw [shift_ok _ _ size,Cut.store_snoc]
  cases b <;> rfl

theorem moves_cover {e : Context} (read : Read e.marks) (sz : Cut.Sizes p)
    (mem : m ∈ listOf e.marks) (prev : border e.back m p = some y)
    (last : 1 ≤ y.len) (hx : x ∈ arms NRow.len edge NRow.entries apart pool
      (listOf e.marks) m e.back p)
    {z : Nat} (pos : 0 < (z:Int) + scoreAt NRow.len e.a e.b x) (hint : Nat) :
    1 ≤ x.len ∧ x.len ≤ 7 ∧
    ready e.back (p++[x]) x (z+e.a-e.b*(7-x.len)) ∈ moves e (ready e.back p y z) hint := by
  classical
  unfold arms at hx
  obtain ⟨fr,join⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have size := fr.clean.lengths x (by cases h : e.back <;> simp [orient])
  have av := unused fr
  obtain ⟨k,le,eq⟩ := port_ok mem prev join av size.1 last
  refine ⟨size.1,size.2,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr le,?_⟩⟩
  dsimp only [ready]
  rw [eq]
  have n := room_ok read sz size.2 av (hint >>> (24*k))
  refine List.mem_filterMap.mpr ⟨x.len-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel size.1]
  have live : z+e.a-e.b*(7-x.len) ≠ 0 := by
    unfold scoreAt at pos
    rw [← Int.natCast_mul] at pos
    omega
  simp only [live,if_false,make_eq _ _ _ size]
  rfl

#print axioms unused
#print axioms edge_at
#print axioms moves_cover
end CoverToChains.Concrete.W
