import Concrete
import Std.Data.HashSet.Lemmas

/-! A one-way refinement is enough. We never discard a legal extension
    because two different words happen to have the same hash. -/
namespace CoverToChains.Concrete
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

def cycle (v : Vtx 8) := v.val.rotate (v.val.idxOf 1)

theorem cycle_safe {u v : Vtx 8} (d : apart u v) : cycle u ≠ cycle v := by
  intro e
  apply d
  have au : u.val ~r cycle u := ⟨_,rfl⟩
  have av : v.val ~r cycle v := ⟨_,rfl⟩
  rw [e] at au
  exact au.trans av.symm

abbrev Cache := Std.HashSet (List ℕ)
def build (L : List R) : Cache :=
  Std.HashSet.ofList ((L.flatMap enter).map cycle)

def untouched (c : Cache) (x : R) :=
  (enter x).all fun u => !(c.contains (cycle u))

theorem free_key {L : List R} {x : R} (avoid : ∀ u ∈ x.entries,
    ∀ v ∈ L.flatMap NRow.entries, apart u v) : untouched (build L) x = true := by
  rw [untouched,enter_eq,List.all_eq_true]
  intro u hu
  simp only [build,enter_eq,Std.HashSet.contains_ofList,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro mem
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
  exact cycle_safe (avoid u hu v hv) eq.symm

def extend (M : Cache) (p : List R) : List R :=
  let seen := build p
  (after p).filter fun x => untouched M x && untouched seen x

theorem extend_ok {M : List (List R)} {p : List R} {x : R}
    (fr : Free NRow.len edge NRow.entries apart M (p ++ [x])) :
    x ∈ extend (build M.flatten) p := by
  have h := fr.avoid
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.pairwise_append] at h
  refine List.mem_filter.mpr ⟨after_all fr.clean,Eq.mpr (Bool.and_eq_true _ _) ⟨?_,?_⟩⟩
  · exact free_key fun u hu v hv => h.2.2 u (List.mem_append_right _ hu) v hv
  · exact free_key fun u hu v hv e => h.1.2.2 v hv u hu e.symm

theorem extend_all (M : List (List R)) (p : List R) (x : R)
    (hx : x ∈ options NRow.len edge NRow.entries apart pool M p) :
    x ∈ extend (build M.flatten) p := by
  classical
  unfold options at hx
  exact extend_ok (of_decide_eq_true (List.mem_filter.mp hx).2)

/-- Test only the seam introduced at the next arm step. -/
def border (back : Bool) (m p : List R) : Option R :=
  if back then (p.reverse ++ m).head? else (m ++ p).getLast?

def pair (back : Bool) (adj : Option R) (x : R) :=
  match adj with
  | none => true
  | some v => if back then links [x,v] else links [v,x]

theorem pair_ok {back : Bool} {m p : List R} {x : R}
    (join : Join edge back m (orient back (p ++ [x]))) :
    pair back (border back m p) x = true := by
  cases back with
  | false =>
    change ∀ t ∈ seams edge (m ++ (p ++ [x])), t = 3 at join
    rw [← List.append_assoc] at join
    simp only [border,Bool.false_eq_true,if_false]
    cases e : (m ++ p).getLast? with
    | none => rfl
    | some v =>
      obtain ⟨l,h⟩ := List.getLast?_eq_some_iff.mp e
      rw [h,List.append_assoc] at join
      exact links_ok (drop_links edge (l := l) join)
  | true =>
    simp only [Join,orient,if_true,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.append_assoc] at join
    simp only [border,if_true]
    cases e : (p.reverse ++ m).head? with
    | none => rfl
    | some v =>
      obtain ⟨l,h⟩ := List.head?_eq_some_iff.mp e
      rw [h] at join
      exact links_ok (links_init edge (l := [x,v]) (r := l) join)

def armFrom (occupied : Cache) (m : List R) (back : Bool) (p : List R) : List R :=
  let adj := border back m p
  let seen := build p
  rowPool.filter fun x => pair back adj x && untouched occupied x && untouched seen x

theorem armFrom_all (M : List (List R)) (m : List R) (back : Bool)
    (p : List R) (x : R)
    (hx : x ∈ arms NRow.len edge NRow.entries apart pool M m back p) :
    x ∈ armFrom (build M.flatten) m back p := by
  classical
  unfold arms at hx
  obtain ⟨fr,join⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have len := fr.clean.lengths x (by cases back <;> simp [orient])
  have h := fr.avoid
  refine List.mem_filter.mpr ⟨rowPool_all len, Eq.mpr (Bool.and_eq_true _ _)
    ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨pair_ok join,?_⟩,?_⟩⟩
  · apply free_key
    rw [List.flatMap_append,List.pairwise_append] at h
    intro u hu v hv
    apply h.2.2 u _ v hv
    exact List.mem_flatMap.mpr ⟨x,by cases back <;> simp [orient],hu⟩
  · apply free_key
    cases back with
    | false =>
      simp only [orient,Bool.false_eq_true,if_false,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.pairwise_append] at h
      exact fun u hu v hv e => h.1.2.2 v hv u hu e.symm
    | true =>
      simp only [orient,if_true,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.flatMap_append,List.flatMap_cons,
        List.pairwise_append] at h
      intro u hu v hv
      obtain ⟨y,hy,vv⟩ := List.mem_flatMap.mp hv
      exact h.2.2 u hu v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨y,List.mem_reverse.mpr hy,vv⟩))

#print axioms cycle_safe
#print axioms extend_all
#print axioms armFrom_all
end CoverToChains.Concrete
