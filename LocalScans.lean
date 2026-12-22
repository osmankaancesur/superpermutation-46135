import TapeDomain
namespace IntervalBound.Traversal
variable {α β : Type} (width : α → Nat) (edge : α → α → Nat)
  (entries : α → List β) (apart : β → β → Prop)
  (pool : List α)
variable {M : List (List α)} {y : List α}

theorem free_part {l r : List α} (fr : Free width edge entries apart M (l ++ y ++ r)) :
    Free width edge entries apart M y := by
  have sub := ((List.sublist_append_right l y).trans (List.sublist_append_left _ r)).append_right M.flatten
  exact ⟨clean_interval _ _ _ _ fr.clean,preserve_pairwise entries sub fr.avoid,
    Nat.le_trans (fewer_holes width sub) fr.spare⟩

def poolOK : Prop := ∀ x, 1 ≤ width x → width x ≤ 7 → x ∈ pool

noncomputable def options (M : List (List α)) (p : List α) : List α := by
  classical
  exact pool.filter fun x => decide (Free width edge entries apart M (p ++ [x]))

noncomputable def arms (M : List (List α)) (m : List α) (back : Bool) (p : List α) :
    List α := by
  classical
  exact pool.filter fun x =>
    let w := orient back (p ++ [x])
    decide (Free width edge entries apart M w ∧ Join edge back m w)

theorem free_route (full : poolOK width pool) (fr : Free width edge entries apart M y) :
    Route (options width edge entries apart pool M) [] y := by
  classical
  intro l x r e
  subst y
  have h := fr.clean.lengths x (by simp)
  rw [List.nil_append,options,List.mem_filter]
  refine ⟨full x h.1 h.2,decide_eq_true ?_⟩
  apply free_part _ _ _ _ (l := []) (r := r)
  simpa using fr

theorem arm_route (full : poolOK width pool) (fr : Free width edge entries apart M y)
    {m : List α} {back : Bool} (join : Join edge back m y) :
    Route (arms width edge entries apart pool M m back) [] (orient back y) := by
  classical
  intro l x r e
  have hx : x ∈ y := by
    have h : x ∈ orient back y := by rw [e]; simp
    cases back <;> simpa [orient] using h
  have h := fr.clean.lengths x hx
  rw [List.nil_append,arms,List.mem_filter]
  refine ⟨full x h.1 h.2,decide_eq_true ?_⟩
  cases back with
  | false =>
    change y = _ at e
    subst y
    constructor
    · apply free_part _ _ _ _ (l := []) (r := r)
      simpa [orient] using fr
    · apply links_init edge (r := r)
      simpa [orient,Join] using join
  | true =>
    change y.reverse = _ at e
    have h' := List.reverse_eq_iff.mp e
    subst y
    constructor
    · apply free_part _ _ _ _ (l := r.reverse) (r := [])
      simpa [orient] using fr
    · apply drop_links edge (l := r.reverse)
      simpa [orient,Join] using join

variable {F : List (List α)} {fuel : Nat} {U : List (Tape α)}
theorem ends_ok (full : poolOK width pool) (dom : Domain width edge entries apart F fuel)
    (eq : U.map Tape.word = F) (perm : (U.flatMap Tape.marks).Perm M)
    (s : α → Int) (G : Int) (left right : List α → Int)
    (tests : ∀ m ∈ M, ∀ back : Bool, let u := if back then left m else right m
      0 ≤ u ∧ (u = G ∨ cap (arms width edge entries apart pool M m back)
        s G none fuel [] (G-u) = true))
    (under : Under U s G) (t : Tape α) (ht : t ∈ U) :
    t.Both s left right := by
  have mem : t.word ∈ F := eq ▸ List.mem_map_of_mem ht
  apply both_of_joins edge s left right (M := M) (fun m hm => (tests m hm false).1)
    t (dom.adm.good t.word mem).2
  · exact fun m hm => perm.subset (List.mem_flatMap.mpr ⟨t,ht,hm⟩)
  intro m hm y hy back join
  have hg : y ∈ U.flatMap Tape.gaps := List.mem_flatMap.mpr ⟨t,ht,hy⟩
  obtain ⟨fr,len⟩ := gap_free _ _ _ _ dom eq perm (l := []) (y := y) (r := []) (by simpa using hg)
  obtain ⟨hu,skip|test⟩ := tests m hm back
  · rw [skip]; exact observed under t ht y hy
  have route := arm_route _ _ _ _ _ full fr join
  have bound : (orient back y).length ≤ fuel := by cases back <;> simpa [orient] using len
  have same : val s y = val s (orient back y) := by cases back <;> simp [val,orient]
  rw [same]
  apply arm_ok _ _ hu test route bound
  intro a b e
  cases back with
  | false => exact under y hg a b [] (by simpa [orient] using e)
  | true =>
    have h := List.reverse_eq_iff.mp (show y.reverse = a ++ b from e)
    have k := under y hg [] b.reverse a.reverse (by simpa using h)
    simpa [val] using k

#print axioms free_route
#print axioms arm_route
#print axioms ends_ok
end IntervalBound.Traversal
