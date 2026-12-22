import Routes
namespace IntervalBound.Traversal
variable {α β : Type}

theorem marks_sub (t : Tape α) : t.marks.flatten.Sublist t.word := by
  induction t with
  | endGap => simp [Tape.marks]
  | pin g m t ih =>
    simp only [Tape.marks,Tape.word,List.flatten_cons,List.append_assoc]
    exact (ih.append_left m).trans (List.sublist_append_right g _)

theorem all_marks_sub (U : List (Tape α)) :
    (U.flatMap Tape.marks).flatten.Sublist (U.map Tape.word).flatten := by
  induction U with
  | nil => simp
  | cons t u ih =>
    simp only [List.flatMap_cons,List.flatten_append,List.map_cons,List.flatten_cons]
    exact (marks_sub t).append ih

variable (width : α → Nat) (edge : α → α → Nat) (entries : α → List β) (apart : β → β → Prop)

structure Domain (F : List (List α)) (fuel : Nat) : Prop where
  disjoint : (F.flatten.flatMap entries).Pairwise apart
  adm : Legal width edge F
  bound : F.flatten.length ≤ fuel
  sym : ∀ {x y}, apart x y → apart y x

/-- A finite, family-independent test for an extra interval. -/
structure Free (M : List (List α)) (y : List α) : Prop where
  clean : Clean width edge entries apart y
  avoid : ((y ++ M.flatten).flatMap entries).Pairwise apart
  spare : holes width (y ++ M.flatten) ≤ 343

variable {F M : List (List α)} {U : List (Tape α)} {fuel : Nat}

theorem same_sum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem drop_links {l r : List α} (h : ∀ i ∈ seams edge (l ++ r), i = 3) :
    ∀ i ∈ seams edge r, i = 3 := by
  induction l with
  | nil => exact h
  | cons x xs ih => exact ih (links_tail edge h)

theorem placed (dom : Domain width edge entries apart F fuel)
    (place : Place F M) :
    (M.flatten.flatMap entries).Pairwise apart ∧ holes width M.flatten ≤ 343 := by
  obtain ⟨u,rfl,h⟩ := place
  have sub := all_marks_sub u
  have p := h.flatten
  have p' := (p.map entries).flatten
  rw [← List.flatMap_def,← List.flatMap_def] at p'
  refine ⟨(p'.pairwise_iff dom.sym).mp (preserve_pairwise entries sub dom.disjoint), ?_⟩
  have h' := Nat.le_trans (fewer_holes width sub) dom.adm.spare
  unfold holes at *
  rw [← same_sum (p.map (fun x => 7 - width x))]
  exact h'

theorem gap_piece (t : Tape α) {g : List α} (h : g ∈ t.gaps) :
    ∃ a b, t.word = a ++ g ++ b := by
  induction t with
  | endGap w =>
    simp [Tape.gaps] at h
    exact ⟨[],[],by simp [Tape.word,h]⟩
  | pin w m t ih =>
    rw [Tape.gaps] at h
    rcases List.mem_cons.mp h with e|e
    · exact ⟨[],m ++ t.word,by simp [Tape.word,e]⟩
    obtain ⟨l,r,k⟩ := ih e
    exact ⟨w ++ m ++ l,r,by simp [Tape.word,k]⟩

theorem gap_free (dom : Domain width edge entries apart F fuel)
    (eq : U.map Tape.word = F) (perm : (U.flatMap Tape.marks).Perm M)
    {l y r : List α} (h : l ++ y ++ r ∈ U.flatMap Tape.gaps) :
    Free width edge entries apart M y ∧ y.length ≤ fuel := by
  have pp := placed _ _ _ _ dom (more_places U eq perm h)
  obtain ⟨t,ht,hg⟩ := List.mem_flatMap.mp h
  obtain ⟨a,b,e⟩ := gap_piece t hg
  have mem : t.word ∈ F := eq ▸ List.mem_map_of_mem ht
  have cl := clean_member _ _ _ _ dom.disjoint dom.adm mem
  rw [e] at cl
  have c := clean_interval _ _ _ _ (clean_interval _ _ _ _ cl)
  have len := Nat.le_trans (List.sublist_flatten_of_mem mem).length_le dom.bound
  rw [e] at len
  simp only [List.length_append] at len
  exact ⟨⟨c,pp.1,pp.2⟩,by omega⟩

/-- A join to a mark on the left or right. On the left, the traversal
    reads the gap in reverse order, but links use the original edge. -/
def Join (back : Bool) (m y : List α) : Prop :=
  ∀ t ∈ seams edge (if back then y ++ m else m ++ y), t = 3

def orient (back : Bool) (y : List α) := if back then y.reverse else y

theorem front_piece (t : Tape α) : ∃ b, t.word = t.front ++ b := by
  cases t with
  | endGap => exact ⟨[],by simp [Tape.word,Tape.front]⟩
  | pin g m t => exact ⟨m ++ t.word,by simp [Tape.word,Tape.front]⟩

theorem both_of_joins (s : α → Int) (left right : List α → Int)
    (nr : ∀ m ∈ M, 0 ≤ right m)
    (t : Tape α) (links : ∀ i ∈ seams edge t.word, i = 3)
    (marks : ∀ m ∈ t.marks, m ∈ M)
    (ok : ∀ m ∈ M, ∀ y ∈ t.gaps, ∀ back : Bool, Join edge back m y →
      val s y ≤ if back then left m else right m) :
    t.Both s left right := by
  induction t with
  | endGap => trivial
  | pin g m t ih =>
    have mem := marks m (by simp [Tape.marks])
    rw [Tape.word] at links
    obtain ⟨b,h⟩ := front_piece t
    have l : Join edge true m g := links_init edge links
    have after : ∀ i ∈ seams edge (m ++ t.word), i = 3 := by
      rw [List.append_assoc] at links
      exact drop_links edge links
    have r : Join edge false m t.front := by
      rw [h,← List.append_assoc] at after
      exact links_init edge after
    have fm : t.front ∈ t.gaps := by cases t <;> simp [Tape.front,Tape.gaps]
    refine ⟨ok m mem g (by simp [Tape.gaps]) true l,
      ok m mem _ (by simp [Tape.gaps,fm]) false r,nr m mem,ih ?_ ?_ ?_⟩
    · exact drop_links edge after
    · exact fun x hx => marks x (by simp [Tape.marks,hx])
    · exact fun x hx y hy => ok x hx y (by simp [Tape.gaps,hy])

#print axioms gap_free
#print axioms both_of_joins
end IntervalBound.Traversal
