import Five

/-!
Executable row generators over the same typed vertices as the word
reduction. The classical filters in Normalize and LocalScans are only
used on the specification side of the implications below.
-/
namespace CoverToChains.Concrete
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

instance rowEq : DecidableEq R := fun x y =>
  decidable_of_iff (x.entry = y.entry ∧ x.len = y.len) (by cases x; cases y; simp)

def step (v : Vtx 8) : Vtx 8 :=
  ⟨door (sigmaInv v).val, door_isPermWord (by decide) (sigmaInv v).2⟩

theorem step_eq : step = tau2V := by
  funext v
  apply Subtype.ext
  exact (Hunter.tau_val_of_door (Hunter.door_isPermWord (by decide : 2 ≤ 8)
    (sigmaInv v).2)).symm

def enter (x : R) := (List.range x.len).map fun i => step^[i] x.entry
def leave (x : R) := sigmaInv (step^[x.len - 1] x.entry)
theorem enter_eq : enter = NRow.entries := by funext x; simp [enter,step_eq,NRow.entries]
theorem leave_eq : leave = NRow.exit := by funext x; simp [leave,step_eq,NRow.exit]

/-- Use the permutations of a particular 8-letter word as the vertex list. -/
def vertices : List (Vtx 8) :=
  (idWord 8).permutations.attach.map fun p =>
    ⟨p.val, (idWord_isPermWord 8).perm (List.mem_permutations.mp p.property).symm⟩

theorem vertices_all (v : Vtx 8) : v ∈ vertices := by
  have e : v.val.Perm (idWord 8) := by
    apply (List.perm_ext_iff_of_nodup v.property.1 (idWord_isPermWord 8).1).mpr
    intro i
    rw [← List.mem_toFinset,← List.mem_toFinset, v.property.2, (idWord_isPermWord 8).2]
  exact List.mem_map.mpr ⟨⟨v.val,List.mem_permutations.mpr e⟩, List.mem_attach _ _,rfl⟩

def atEntry (v : Vtx 8) : List R := (List.range 7).map fun i => ⟨v,i+1⟩
theorem atEntry_all {y : R} (h : 1 ≤ y.len ∧ y.len ≤ 7) : y ∈ atEntry y.entry := by
  exact List.mem_map.mpr ⟨y.len-1,List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel h.1]⟩

def rowPool := vertices.flatMap atEntry
theorem rowPool_all {y : R} (h : 1 ≤ y.len ∧ y.len ≤ 7) : y ∈ rowPool :=
  List.mem_flatMap.mpr ⟨_, vertices_all y.entry, atEntry_all h⟩

def asVertex (w : List ℕ) : Option (Vtx 8) :=
  if h : w.Nodup ∧ w.toFinset = Finset.Icc 1 8 then some ⟨w,h⟩ else none

theorem asVertex_val (v : Vtx 8) : asVertex v.val = some v := by
  unfold asVertex
  exact dif_pos v.property

def after (p : List R) : List R :=
  match p.getLast? with
  | none => rowPool
  | some x => ((completions (leave x).val).filterMap asVertex).flatMap atEntry

theorem after_all {p : List R} {y : R}
    (cl : Clean NRow.len edge NRow.entries apart (p ++ [y])) : y ∈ after p := by
  have h := cl.lengths y (by simp)
  have k := allowed_ok cl
  unfold allowed at k
  unfold after
  cases e : p.getLast? with
  | none => exact rowPool_all h
  | some x =>
    rw [e] at k
    rw [leave_eq]
    exact List.mem_flatMap.mpr ⟨y.entry, List.mem_filterMap.mpr
      ⟨y.entry.val, of_decide_eq_true k, asVertex_val _⟩,atEntry_all h⟩

def separate (p : List R) : Bool :=
  decide ((p.flatMap enter).Pairwise (fun x y => ¬ (x.val ~r y.val)))

theorem separate_ok {p : List R} (d : (p.flatMap NRow.entries).Pairwise apart) :
    separate p = true := by
  rw [separate,enter_eq]
  exact decide_eq_true d

def permitted (p : List R) : Bool :=
  decide (holes NRow.len p ≤ 343) && separate p

def rootNext (p : List R) : List R :=
  if p.isEmpty then [⟨idVtx 8,7⟩] else
    (after p).filter fun x => permitted (p ++ [x])

theorem rootNext_all (p : List R) (x : R) (hx : x ∈ choices p) : x ∈ rootNext p := by
  classical
  unfold choices at hx
  obtain ⟨cl,anchor⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  by_cases emp : p = []
  · have h := anchor emp
    cases x with
    | mk e l =>
      change e = idVtx 8 ∧ l = 7 at h
      simp [rootNext,emp,h]
  simp only [rootNext,List.isEmpty_iff,emp,if_false,List.mem_filter]
  exact ⟨after_all cl,Eq.mpr (Bool.and_eq_true _ _) ⟨decide_eq_true cl.spare,separate_ok cl.disjoint⟩⟩

def gapNext (M : List (List R)) (p : List R) : List R :=
  (after p).filter fun x => permitted (p ++ [x] ++ M.flatten)

theorem gapNext_all (M : List (List R)) (p : List R) (x : R)
    (hx : x ∈ options NRow.len edge NRow.entries apart pool M p) :
    x ∈ gapNext M p := by
  classical
  unfold options at hx
  have fr := of_decide_eq_true (List.mem_filter.mp hx).2
  exact List.mem_filter.mpr ⟨after_all fr.clean, Eq.mpr (Bool.and_eq_true _ _)
    ⟨decide_eq_true fr.spare,separate_ok fr.avoid⟩⟩

/-- A necessary overlap is sufficient for an over-approximation
    in the arm test. The left arm reads the appended path backwards. -/
def links : List R → Bool
  | [] | [_] => true
  | x :: y :: t =>
    decide ((leave x).val.drop 3 = y.entry.val.take 5) && links (y :: t)

theorem links_ok {p : List R} (w : ∀ i ∈ seams edge p, i = 3) : links p = true := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y t =>
      have e := w (edge x y) (by simp [seams])
      have h := (Hunter.wt_spec (k := 8) (u := x.exit.val) (v := y.entry.val)
        (by decide) (le_of_eq x.exit.property.length)).2.2
      unfold edge ew at e
      rw [e] at h
      rw [links,leave_eq]
      exact Eq.mpr (Bool.and_eq_true _ _) ⟨decide_eq_true h,ih (links_tail edge w)⟩

def armNext (M : List (List R)) (m : List R) (back : Bool) (p : List R) : List R :=
  rowPool.filter fun x =>
    let w := orient back (p ++ [x])
    links (if back then w ++ m else m ++ w) && permitted (w ++ M.flatten)

theorem armNext_all (M : List (List R)) (m : List R) (back : Bool)
    (p : List R) (x : R)
    (hx : x ∈ arms NRow.len edge NRow.entries apart pool M m back p) :
    x ∈ armNext M m back p := by
  classical
  unfold arms at hx
  obtain ⟨fr,join⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have len := fr.clean.lengths x (by cases back <;> simp [orient])
  exact List.mem_filter.mpr ⟨rowPool_all len, Eq.mpr (Bool.and_eq_true _ _)
    ⟨links_ok join, Eq.mpr (Bool.and_eq_true _ _) ⟨decide_eq_true fr.spare,separate_ok fr.avoid⟩⟩⟩

#print axioms vertices_all
#print axioms rootNext_all
#print axioms gapNext_all
#print axioms armNext_all
end CoverToChains.Concrete
