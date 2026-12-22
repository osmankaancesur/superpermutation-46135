import FastCases

/-! Scheduling the two tests before joining the sheets.

    A verified sheet has no freedom in any row actually read. Compute
    those entries forward from the first entry and the instructions.
    The equalities below hold for *any* aligned sheets, even with
    different unused high bits. They do not establish alignment. -/
namespace Replay8.Projection
open S8Blue S8Blue.Words

def advance (z w : Nat) := forward (turn w (6-z%8)) ((z/8)%8)

def rows (s : Nat) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,i,w =>
    let z := lane s i
    tag w (7-z%8) :: rows s n (i+1) (advance z w)

def tags (c : Nat) := rows (instructions c) (rowCount c) 0 (first c)

def top : Spec → List Nat
  | .node c _ => tags c

def roots (ws : List Nat) (m : Menu) (xs : List Spec) (qs : List Nat) :=
  let b := board ws
  let u := xs.map top
  qs.all (job b m u)

def branch : Nat → Board → Allowed → Spec → Bool
  | 0,_,_,_ => false
  | n+1,b,M,.node c kids =>
    let L := tags c :: M
    gaps b (scale c) (coef c) (capG c) L (kids.map top) &&
      kids.all (branch n b L)

def forest (ws : List Nat) (xs : List Spec) := xs.all (branch 3 (board ws) [])

theorem step {s t n i : Nat} (h : allLinks s t n = true) (hi : i < n) :
    advance (lane s i) (atRow t i) = atRow t (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLinks,Bool.and_eq_true] at h
    by_cases he : i = n
    · subst i
      exact Nat.beq_eq.mp h.1
    · exact ih h.2 (by omega)

theorem read {c t : Nat} (h : verified c t = true) (i n : Nat)
    (le : i+n ≤ rowCount c) :
    (List.range' i n).map (fun j => tag (atRow t j) (7-((instructions c >>> (6*j))%8))) =
      rows (instructions c) n i (atRow t i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,rows]
    change _ :: _ = _ :: _
    congr 1
    cases n with
    | zero => rfl
    | succ n =>
      have link : allLinks (instructions c) t (rowCount c-1) = true :=
        (Bool.and_eq_true_iff.mp h).2
      rw [step link (show i < rowCount c - 1 by omega)]
      exact ih (i+1) (by omega)

theorem unique {c t : Nat} (h : verified c t = true) : rowTags c t = tags c := by
  have eq : atRow t 0 = first c :=
    Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  unfold rowTags tags
  rw [List.range_eq_range',read h 0 _ (by omega),eq]

theorem allowed {n : Nat} {xs : List Spec} {ys : List Sheet}
    (al : both (aligns n) xs ys = true) :
    initialPaths xs ys = xs.map top := by
  unfold initialPaths
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [both,Bool.and_eq_true] at al
      rw [List.zipWith_cons_cons,List.map_cons,ih al.2]
      cases x; cases y
      cases n with
      | zero => exact absurd al.1 (by simp [aligns])
      | succ n =>
        rw [pathTags,top,unique (Bool.and_eq_true_iff.mp al.1).1]

theorem root_eq {xs : List Spec} {ys : List Sheet} (al : aligned xs ys = true)
    (ws : List Nat) (m : Menu) (qs : List Nat) :
    rootPart ws m xs ys qs = roots ws m xs qs := by
  unfold rootPart roots
  rw [allowed al]

theorem forest_aux {xs : List Spec} {ys : List Sheet} {n : Nat}
    (al : both (aligns n) xs ys = true) (b : Board) (M : Allowed) :
    both (tree n b M) xs ys = xs.all (branch n b M) := by
  induction n generalizing xs ys M with
  | zero =>
    cases xs <;> cases ys
    · rfl
    · contradiction
    · contradiction
    · rw [both,Bool.and_eq_true,aligns] at al
      exact absurd al.1 (by decide)
  | succ n sub =>
    induction xs generalizing ys with
    | nil => cases ys with
      | nil => rfl
      | cons => contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        cases x with | node c kids =>
         cases y with | node t sheets =>
          rw [both,Bool.and_eq_true,aligns,Bool.and_eq_true] at al
          rw [both,List.all_cons,ih al.2,tree,branch]
          rw [unique al.1.1,allowed al.1.2,sub al.1.2]

theorem forest_eq {xs : List Spec} {ys : List Sheet} (al : aligned xs ys = true)
    (ws : List Nat) : forestPart ws xs ys = forest ws xs := forest_aux al _ _

#print axioms unique
#print axioms allowed
#print axioms root_eq
#print axioms forest_eq
end Replay8.Projection
