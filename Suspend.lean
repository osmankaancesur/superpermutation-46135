import Fast

/-! The exact split used by the third C++ enumeration can also be
    checked in Lean. At any hit before the cut the partitioner fails
    rather than losing the hit. The saved minimum includes the seed. -/
namespace CoverToChains.Concrete.Indexed
open SuperpermLowerBounds IntervalBound

structure State where
  rows : List Cell
  rev : Path
  used : ℕ
  score : Int
  low : Int

def first : State := ⟨seed,[],0,0,72⟩

def suspend : ℕ → State → Option (List State)
  | 0,j => some [j]
  | n+1,j => do
    let groups ← j.rows.mapM fun c => do
      let v := j.score + rowScore NRow.len c.row
      if v ≤ 0 ∨ c.bits &&& j.used ≠ 0 then return []
      else if v < 71+1 then
        suspend n ⟨get forward c.dest,c.row::j.rev,j.used ||| c.bits,v,min j.low v⟩
      else none
    return groups.flatten

def resumeAt (paths : Marks) (n : ℕ) (j : State) :=
  sweep (rowScore NRow.len) 71 71 (containsPath paths) n j.rows j.rev j.used j.score j.low

theorem tally_complete {f : Cell → Option ℕ} {l : List Cell}
    (h : ∀ c ∈ l, ∃ j, f c = some j) (i : ℕ) : ∃ k, tally f l i = some k := by
  induction l generalizing i with
  | nil => exact ⟨_,rfl⟩
  | cons c t ih =>
    obtain ⟨j,hj⟩ := h c (by simp)
    simp only [tally,hj]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

theorem group_good {X Y : Type} {l : List X} {f : X → Option Y} {t : List Y}
    (ok : l.mapM f = some t) {x : X} (mem : x ∈ l) :
    ∃ y ∈ t, f x = some y := by
  induction l generalizing t with
  | nil => simp at mem
  | cons z r ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨w,hw,s,hs,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨w,List.mem_cons_self,hw⟩
    · obtain ⟨y,hy,e⟩ := ih hs h
      exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

theorem assemble {paths : Marks} {n k : ℕ} {j : State} {jobs : List State}
    (splitOK : suspend n j = some jobs)
    (tails : ∀ u ∈ jobs, ∃ count, resumeAt paths k u = some count) :
    ∃ count, resumeAt paths (k+n) j = some count := by
  induction n generalizing j jobs with
  | zero =>
    simp only [suspend,Option.some.injEq] at splitOK
    subst jobs
    exact tails j (by simp)
  | succ n ih =>
    simp only [suspend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at splitOK
    obtain ⟨groups,ok,rfl⟩ := splitOK
    rw [resumeAt,Nat.add_succ,sweep]
    apply tally_complete
    intro c mem
    obtain ⟨g,hg,good⟩ := group_good ok mem
    dsimp only at good ⊢
    split at good
    · rename_i skip
      simp [skip]
    · rename_i go
      simp only [go,if_false]
      split at good
      · rename_i limit
        have le : j.score + rowScore NRow.len c.row ≤ 71 := by omega
        have sub := ih good (fun u hu => tails u (List.mem_flatten.mpr ⟨g,hg,hu⟩))
        obtain ⟨count,e⟩ := sub
        simp only [resumeAt] at e
        simp only [limit,le,e,if_true,Option.map_some]
        exact ⟨_,rfl⟩
      · contradiction

def jobs40 := suspend 40 first

theorem root_of_frontier {paths : Marks} {jobs : List State}
    (h : jobs40 = some jobs)
    (runs : ∀ j ∈ jobs, ∃ count, resumeAt paths 729 j = some count) : RootRun paths := by
  obtain ⟨count,ok⟩ := assemble h runs
  exact root_sweep_ok (k := count) ok

theorem lower_frontier {f : Forest} {jobs : List State} {n : ℕ}
    (h : jobs40 = some jobs)
    (runs : ∀ j ∈ jobs, ∃ count, resumeAt (f.map Prod.fst) 729 j = some count)
    (treesOK : trees n f = true)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length :=
  lower_normalized (root_of_frontier h runs) (trees_ok treesOK) word covers

#print axioms assemble
#print axioms root_of_frontier
#print axioms lower_frontier
end CoverToChains.Concrete.Indexed
