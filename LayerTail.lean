import LayerSound
import Finish

/-! Resume precisely the job supplied by a packed prefix. The input to
    the tail traversal is reconstructed from the state, not from a
    separate list of endpoints or a proposed occupancy mask. -/
namespace CoverToChains.Concrete.Cut
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal
open Cut40 CoverToChains.Concrete.Indexed

def restore : Nat → Nat → Option Path
  | 0,_ => some []
  | n+1,q => do
    let v ← asVertex (word q)
    let p ← restore n (dropRow q)
    return p ++ [⟨v,width q⟩]

theorem restore_store {p : Path} (sz : Sizes p) :
    restore p.length (store p) = some p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih =>
    have a := read_snoc (p := p) (sz x (by simp)).2
    rw [List.length_append,List.length_singleton,restore,a.1,a.2.1,a.2.2,asVertex_val,
      ih (fun y hy => sz y (List.mem_append_left _ hy))]
    rfl

def runOne (roots : Marks) (q : Nat) : Bool :=
  match restore 40 (history q) with
  | none => false
  | some p =>
    (sweep (rowScore NRow.len) 71 71 (containsPath roots) 729
      (ports seed p) p.reverse (occupied p) (score q) (low q)).isSome

theorem ready_of_runs {roots : Marks} {dst : List Nat}
    (runs : dst.all (runOne roots) = true) : Ready roots 40 729 dst := by
  intro p plen sz z m zs ms mem
  obtain ⟨a,b,c⟩ := unpack_state (store p) (by omega : z < 256) (by omega : m < 256)
  have ok := List.all_eq_true.mp runs _ mem
  have decode := restore_store sz
  rw [plen] at decode
  rw [runOne,a,decode,b,c,contains_eq] at ok
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp ok
  classical
  have legal : LegalNext choices [] := by
    intro q x hx
    have f := (of_decide_eq_true (List.mem_filter.mp hx).2).1
    exact ⟨f,by simpa using f.disjoint,by simpa using f.spare⟩
  have initial : Starts choices (rowScore NRow.len) seed := by
    rintro ⟨v,n⟩ hx _
    have a := (of_decide_eq_true (List.mem_filter.mp hx).2).2 rfl
    change v = idVtx 8 ∧ n = 7 at a
    simp [seed,a]
  exact (sweep_ok legal initial (p := p) (z := z) (low := m) (C := 71) (G := 71)
    (n := 729) (out := listed roots) (k := k)
    (by intro e; simp [e] at plen)
    (by simpa [occupied,pack] using h)).1

theorem root_after {jobs : List Nat} (layers : Levels 39 [beginState] jobs)
    {roots : Marks} (runs : jobs.all (runOne roots) = true) : RootRun roots :=
  start (reduce (d := 1) (k := 729) (by decide) layers (ready_of_runs runs))

#print axioms restore_store
#print axioms ready_of_runs
#print axioms root_after
end CoverToChains.Concrete.Cut
