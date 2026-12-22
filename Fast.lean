import Sweep
/-! A complete executable refinement. No input equalities are asserted by
    this module. In particular, the two scans must refer to the same forest. -/
namespace CoverToChains.Concrete.Indexed
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal

def seed : List Cell := [cell false ⟨idVtx 8,7⟩]
def full : List Cell := vertices.map (fun v => cell false ⟨v,7⟩)

def rootSweep (roots : Marks) :=
  sweep (rowScore NRow.len) 71 71 (containsPath roots) 769 seed [] 0 0 72

theorem root_sweep_ok {roots : Marks} {k : ℕ} (h : rootSweep roots = some k) :
    RootRun roots := by
  classical
  have legal : LegalNext choices [] := by
    intro p x hx
    unfold choices at hx
    have f := (of_decide_eq_true (List.mem_filter.mp hx).2).1
    exact ⟨f,by simpa using f.disjoint,by simpa using f.spare⟩
  have initial : Starts choices (rowScore NRow.len) seed := by
    rintro ⟨v,n⟩ hx _
    unfold choices at hx
    have a := (of_decide_eq_true (List.mem_filter.mp hx).2).2 rfl
    change v = idVtx 8 ∧ n = 7 at a
    simp [seed,a]
  unfold rootSweep at h
  rw [contains_eq] at h
  exact (sweep_ok legal initial (p := []) (z := 0) (low := 72)
    (C := 71) (G := 71) (n := 769) (out := listed roots) (k := k)
    (by simp) (by simpa [occupied,ports,pack] using h)).1

def gapSweep (d : Label) (M kids : Marks) :=
  sweep (scoreAt NRow.len d.a d.b) (7*d.b-d.a) d.G (containsPath kids) 40320
    full [] (occupied M.flatten) 0 d.a

noncomputable abbrev opt := options NRow.len edge NRow.entries apart pool

theorem gap_sweep_ok {d : Label} {M kids : Marks} {k : ℕ}
    (ha : 0 < d.a) (hb : d.a < d.b) (h : gapSweep d M kids = some k) :
    visit (opt M) (scoreAt NRow.len d.a d.b) (7*d.b-d.a+1)
      (listed kids) 40320 [] 0 d.a = true ∧
    cap (opt M) (scoreAt NRow.len d.a d.b) d.G (some (7*d.b-d.a)) 40320 [] 0 = true := by
  classical
  have legal : LegalNext (opt M) M := by
    intro p x hx
    unfold opt options at hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have initial : Starts (opt M) (scoreAt NRow.len d.a d.b) full := by
    rintro ⟨v,n⟩ hx pos
    have len := (legal _ _ hx).clean.lengths ⟨v,n⟩ (by simp)
    change 1 ≤ n ∧ n ≤ 7 at len
    change 0 < d.a - d.b * ((7-n : ℕ) : Int) at pos
    have e : n = 7 := by
      by_contra ne
      have one : (1 : Int) ≤ ((7-n : ℕ) : Int) := by omega
      have low := Int.mul_le_mul_of_nonneg_left one (show 0 ≤ d.b by omega)
      omega
    subst n
    exact List.mem_map.mpr ⟨v,vertices_all v,rfl⟩
  unfold gapSweep at h
  rw [contains_eq] at h
  exact sweep_ok legal initial (p := []) (z := 0) (low := d.a) (C := 7*d.b-d.a)
    (G := d.G) (n := 40320) (out := listed kids) (k := k)
    (by simp) (by simpa [occupied,ports,pack] using h)

def feesOK (d : Label) (M : Marks) : Bool :=
  decide (0 < d.a ∧ d.a < d.b ∧ 5*d.b ≤ 11*d.a ∧ 0 ≤ d.G ∧ d.G ≤ 7*d.b-d.a) &&
  decide ((M.map (fun m => amount d m + charge d m true + charge d m false)).sum <
    65*(11*d.a-5*d.b) + (7*d.b-d.a))

theorem node_ok {d : Label} {M kids : Marks} {k j : ℕ}
    (ne : M ≠ []) (valid : feesOK d M = true)
    (eh : endCount d M = some k) (gh : gapSweep d M kids = some j)
    (children : ∀ y ∈ kids, Judgement (y :: M)) : Judgement M := by
  simp only [feesOK,Bool.and_eq_true,decide_eq_true_eq,amount] at valid
  obtain ⟨⟨a,b,s,g,c⟩,small⟩ := valid
  obtain ⟨vi,ca⟩ := gap_sweep_ok a b gh
  refine Verified.node ne d.a d.b d.G a b s g c kids vi ca
    (Or.inr ⟨fun m => charge d m true,fun m => charge d m false,?_,of_decide_eq_true small⟩) children
  intro m hm back
  have tests := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (endCount_ok eh) m hm)
  have test : checkArm d M m back = true := by
    cases back
    · exact tests.2
    · exact tests.1
  simp only [checkArm,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  rw [show (if back then charge d m true else charge d m false) = charge d m back by
    cases back <;> rfl]
  exact ⟨test.1,test.2.imp_right (fun h => cap_mono (armFrom_all M m back) h)⟩

def allTrees : ℕ → Marks → Tree → Bool
  | 0,_,_ => false
  | n+1,M,.node d kids =>
    feesOK d M && (endCount d M).isSome && (gapSweep d M (kids.map Prod.fst)).isSome &&
      kids.all fun e => allTrees n (e.1::M) e.2

theorem tree_ok {n : ℕ} {M : Marks} {t : Tree} (ne : M ≠ [])
    (h : allTrees n M t = true) : Judgement M := by
  induction n generalizing M t with
  | zero => simp [allTrees] at h
  | succ n ih =>
    cases t with
    | node d kids =>
      simp only [allTrees,Bool.and_eq_true,List.all_eq_true,Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨valid,⟨k,ends⟩⟩,⟨j,gaps⟩⟩,ok⟩ := h
      refine node_ok ne valid ends gaps ?_
      intro y hy
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hy
      exact ih (by simp) (ok e mem)

def trees (n : ℕ) (f : Forest) := f.all fun e => allTrees n [e.1] e.2

theorem trees_ok {n : ℕ} {f : Forest} (h : trees n f = true) :
    TreeRuns (f.map Prod.fst) := by
  intro y hy
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hy
  rw [Hunter.ProofsRecursion.card_Vtx,show Nat.factorial 8 = 40320 by decide]
  exact tree_ok (by simp) (List.all_eq_true.mp h e mem)

def check (n : ℕ) (f : Forest) := (rootSweep (f.map Prod.fst)).isSome && trees n f

theorem check_ok {n : ℕ} {f : Forest} (h : check n f = true) : FiniteCheck := by
  simp only [check,Bool.and_eq_true,Option.isSome_iff_exists] at h
  obtain ⟨⟨_,hr⟩,ht⟩ := h
  exact finite_of_runs (root_sweep_ok hr) (trees_ok ht)

theorem lower_checked {n : ℕ} {f : Forest} (h : check n f = true)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46135 ≤ word.length := lower (check_ok h) word covers

#print axioms root_sweep_ok
#print axioms gap_sweep_ok
#print axioms tree_ok
#print axioms trees_ok
#print axioms check_ok
#print axioms lower_checked
end CoverToChains.Concrete.Indexed
