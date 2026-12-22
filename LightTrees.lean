import Settlement
import Listed

/-! Global certificate theorem at multiplier 70. The original internal
    scans are reused verbatim. Only the price paid on each arm changes. -/
namespace CoverToChains.Concrete.W
open S8Blue S8Blue.Words S8Blue.Walk SuperpermLowerBounds Hunter PreimageChain IntervalBound
open IntervalBound.Traversal CoverToChains.Concrete.Blue CoverToChains.Concrete.Indexed

structure Valid (M : Stack) : Prop where
  read : Read M
  proper : Proper M
  count : Counted M

theorem empty : Valid [] := by
  exact ⟨by simp [Read],by simp [Proper],⟨rfl,rfl⟩⟩

theorem add {M : Stack} (v : Valid M) {a b T H c t : Nat}
    (h : hit a b T c = true) (s : lost c ≤ H) (ok : Words.verified c t = true) :
    Valid (⟨c,t⟩::M) := by
  obtain ⟨localOK,r,e⟩ := facts h s
  refine ⟨?_,?_,?_⟩
  · intro m mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact table_ok (numeric h) ok
    · exact v.read _ mem
  · intro m mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨localOK.nonempty,localOK.sizes⟩
    · exact v.proper _ mem
  · obtain ⟨size,count⟩ := v.count
    change (mark c :: listOf M).flatten.length = _ ∧
      holes NRow.len (mark c :: listOf M).flatten = _
    simp only [List.flatten_cons,List.length_append,r,size,List.map_cons,List.sum_cons,
      holes,List.map_append,List.sum_append] at count e ⊢
    exact ⟨trivial,congrArg₂ Nat.add e count⟩

theorem matched {P : Spec → Sheet → Prop} {Q : Spec → Sheet → Bool}
    {xs ys} (ledger : Each P xs ys) (ok : both Q xs ys = true)
    {x : Spec} (mem : x ∈ xs) : ∃ y, P x y ∧ Q x y = true := by
  induction ledger with
  | nil => contradiction
  | cons h _ ih =>
    rw [both,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,h,ok.1⟩
    · exact ih ok.2 m

abbrev Proved (K : Marks) :=
  Verified NRow.len edge NRow.entries apart pool 40320 70 K

theorem settle {c k r h : Nat} {M : Stack} {u : Fees} {kids : Marks} {j : Nat}
    (v : Valid M) (ne : listOf M ≠ []) (a : good c k r h = true)
    (g : gapSweep (label c (listOf M)) (listOf M) kids = some j)
    (p : Paid c M M u) (q : Walk.budget c M u = true)
    (children : ∀ y ∈ kids, Proved (y::listOf M)) : Proved (listOf M) := by
  let d := label c (listOf M)
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at a
  have rates : 0 < d.a ∧ d.a < d.b ∧ 5*d.b ≤ 11*d.a ∧
      0 ≤ d.G ∧ d.G ≤ 7*d.b - d.a := by
    change 0 < (scale c : Int) ∧ (scale c : Int) < coef c ∧
      5*(coef c : Int) ≤ 11*scale c ∧ 0 ≤ (capG c : Int) ∧
      (capG c : Int) ≤ 7*coef c-scale c
    omega
  obtain ⟨ha,hb,sl,hg,top⟩ := rates
  obtain ⟨vi,ca⟩ := gap_sweep_ok ha hb g
  let D := bill c M u
  refine Verified.node ne d.a d.b d.G ha hb sl hg top kids vi ca
    (Or.inr ⟨fun m => charge D m true,fun m => charge D m false,?_,
      strict70 v.count p q⟩) children
  intro m hm b
  rw [show (if b then charge D m true else charge D m false) = charge D m b by
    cases b <;> rfl]
  exact charges v.read v.proper p hm b

theorem verified70 {n a b T H k r h : Nat} {M : Stack} {x : Spec} {y : Sheet}
    (v : Valid M) (p : Has n M x y) (q : aligns n x y = true)
    (ok : validate n a b T H x = true) (prices : S8Blue.audit n k r h x = true)
    (g : geometry false n (listOf M) x = true) : Proved (path x :: listOf M) := by
  induction n generalizing M x y a b T H k r h with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | node c kids =>
      cases y with
      | node t sheets =>
        simp only [aligns,Bool.and_eq_true] at q
        simp only [validate,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at ok
        simp only [S8Blue.audit,Bool.and_eq_true,List.all_eq_true] at prices
        simp only [geometry,Bool.false_eq_true,if_false,
          Bool.and_eq_true,List.all_eq_true,Option.isSome_iff_exists] at g
        obtain ⟨j,gj⟩ := g.1
        obtain ⟨u,paid,budget,rest⟩ := p
        have v' := add v ok.1.2 ok.1.1 q.1
        refine settle v' (by simp [listOf]) prices.1 gj paid budget ?_
        intro z mem
        obtain ⟨child,hc,rfl⟩ := List.mem_map.mp mem
        obtain ⟨sheet,p',q'⟩ := matched rest q.2 hc
        exact ih v' p' q' (ok.2 _ hc) (prices.2 _ hc) (g.2 _ hc)

def Trees70 (roots : Marks) : Prop :=
  ∀ y ∈ roots, Verified NRow.len edge NRow.entries apart pool (Fintype.card (Vtx 8)) 70 [y]

theorem trees70 {ts : List Spec} {ys : List Sheet}
    (a : inspect ts = true) (b : scores ts = true)
    (p : Each (Has 3 []) ts ys) (q : aligned ts ys = true)
    (g : ts.all (geometry false 3 []) = true) : Trees70 (ts.map path) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  rw [Hunter.ProofsRecursion.card_Vtx,show Nat.factorial 8 = 40320 by decide]
  obtain ⟨y,h,k⟩ := matched p q ht
  have s := Bool.and_eq_true_iff.mp (show tested t = true from List.all_eq_true.mp b t ht)
  exact verified70 empty h k s.2 (List.all_eq_true.mp a t ht) (List.all_eq_true.mp g t ht)

#print axioms settle
#print axioms verified70
#print axioms trees70
end CoverToChains.Concrete.W
