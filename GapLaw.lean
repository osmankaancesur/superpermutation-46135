import Payload
import RotationBudget

/-! A gap starts from all full rows. The threshold and length budget
    in this file are local to the node, not the root search. -/
namespace CoverToChains.Concrete.Replay
open Replay8 S8Blue S8Blue.Words Blue SuperpermLowerBounds Hunter PreimageChain
open IntervalBound IntervalBound.Traversal

noncomputable abbrev free_options (M : S8Blue.Walk.Stack) :=
  options NRow.len edge NRow.entries apart pool (W.listOf M)

theorem legal_free (M : S8Blue.Walk.Stack) : LegalOptions M (free_options M) := by
  intro p x hx
  classical
  exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem gap_run {a b G : Nat} (ha : 0 < a) (hb : a < b)
    {M : S8Blue.Walk.Stack} (valid : W.Valid M)
    {kids : Marks} {u : Allowed} (allow : Recognizes kids [] u)
    (ok : Replay8.gaps grid a b G ((W.listOf M).map (List.map encode)) u = true) :
    visit (free_options M) (scoreAt NRow.len a b) ((G:Int)+1)
      (listed kids) 5040 [] 0 a = true := by
  simp only [Replay8.gaps,Bool.and_eq_true,Nat.ble_eq,← List.map_flatten] at ok
  have bounds : Cut.Sizes (W.listOf M).flatten := by
    intro y hy
    obtain ⟨p,hp,mem⟩ := List.mem_flatten.mp hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact (valid.proper w hw).2 y mem
  have board0 := fill_path bounds grid
  rw [visit,List.all_eq_true]
  intro x hx
  have good := legal_free M [] x hx
  have sx := good.clean.lengths x (by simp)
  dsimp only
  by_cases skip : (0:Int)+scoreAt NRow.len a b x ≤ 0
  · rw [if_pos skip]
  have fullrow : x.len = 7 := by
    by_contra! short
    have le : b*1 ≤ b*(7-x.len) := Nat.mul_le_mul_left _ (by omega)
    unfold scoreAt at skip
    rw [← Int.natCast_mul] at skip
    omega
  have value : (0:Int)+scoreAt NRow.len a b x = a := by simp [scoreAt,fullrow]
  rw [if_neg skip,value,if_pos (show (a:Int) < (G:Int)+1 by omega),min_self]
  have free := W.unused (M:=M) (p:=[]) (x:=x) (b:=false) good
  have clear := no_collision sx.2 (show Occupied grid _ ((W.listOf M).flatten++[]) from
    by rw [List.append_nil]; exact board0) free
  have first := seeds_use ok.2 (full (vocab x.entry) fullrow) clear
  rw [dest_eq sx.2] at first
  have fit : (unrestricted a b G).fits [x] 0 := rfl
  exact simulate (unrestricted a b G) (legal_free M) 5039 good.clean.lengths
    (y:=x) (by simp) ha fit (add_cell board0 sx.2) (allow.more sx) (fun _ => first)

theorem hits {c k r h : Nat} {M : S8Blue.Walk.Stack} (valid : W.Valid M)
    (price : good c k r h = true)
    {kids : Marks} {u : Allowed} (allow : Recognizes kids [] u)
    (ok : Replay8.gaps grid (scale c) (coef c) (capG c)
      ((W.listOf M).map (List.map encode)) u = true) :
    One.Hits c (W.listOf M) kids := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at price
  have run := gap_run (by omega : 0 < scale c) (by omega : scale c < coef c) valid allow ok
  intro p hp hit
  have rt := free_route _ _ _ _ _ pool_ok hp
  have test := child_ok _ _ _ (by omega : (0:Int) < capG c+1)
    (fun x _ => Int.sub_le_self _ (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    run rt (Backward.path_bound hp.clean) hit
  simpa only [listed,decide_eq_true_eq] using test

theorem descend {n a b T H k r h : Nat} {M : S8Blue.Walk.Stack} {x : Spec} {y : Sheet}
    (v : W.Valid M) (al : aligns n x y = true) (ok : validate n a b T H x = true)
    (prices : S8Blue.audit n k r h x = true)
    (scan : Replay8.tree n grid ((W.listOf M).map (List.map encode)) x y = true) :
    One.Gaps n (W.listOf M) x := by
  induction n generalizing M x y a b T H k r h with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | node c kids =>
      cases y with
      | node t sheets =>
        simp only [aligns,Bool.and_eq_true] at al
        simp only [validate,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true] at ok
        simp only [S8Blue.audit,Bool.and_eq_true,List.all_eq_true] at prices
        have v' := W.add v ok.1.2 ok.1.1 al.1
        have eq := tags_ok (W.table_ok (numeric ok.1.2) al.1)
        simp only [Replay8.tree,Bool.and_eq_true,eq] at scan
        refine ⟨hits v' prices.1 (payload ok.2 al.2) scan.1,?_⟩
        intro z hz
        obtain ⟨sheet,p',q'⟩ := both_match al.2 scan.2 hz
        exact ih v' p' (ok.2 _ hz) (prices.2 _ hz) q'

theorem gap_coverage {xs : List Spec} {ys : List Sheet}
    (prices : inspect xs = true) (valid : scores xs = true)
    (al : aligned xs ys = true) (scan : forestPart words xs ys = true) :
    ∀ t ∈ xs, One.Gaps 3 [] t := by
  intro t ht
  obtain ⟨s,m,h⟩ := both_match al scan ht
  have checked := Bool.and_eq_true_iff.mp (show tested t = true from
    List.all_eq_true.mp valid t ht)
  exact descend W.empty m checked.2 (List.all_eq_true.mp prices _ ht) h

#print axioms gap_run
#print axioms hits
#print axioms descend
#print axioms gap_coverage
end CoverToChains.Concrete.Replay
