import FirstForty
import TailSound

/-! Locate every possible minimal root in a retained job. The conclusion
    uses the path itself, so an external proof need not establish any
    assertion about an interpreter or a particular program evaluation. -/
namespace CoverToChains.Concrete.Cut
open SuperpermLowerBounds Hunter PreimageChain IntervalBound IntervalBound.Traversal
open Cut40 Cut40.Tail S8Blue.Walk

def Begins (jobs : List Nat) (p : Path) : Prop :=
  ∃ q ∈ jobs, restore 40 (history q) = some (p.take 40)

theorem safe_no_hit {p t : Path} {z : Nat} {y : R} (sz : Sizes p)
    (prev : p.getLast? = some y) (eq : (z:Int) = val (rowScore NRow.len) p)
    (ne : t ≠ []) (route : Route choices p t)
    (safe : Safe env (W.ready false p y z))
    (hit : FirstHit 72 ((p++t).map (rowScore NRow.len))) : False := by
  let s : R → Int := rowScore NRow.len
  have pn : p ≠ [] := by rintro rfl; contradiction
  have prop (a b : Path) (e : t = a++b) (bn : b ≠ []) :
      0 < (z:Int) + val s a ∧ (z:Int) + val s a < 72 ∧ val s b < 72 := by
    have h := hit.2 ((p++a).map s) (b.map s)
      (by simp [e,s,List.append_assoc]) (by simp [pn]) (by simp [bn])
    rw [eq]
    change 0 < val s p + val s a ∧ val s p + val s a < 72 ∧ val s b < 72
    simp only [e,val,List.map_append,List.sum_append,s] at h ⊢
    omega
  have lo : 72 ≤ (z:Int) + val s t := by
    rw [eq]
    simpa only [val,s,List.map_append,List.sum_append] using hit.1
  have tail := (prop [] t (by simp) ne).2.2
  have test := closed (roots:=[]) t.length z prev sz safe
  have r := follow choices s 72 (listed []) test route (Nat.le_refl _) ne (by decide)
    lo (by omega) (fun a b e _ bn => prop a b e bn)
  simp [listed] at r

theorem located {jobs : List Nat} (sub : Thin Data.depth40 jobs) {y : Path}
    (route : Route choices [] y) (hit : FirstHit 72 (y.map (rowScore NRow.len))) :
    Begins jobs y := by
  let p := y.take 40
  let t := y.drop 40
  have e : y = p++t := (List.take_append_drop 40 y).symm
  have len := no_short route hit
  have plen : p.length = 40 := by simp [p, Nat.min_eq_left (by omega : 40 ≤ y.length)]
  have ne : t ≠ [] := by
    intro h
    rw [h,List.append_nil] at e
    have hlen : y.length = p.length := congrArg List.length e
    omega
  have left : Route choices [] p := by
    intro a x b w
    exact route a x (b++t) (by rw [e]; simp [w])
  have right : Route choices p t := by
    intro a x b w
    simpa only [List.nil_append] using route (p++a) x b (by rw [e]; simp [w])
  have live : Live p := by
    intro a b w h
    exact (hit.2 (a.map (rowScore NRow.len)) ((b++t).map (rowScore NRow.len))
      (by rw [e]; simp [w]) (by simp [h]) (by simp [ne])).1
  obtain ⟨sz,z,m,hz,hm,eq,mem⟩ := packed_arrival Data.complete plen left live
  rcases sub.cover _ mem with kept|safe
  · refine ⟨_,kept,?_⟩
    rw [(unpack_state (store p) (by omega : z<256) (by omega : m<256)).1]
    simpa only [plen] using restore_store sz
  · have pn : p ≠ [] := by intro h; simp [h] at plen
    have prev : p.getLast? = some (p.getLast pn) :=
      List.getLast?_eq_some_iff.mpr ⟨p.dropLast,(List.dropLast_append_getLast pn).symm⟩
    rw [restart prev sz hz hm] at safe
    exact False.elim (safe_no_hit sz prev eq ne right safe (by rw [← e]; exact hit))

#print axioms packed_arrival
#print axioms safe_no_hit
#print axioms located
end CoverToChains.Concrete.Cut
